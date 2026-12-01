import LeanProofs.Research.LaminatedGauge.Vertex

namespace LeanProofs.LaminatedGauge

open Lean.Grind Std

structure Band where
  lower : Option Int := none
  upper : Option Int := none

abbrev Cell (n L : Nat) := Fin L × Fin (n+1)
abbrev Profile (n L : Nat) := Vector (Cell n L)
abbrev Plan (n L : Nat) := Cell n L → Band

def course (x : Profile n L) (r : Fin L) : Fin (n+1) → Rat := fun i => x (r,i)

def nextRef (x : Profile n L) (r : Fin L) : Rat :=
  if h : r.val+1 < L then x (⟨r.val+1,h⟩, 0) else 0

def complementary (p : Cell n L) (x : Profile n L) : Rat :=
  (List.ofFn (course x p.1)).sum - x p + nextRef x p.1

private theorem sum_linear {xs : List I} {f g : I → Rat} (t : Rat) :
    (xs.map fun i => f i + t * g i).sum = (xs.map f).sum + t * (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.mul_zero, Rat.add_zero]
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem complementary_linear (p : Cell n L) (x v : Profile n L) (t : Rat) :
    complementary p (move x v t) = complementary p x + t * complementary p v := by
  unfold complementary
  have hs : (List.ofFn (course (move x v t) p.1)).sum =
      (List.ofFn (course x p.1)).sum + t * (List.ofFn (course v p.1)).sum := by
    have h := sum_linear (xs := List.finRange (n+1)) (f := course x p.1) (g := course v p.1) t
    simp only [List.finRange, List.map_ofFn, Function.comp_def, course] at h
    exact h
  rw [hs]
  simp only [nextRef, move]
  split <;> grind

private def cells (n L : Nat) : List (Cell n L) :=
  (List.finRange L).flatMap fun r => (List.finRange (n+1)).map fun i => (r,i)

private theorem mem_cells (p : Cell n L) : p ∈ cells n L := by
  rcases p with ⟨r,i⟩
  exact List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩⟩

private def boxUpper (p : Cell n L) : Reading (Cell n L) := ⟨fun x => x p, 1, by intros; rfl⟩

private def boxLower (p : Cell n L) : Reading (Cell n L) :=
  ⟨fun x => -x p, 0, by intros; simp only [move]; grind⟩

private def gaugeUpper (p : Cell n L) (c : Int) : Reading (Cell n L) :=
  ⟨complementary p, c, complementary_linear p⟩

private def gaugeLower (p : Cell n L) (c : Int) : Reading (Cell n L) :=
  ⟨fun x => -complementary p x, -c, by intros; rw [complementary_linear]; grind⟩

private def cellRows (p : Cell n L) (b : Band) : List (Reading (Cell n L)) :=
  boxUpper p :: boxLower p :: (b.upper.toList.map (gaugeUpper p) ++ b.lower.toList.map (gaugeLower p))

def Plan.rows (P : Plan n L) : List (Reading (Cell n L)) := (cells n L).flatMap fun p => cellRows p (P p)

private theorem of_cell_row (P : Plan n L) {p : Cell n L} {r : Reading (Cell n L)}
    (h : r ∈ cellRows p (P p)) : r ∈ P.rows :=
  List.mem_flatMap.mpr ⟨p, mem_cells p, h⟩

theorem Plan.trapped (P : Plan n L) : Trapped P.rows := by
  intro v h
  funext p
  have hu := h (boxUpper p) (of_cell_row P (p := p) (by simp [cellRows]))
  have hl := h (boxLower p) (of_cell_row P (p := p) (by simp [cellRows]))
  dsimp [boxUpper] at hu
  dsimp [boxLower] at hl
  grind

theorem Plan.box {P : Plan n L} {x : Profile n L} (h : Feasible P.rows x) (p : Cell n L) :
    0 ≤ x p ∧ x p ≤ 1 := by
  have hu := h (boxUpper p) (of_cell_row P (p := p) (by simp [cellRows]))
  have hl := h (boxLower p) (of_cell_row P (p := p) (by simp [cellRows]))
  dsimp [boxUpper] at hu
  dsimp [boxLower] at hl
  grind

theorem Plan.observe_iff {P : Plan n L} {x : Profile n L} : Feasible P.rows x ↔
    ∀ p, (0 ≤ x p ∧ x p ≤ 1) ∧
      (∀ k : Int, (P p).lower = some k → (k : Rat) ≤ complementary p x) ∧
      (∀ k : Int, (P p).upper = some k → complementary p x ≤ (k : Rat)) := by
  constructor
  · intro h p
    refine ⟨P.box h p, ?_, ?_⟩
    · intro k hk
      have he := h (gaugeLower p k) (of_cell_row P (p := p) (by simp [cellRows, hk]))
      change -complementary p x ≤ ((-k : Int) : Rat) at he
      rw [Rat.intCast_neg] at he
      grind
    · intro k hk
      exact h (gaugeUpper p k) (of_cell_row P (p := p) (by simp [cellRows, hk]))
  · intro h r hr
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hr
    simp only [cellRows, List.mem_cons, List.mem_append, List.mem_map, Option.mem_toList] at hp
    rcases hp with rfl | rfl | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · exact (h p).1.2
    · change -x p ≤ (0 : Int)
      have := (h p).1.1
      grind
    · exact (h p).2.2 k hk
    · change -complementary p x ≤ ((-k : Int) : Rat)
      rw [Rat.intCast_neg]
      have := (h p).2.1 k hk
      grind

def activeBox (v : Rat) : Option Int := if v = 0 then some 0 else if v = 1 then some 1 else none

def activeGauge (b : Band) (v : Rat) : Option Int :=
  (b.upper.filter fun (k : Int) => decide (v = (k : Rat))).or
    (b.lower.filter fun (k : Int) => decide (v = (k : Rat)))

@[simp] theorem activeBox_zero : activeBox 0 = some 0 := by simp [activeBox]
@[simp] theorem activeBox_one : activeBox 1 = some 1 := by simp [activeBox]

theorem activeBox_sound {v : Rat} {k : Int} (h : activeBox v = some k) : v = (k : Rat) := by
  unfold activeBox at h
  split at h
  · obtain rfl : k = 0 := by simpa using h.symm
    grind
  · split at h
    · obtain rfl : k = 1 := by simpa using h.symm
      grind
    · simp at h

theorem activeGauge_sound {b : Band} {v : Rat} {k : Int} (h : activeGauge b v = some k) : v = (k : Rat) := by
  rcases b with ⟨lo,hi⟩
  cases hi <;> cases lo <;> simp [activeGauge, Option.filter] at h <;> grind

theorem activeGauge_upper {b : Band} {v : Rat} {k : Int} (hk : b.upper = some k)
    (hv : v = (k : Rat)) : activeGauge b v = some k := by
  simp [activeGauge, hk, hv]

theorem activeGauge_lower {b : Band} {v : Rat} {k : Int} (hk : b.lower = some k)
    (hv : v = (k : Rat)) : activeGauge b v = some k := by
  unfold activeGauge
  cases hh : b.upper with
  | none => simp [hk, hv]
  | some j =>
    by_cases he : j = k
    · simp [he, hv]
    · have hne : k ≠ j := Ne.symm he
      simp [hk, hv, hne]

theorem Plan.eq_of_records {P : Plan n L} {x y : Profile n L} (h : Pinned P.rows x)
    (hbox : ∀ p k, activeBox (x p) = some k → y p = (k : Rat))
    (hobs : ∀ p k, activeGauge (P p) (complementary p x) = some k → complementary p y = (k : Rat)) : y = x := by
  apply h.eq_of_active
  intro r hr he
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hr
  simp only [cellRows, List.mem_cons, List.mem_append, List.mem_map, Option.mem_toList] at hp
  rcases hp with rfl | rfl | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
  · change x p = 1 at he
    exact hbox p 1 (he ▸ activeBox_one)
  · change -x p = (0 : Int) at he
    have he' : x p = 0 := by grind
    have h' := hbox p 0 (he' ▸ activeBox_zero)
    change -y p = (0 : Int)
    grind
  · change complementary p x = (k : Rat) at he
    exact hobs p k (activeGauge_upper hk he)
  · change -complementary p x = ((-k : Int) : Rat) at he
    have he' : complementary p x = (k : Rat) := by rw [Rat.intCast_neg] at he; grind
    have h' := hobs p k (activeGauge_lower hk he')
    change -complementary p y = ((-k : Int) : Rat)
    rw [h', Rat.intCast_neg]

end LeanProofs.LaminatedGauge
