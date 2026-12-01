import Std

namespace LeanProofs.LaminatedGauge

open Lean.Grind Std
open OrderedRing Field.IsOrdered

abbrev Vector (I : Type) := I → Rat

def move (x v : Vector I) (t : Rat) : Vector I := fun i => x i + t * v i

def reverse (v : Vector I) : Vector I := fun i => -v i

structure Reading (I : Type) where
  read : Vector I → Rat
  cap : Int
  affine : ∀ x v t, read (move x v t) = read x + t * read v

namespace Reading

@[simp] theorem at_zero (r : Reading I) : r.read (fun _ => 0) = 0 := by
  have h := r.affine (fun _ => 0) (fun _ => 0) 1
  have hz : move (fun _ : I => 0) (fun _ => 0) 1 = fun _ => 0 := by
    funext i
    simp [move, Rat.add_zero]
  rw [hz, Rat.one_mul] at h
  grind

@[simp] theorem at_reverse (r : Reading I) (v : Vector I) : r.read (reverse v) = -r.read v := by
  have h := r.affine (fun _ => 0) v (-1)
  have hz : move (fun _ => 0) v (-1) = reverse v := by
    funext i
    simp [move, reverse, Rat.neg_mul, Rat.one_mul, Rat.zero_add]
  rw [hz, at_zero] at h
  simpa [Rat.neg_mul, Rat.one_mul, Rat.zero_add] using h

end Reading

def Feasible (rows : List (Reading I)) (x : Vector I) : Prop :=
  ∀ r ∈ rows, r.read x ≤ (r.cap : Rat)

def Pinned (rows : List (Reading I)) (x : Vector I) : Prop :=
  ∀ v : Vector I, (∀ r ∈ rows, r.read x = (r.cap : Rat) → r.read v = 0) → v = fun _ => 0

def Trapped (rows : List (Reading I)) : Prop :=
  ∀ v : Vector I, (∀ r ∈ rows, r.read v ≤ 0) → v = fun _ => 0

def NoPeak (rows : List (Reading I)) (score : Vector I → Rat) : Prop :=
  ∀ x v l r, 0 < l → 0 < r →
    Feasible rows (move x (reverse v) l) → Feasible rows (move x v r) →
    score x ≤ score (move x (reverse v) l) ∨ score x ≤ score (move x v r)

theorem Pinned.eq_of_active {rows : List (Reading I)} {x y : Vector I} (h : Pinned rows x)
    (hy : ∀ r ∈ rows, r.read x = (r.cap : Rat) → r.read y = (r.cap : Rat)) : y = x := by
  have hz (r : Reading I) (hr : r ∈ rows) (hx : r.read x = (r.cap : Rat)) :
      r.read (move y (reverse x) 1) = 0 := by
    rw [r.affine, r.at_reverse, hx, hy r hr hx]
    grind
  have he := h _ hz
  funext i
  have hi := congrFun he i
  simp only [move, reverse] at hi
  grind

private def slack (rows : List (Reading I)) (x : Vector I) : List (Reading I) :=
  rows.filter fun g => decide (g.read x < (g.cap : Rat))

private theorem advance {rows : List (Reading I)} {x v : Vector I} (hx : Feasible rows x)
    (hstays : ∀ g ∈ rows, g.read x = (g.cap : Rat) → g.read v = 0)
    (hcross : ∃ g ∈ rows, 0 < g.read v) :
    ∃ r : Rat, 0 < r ∧ Feasible rows (move x v r) ∧
      (slack rows (move x v r)).length < (slack rows x).length := by
  let stopping := rows.filter fun g => decide (0 < g.read v)
  let dist (g : Reading I) : Rat := ((g.cap : Rat) - g.read x) / g.read v
  obtain ⟨g, hg, hpos⟩ := hcross
  have hmem : g ∈ stopping := List.mem_filter.mpr ⟨hg, by simpa using hpos⟩
  let first := stopping.minOn dist (List.ne_nil_of_mem hmem)
  have hfirst : first ∈ stopping := List.minOn_mem
  obtain ⟨hf, hfpos⟩ := List.mem_filter.mp hfirst
  have hfpos : 0 < first.read v := by simpa using hfpos
  have ht : first.read x < (first.cap : Rat) := by
    have hle := hx first hf
    apply Classical.byContradiction
    intro h
    have he : first.read x = (first.cap : Rat) := by grind
    have := hstays first hf he
    grind
  have hr : 0 < dist first := by
    unfold dist
    rw [Field.div_eq_mul_inv]
    exact mul_pos (by grind) (inv_pos_iff.mpr hfpos)
  have hhit : first.read (move x v (dist first)) = (first.cap : Rat) := by
    rw [Reading.affine]
    have he : dist first * first.read v = (first.cap : Rat) - first.read x :=
      Field.div_mul_cancel (by grind)
    grind
  refine ⟨dist first, hr, ?_, ?_⟩
  · intro e he
    rw [Reading.affine]
    by_cases hpos : 0 < e.read v
    · have hm : e ∈ stopping := List.mem_filter.mpr ⟨he, by simpa using hpos⟩
      have hmin : dist first ≤ dist e := List.apply_minOn_le_of_mem hm
      have hd' := mul_le_mul_of_nonneg_right hmin (show 0 ≤ e.read v by grind)
      have heq : dist e * e.read v = (e.cap : Rat) - e.read x :=
        Field.div_mul_cancel (by grind)
      grind
    · have hle := hx e he
      have := mul_nonpos_of_nonneg_of_nonpos (a := dist first) (b := e.read v)
        (by grind) (by grind)
      grind
  · have heq : slack rows (move x v (dist first)) =
        (slack rows x).filter (fun e => decide (e.read (move x v (dist first)) < (e.cap : Rat))) := by
      unfold slack
      rw [List.filter_filter]
      apply List.filter_congr
      intro e he
      have hle := hx e he
      by_cases hs : e.read x = (e.cap : Rat)
      · have hd0 := hstays e he hs
        simp [Reading.affine, hs, hd0, Rat.mul_zero, Rat.add_zero]
      · have hlt : e.read x < (e.cap : Rat) := by grind
        simp [hlt]
    rw [heq, List.length_filter_lt_length_iff_exists]
    exact ⟨first, List.mem_filter.mpr ⟨hf, by simpa using ht⟩, by simp [hhit]⟩

theorem pinned_dominates {rows : List (Reading I)} {score : Vector I → Rat}
    (trap : Trapped rows) (convex : NoPeak rows score) {x : Vector I} (hx : Feasible rows x) :
    ∃ y : Vector I, Feasible rows y ∧ Pinned rows y ∧ score x ≤ score y := by
  generalize hlen : (slack rows x).length = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases hp : Pinned rows x
    · exact ⟨x, hx, hp, by grind⟩
    · classical
      unfold Pinned at hp
      obtain ⟨v, hv⟩ := Classical.not_forall.mp hp
      obtain ⟨hv, hn⟩ := Classical.not_imp.mp hv
      have hneg : reverse v ≠ fun _ => 0 := by
        intro h
        apply hn
        funext i
        have hi := congrFun h i
        simp only [reverse] at hi
        grind
      have hnv : ∀ g ∈ rows, g.read x = (g.cap : Rat) → g.read (reverse v) = 0 := by
        intro g hg he
        simp [hv g hg he]
      have cross (w : Vector I) (hn : w ≠ fun _ => 0) : ∃ g ∈ rows, 0 < g.read w := by
        apply Classical.byContradiction
        intro h
        apply hn
        apply trap w
        intro e he
        apply Classical.byContradiction
        intro he'
        exact h ⟨e, he, by grind⟩
      obtain ⟨l, hl, hleft, hls⟩ := advance hx hnv (cross _ hneg)
      obtain ⟨r, hr, hright, hrs⟩ := advance hx hv (cross _ hn)
      rcases convex x v l r hl hr hleft hright with h | h
      · obtain ⟨y, hy, hyp, hw⟩ := ih _ (by omega) hleft rfl
        exact ⟨y, hy, hyp, by grind⟩
      · obtain ⟨y, hy, hyp, hw⟩ := ih _ (by omega) hright rfl
        exact ⟨y, hy, hyp, by grind⟩

end LeanProofs.LaminatedGauge
