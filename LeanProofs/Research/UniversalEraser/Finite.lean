import LeanProofs.Research.ProtectedEraser.Proof

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork
open LeanProofs.Research.ProtectedEraser

private def atHead (x : Letter) : Word → List Word
  | [] => []
  | y :: ys =>
    if x = y then [ys] else
      match ys with
      | [] => []
      | z :: zs => if x = z then [zs] else []

def oneStep : Word → List Word
  | [] => []
  | x :: xs => atHead x xs ++ (oneStep xs).map (x :: ·)

private theorem atHead_sound {x : Letter} {xs v : Word}
    (h : v ∈ atHead x xs) : Step (x :: xs) v := by
  cases xs with
  | nil => simp [atHead] at h
  | cons y ys =>
    by_cases hxy : x = y
    · subst y
      simp [atHead] at h
      subst v
      exact Step.pair [] ys x
    · cases ys with
      | nil => simp [atHead, hxy] at h
      | cons z zs =>
        by_cases hxz : x = z
        · subst z
          simp [atHead, hxy] at h
          subst v
          exact Step.sandwich [] zs x y hxy
        · simp [atHead, hxy, hxz] at h

private theorem step_cons (x : Letter) {u v : Word} (h : Step u v) :
    Step (x :: u) (x :: v) := by
  cases h with
  | pair p q y => exact Step.pair (x :: p) q y
  | sandwich p q y z hyz => exact Step.sandwich (x :: p) q y z hyz

private theorem oneStep_sound {u v : Word} (h : v ∈ oneStep u) : Step u v := by
  induction u generalizing v with
  | nil => simp [oneStep] at h
  | cons x xs ih =>
    rcases List.mem_append.mp h with head | later
    · exact atHead_sound head
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp later
      exact step_cons x (ih hw)

private theorem oneStep_prefix (p : Word) {u v : Word} (h : v ∈ oneStep u) :
    p ++ v ∈ oneStep (p ++ u) := by
  induction p with
  | nil => exact h
  | cons x p ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

theorem mem_oneStep {u v : Word} : v ∈ oneStep u ↔ Step u v := by
  refine ⟨oneStep_sound, ?_⟩
  intro h
  cases h with
  | pair p q x =>
    rw [List.append_assoc]
    apply oneStep_prefix p (u := x :: x :: q)
    apply List.mem_append_left
    simp [atHead]
  | sandwich p q x y hxy =>
    rw [List.append_assoc]
    apply oneStep_prefix p (u := x :: y :: x :: q)
    apply List.mem_append_left
    simp [atHead, hxy]

private def layers : Nat → List Word → List Word
  | 0, front => front
  | n + 1, front => front ++ layers n (front.flatMap oneStep).eraseDups

private theorem mem_layers {n : Nat} {front : List Word} {v : Word}
    (bound : ∀ u ∈ front, u.length ≤ 2 * n + 1) :
    v ∈ layers n front ↔ ∃ u ∈ front, Steps u v := by
  induction n generalizing front with
  | zero =>
    constructor
    · exact fun hv => ⟨v, hv, .refl _⟩
    · rintro ⟨u, hu, h⟩
      cases h with
      | refl => exact hu
      | tail s _ => have := bound u hu; have := step_length s; omega
  | succ n ih =>
    have smaller : ∀ w ∈ (front.flatMap oneStep).eraseDups, w.length ≤ 2 * n + 1 := by
      intro w hw
      obtain ⟨u, hu, s⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hw)
      have := step_length (mem_oneStep.mp s)
      have := bound u hu
      omega
    rw [layers, List.mem_append, ih smaller]
    constructor
    · rintro (hv | ⟨w, hw, path⟩)
      · exact ⟨v, hv, .refl _⟩
      · obtain ⟨u, hu, s⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hw)
        exact ⟨u, hu, .tail (mem_oneStep.mp s) path⟩
    · rintro ⟨u, hu, path⟩
      cases path with
      | refl => exact Or.inl hu
      | tail s rest =>
        exact Or.inr ⟨_, List.mem_eraseDups.mpr (List.mem_flatMap.mpr
          ⟨_, hu, mem_oneStep.mpr s⟩), rest⟩

/-- Every step removes at least two letters, so this many layers exhaust reachability. -/
def reducts (u : Word) : List Word := (layers (u.length / 2) [u]).eraseDups

theorem mem_reducts {u v : Word} : v ∈ reducts u ↔ Steps u v := by
  have bound : ∀ w ∈ [u], w.length ≤ 2 * (u.length / 2) + 1 := by
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    omega
  simp [reducts, List.mem_eraseDups, mem_layers bound]

def reaches (u v : Word) : Bool := (reducts u).contains v

theorem reaches_iff {u v : Word} : reaches u v = true ↔ Steps u v := by
  simp [reaches, mem_reducts]

def UniversalAt (k : Nat) (w : Word) : Prop :=
  Steps w [] ∧ ∀ t : Word, t.length = k → Steps w t

private def alphabet : List Letter := [.a, .b, .c]

private def targets : Nat → List Word
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun x => (targets n).map (x :: ·)

private theorem mem_targets {n : Nat} {w : Word} : w ∈ targets n ↔ w.length = n := by
  induction n generalizing w with
  | zero => exact List.mem_singleton.trans List.length_eq_zero_iff.symm
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact congrArg Nat.succ (ih.mp hs)
    · cases w with
      | nil => intro h; contradiction
      | cons x s =>
        intro len
        refine List.mem_flatMap.mpr ⟨x, by cases x <;> decide, ?_⟩
        exact List.mem_map.mpr ⟨s, ih.mpr (Nat.succ.inj len), rfl⟩

/-- Decide universality at one target length, including erasure of the entire source. -/
def covers (w : Word) (k : Nat) : Bool :=
  let outputs := reducts w
  ([] :: targets k).all outputs.contains

theorem covers_iff {w : Word} {k : Nat} : covers w k = true ↔ UniversalAt k w := by
  simp [covers, UniversalAt, List.all_eq_true, mem_targets, mem_reducts]

open Letter in
def singletonWitness : Word := [a, b, a, b, c, a, c, a, c]

open Letter in
def pairWitness : Word := [a, b, a, b, c, a, c, a, c, b, c, b, c]

theorem singletonWitness_spec :
    singletonWitness.length = 9 ∧ AdjFrom none singletonWitness ∧ UniversalAt 1 singletonWitness := by
  exact ⟨rfl, by simp [singletonWitness, AdjFrom], covers_iff.mp (by decide)⟩

theorem pairWitness_spec :
    pairWitness.length = 13 ∧ AdjFrom none pairWitness ∧ UniversalAt 2 pairWitness := by
  exact ⟨rfl, by simp [pairWitness, AdjFrom], covers_iff.mp (by decide)⟩

private theorem lift_gap {d g r t : Word} {x : Letter} (p q : Word) (erase : Steps d [])
    (eq : p ++ q = g ++ x :: r) (eg : Steps g []) (rest : Steps r t) :
    ∃ g' r', p ++ d ++ q = g' ++ x :: r' ∧ Steps g' [] ∧ Steps r' t := by
  rcases List.append_eq_append_iff.mp eq with ⟨s, rfl, rfl⟩ | ⟨s, rfl, e⟩
  · refine ⟨p ++ d ++ s, r, by simp, ?_, rest⟩
    exact (Steps.context p s erase).trans (by simpa using eg)
  · cases s with
    | nil =>
      simp only [List.append_nil, List.nil_append] at *
      subst q
      refine ⟨g ++ d, r, by simp, ?_, rest⟩
      simpa using (Steps.context g [] erase).trans (by simpa using eg)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨g, zs ++ d ++ q, by simp, eg, ?_⟩
      exact (Steps.context zs q erase).trans (by simpa using rest)

/-- Everything to the left of the first survivor erases independently. -/
theorem first_survivor {s t : Word} {x : Letter} (h : Steps s (x :: t)) :
    ∃ p q, s = p ++ x :: q ∧ Steps p [] ∧ Steps q t := by
  generalize eq : x :: t = u at h
  induction h with
  | refl => exact ⟨[], t, eq.symm, .refl _, .refl _⟩
  | tail step _ ih =>
    obtain ⟨g, r, e, eg, er⟩ := ih eq
    cases step with
    | pair p q y =>
      exact lift_gap p q (.tail (Step.pair [] [] y) (.refl _)) e eg er
    | sandwich p q y z ne =>
      exact lift_gap p q (.tail (Step.sandwich [] [] y z ne) (.refl _)) e eg er

private theorem adj_prefix (p s : Word) (z : Option Letter) (h : AdjFrom z (p ++ s)) :
    AdjFrom z p := by
  induction p generalizing z with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1, ih _ h.2⟩

private theorem adj_none {w : Word} {z : Option Letter} (h : AdjFrom z w) : AdjFrom none w := by
  cases w with
  | nil => trivial
  | cons => exact ⟨Or.inl rfl, h.2⟩

private def GapSize (n : Nat) : Prop := n = 0 ∨ n = 3 ∨ 5 ≤ n

private theorem erase_gap {w : Word} (h : Steps w []) (adj : AdjFrom none w) : GapSize w.length := by
  cases h with
  | refl => exact Or.inl rfl
  | tail step rest =>
    have hl := protected_step_length adj step
    cases rest with
    | refl => exact Or.inr (Or.inl (by simpa using hl))
    | tail s _ => have d := step_length s; exact Or.inr (Or.inr (by omega))

private theorem pair_positions {w : Word} {x y : Letter} (adj : AdjFrom none w) (h : Steps w [x, y]) :
    ∃ i j k : Nat, GapSize i ∧ GapSize j ∧ GapSize k ∧ w.length = i + j + k + 2 ∧
      w[i]? = some x ∧ w[w.length - (k + 1)]? = some y ∧ (x = y → j ≠ 0) := by
  obtain ⟨p, s, rfl, ep, hs⟩ := first_survivor h
  obtain ⟨m, q, rfl, em, eq⟩ := first_survivor hs
  obtain ⟨z, hx⟩ := adj_suffix p _ none adj
  obtain ⟨z', hy⟩ := adj_suffix m _ (some x) hx.2
  refine ⟨p.length, m.length, q.length, erase_gap ep (adj_prefix _ _ _ adj),
    erase_gap em (adj_none (adj_prefix _ _ _ hx.2)), erase_gap eq (adj_none hy.2), ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp
  · have eq : p ++ x :: (m ++ y :: q) = (p ++ x :: m) ++ y :: q := by simp
    rw [eq]
    have idx : ((p ++ x :: m) ++ y :: q).length - (q.length + 1) = (p ++ x :: m).length := by
      simp
      omega
    rw [idx, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rintro rfl e
    obtain rfl := List.length_eq_zero_iff.mp e
    simpa [AdjFrom] using hx.2.1

private theorem omit_two (a b : Option Letter) : ∃ marker : Letter, a ≠ some marker ∧ b ≠ some marker := by
  let marker := choose a (b.getD .a)
  refine ⟨marker, (choose_prev a _).elim (by rintro rfl; simp) id, ?_⟩
  cases b with
  | none => simp
  | some z => simpa [marker] using Ne.symm (choose_ne a z)

/-- In a shorter source, two copies of a letter absent from both ends force all three
gaps to have length three. A second pair then needs one of those same two positions. -/
theorem pair_lower_bound {w : Word} (adj : AdjFrom none w)
    (pairs : ∀ t : Word, t.length = 2 → Steps w t) : 13 ≤ w.length := by
  obtain ⟨marker, head, last⟩ := omit_two w[0]? w[w.length - 1]?
  obtain ⟨i, j, k, hi, hj, hk, len, left, right, middle⟩ := pair_positions adj (pairs [marker, marker] rfl)
  have : i ≠ 0 := by rintro rfl; contradiction
  have : k ≠ 0 := by rintro rfl; exact last right
  have := middle rfl
  apply Nat.le_of_not_gt
  intro small
  unfold GapSize at *
  obtain rfl : i = 3 := by omega
  obtain rfl : k = 3 := by omega
  obtain ⟨x, xf, xc⟩ := omit_two w[0]? (some marker)
  obtain ⟨y, yl, yc⟩ := omit_two w[w.length - 1]? (some marker)
  obtain ⟨u, v, z, hu, _, hz, total, first, final, _⟩ := pair_positions adj (pairs [x, y] rfl)
  have : u ≠ 0 := by rintro rfl; contradiction
  have : z ≠ 0 := by rintro rfl; exact yl final
  unfold GapSize at hu hz
  have : u = 3 ∨ z = 3 := by omega
  rcases this with rfl | rfl
  · exact xc (left.symm.trans first)
  · exact yc (right.symm.trans final)

private theorem erased_triple {w : Word} (adj : AdjFrom none w) (h : Steps w [])
    (len : w.length = 3) : ∃ x y : Letter, w = [x, y, x] := by
  cases h with
  | refl => contradiction
  | tail step _ =>
    cases step with
    | pair p q x => exact False.elim (adj_no_pair p q x adj)
    | sandwich p q x y _ =>
      simp only [List.length_append, List.length_cons, List.length_nil] at len
      have hp : p.length = 0 := by omega
      have hq : q.length = 0 := by omega
      simp [List.length_eq_zero_iff.mp hp, List.length_eq_zero_iff.mp hq]

/-- Below length nine, reaching all three singletons forces an erasable sandwich
on each side of the middle letter. -/
theorem short_singleton_shape {w : Word} (adj : AdjFrom none w)
    (singles : ∀ x : Letter, Steps w [x]) (short : w.length < 9) :
    ∃ x y marker z v : Letter, w = [x, y, x, marker, z, v, z] := by
  obtain ⟨marker, head, last⟩ := omit_two w[0]? w[w.length - 1]?
  obtain ⟨p, q, rfl, hp, hq⟩ := first_survivor (singles marker)
  have np : p ≠ [] := by rintro rfl; exact head rfl
  have nq : q ≠ [] := by rintro rfl; apply last; simp
  obtain ⟨prev, hs⟩ := adj_suffix p _ none adj
  have ap := adj_prefix p _ _ adj
  have aq := adj_none hs.2
  have lp := erase_gap hp ap
  have lq := erase_gap hq aq
  unfold GapSize at lp lq
  simp only [List.length_append, List.length_cons] at short
  have : p.length ≠ 0 := fun h => np (List.length_eq_zero_iff.mp h)
  have : q.length ≠ 0 := fun h => nq (List.length_eq_zero_iff.mp h)
  obtain ⟨x, y, rfl⟩ := erased_triple ap hp (by omega)
  obtain ⟨z, v, rfl⟩ := erased_triple aq hq (by omega)
  exact ⟨x, y, marker, z, v, rfl⟩

local instance {P : Letter → Prop} [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P .a ∧ P .b ∧ P .c) ⟨fun ⟨ha, hb, hc⟩ x => by cases x <;> assumption,
    fun h => ⟨h .a, h .b, h .c⟩⟩

private theorem seven_fails :
    ∀ x y marker z v : Letter, covers [x, y, x, marker, z, v, z] 1 = false := by decide +kernel

theorem singleton_lower_bound {w : Word} (adj : AdjFrom none w) (u : UniversalAt 1 w) :
    9 ≤ w.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨x, y, marker, z, v, rfl⟩ := short_singleton_shape adj (fun x => u.2 [x] rfl) short
  have yes := covers_iff.mpr u
  rw [seven_fails] at yes
  contradiction

open Letter in
theorem singleton_only_budget_iff (n : Nat) :
    (∃ w : Word, w.length ≤ n ∧ AdjFrom none w ∧ ∀ x : Letter, Steps w [x]) ↔ 7 ≤ n := by
  constructor
  · rintro ⟨w, len, adj, singles⟩
    by_cases short : w.length < 9
    · obtain ⟨_, _, _, _, _, rfl⟩ := short_singleton_shape adj singles short
      exact len
    · omega
  · intro hn
    refine ⟨[a, b, a, b, c, a, c], hn, by simp [AdjFrom], fun x => reaches_iff.mp ?_⟩
    cases x <;> decide

theorem singleton_budget_iff (n : Nat) :
    (∃ w : Word, w.length ≤ n ∧ AdjFrom none w ∧ UniversalAt 1 w) ↔ 9 ≤ n := by
  obtain ⟨len, adj, universal⟩ := singletonWitness_spec
  exact ⟨fun ⟨_, hn, ha, hu⟩ => Nat.le_trans (singleton_lower_bound ha hu) hn,
    fun hn => ⟨singletonWitness, len ▸ hn, adj, universal⟩⟩

theorem pair_budget_iff (n : Nat) :
    (∃ w : Word, w.length ≤ n ∧ AdjFrom none w ∧ UniversalAt 2 w) ↔ 13 ≤ n := by
  obtain ⟨len, adj, universal⟩ := pairWitness_spec
  exact ⟨fun ⟨_, hn, ha, hu⟩ => Nat.le_trans (pair_lower_bound ha hu.2) hn,
    fun hn => ⟨pairWitness, len ▸ hn, adj, universal⟩⟩

end LeanProofs.Research.UniversalEraser
