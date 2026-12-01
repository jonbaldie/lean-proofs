import LeanProofs.Research.LaminatedGauge.Path

namespace LeanProofs.LaminatedGauge

/-- The denominator spectrum of products of one bounded factor per course. -/
def ProductDenominator (n L d : Nat) : Prop :=
  ∃ factors : List Nat, factors.length = L ∧ (∀ a ∈ factors, 0 < a ∧ a ≤ n) ∧ factors.prod = d

def successorValue (z : Fin L → Rat) (r : Fin L) : Rat :=
  if h : r.val + 1 < L then z ⟨r.val+1, h⟩ else 0

private theorem successorValue_zero {z : Fin (L+1) → Rat} :
    successorValue z 0 = (List.ofFn fun i : Fin L => z i.succ).headD 0 := by
  cases L with
  | zero => simp [successorValue]
  | succ L =>
    have h : (0 : Fin (L+2)).val + 1 < L+2 := by change 1 < L+2; omega
    simp only [successorValue, dite_eq_left h, List.ofFn_succ, List.headD_cons]
    congr 1

theorem successorValue_succ {z : Fin (L+1) → Rat} (i : Fin L) :
    successorValue z i.succ = successorValue (fun j : Fin L => z j.succ) i := by
  unfold successorValue
  have hh : i.succ.val + 1 < L+1 ↔ i.val + 1 < L := by simp only [Fin.val_succ]; omega
  by_cases h : i.val + 1 < L
  · rw [dite_eq_left h, dite_eq_left (hh.mpr h)]
    congr 1
  · rw [dite_eq_right h, dite_eq_right (mt hh.mp h)]

theorem solution_ofFn_iff {links : Fin L → Link} {z : Fin L → Rat} :
    Solution (List.ofFn links) (List.ofFn z) ↔ ∀ r, (links r).Holds (z r) (successorValue z r) := by
  induction L with
  | zero =>
    simp only [List.ofFn_zero]
    exact ⟨fun _ r => Fin.elim0 r, fun _ => .nil⟩
  | succ L ih =>
    simp only [List.ofFn_succ, Solution.cons_iff, ← successorValue_zero, ih, ← successorValue_succ]
    constructor
    · intro ⟨h0, hs⟩ r
      exact Fin.cases h0 hs r
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

private theorem prod_ofFn_mul {f g : Fin L → Nat} :
    (List.ofFn fun i => f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [List.ofFn_succ, List.prod_cons, ih]
    ac_rfl

private theorem dvd_prod_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right a l.prod
    · exact Nat.dvd_mul_left_of_dvd (ih h) _

/-- A local elimination uses a single layer factor, either on its outgoing link or in reconstruction. -/
structure LocalForm (n : Nat) (x : Fin (n+1) → Rat) (next : Rat) where
  link : Link
  factor : Nat
  factor_pos : 0 < factor
  factor_bound : factor ≤ n
  on : ∀ d, On d (x 0) → On d next → ∀ i, On (factor*d) (x i)
  exclusive : link.row ≠ none → factor = 1
  slope_bound : ∀ a k, link.row = some (a,k) → a ≤ n

private theorem LocalForm.layer_bound (hn : 0 < n) (f : LocalForm n x next) :
    0 < f.factor * max 1 f.link.slope ∧ f.factor * max 1 f.link.slope ≤ n := by
  refine ⟨Nat.mul_pos f.factor_pos (by omega), ?_⟩
  cases hr : f.link.row with
  | none => simpa [Link.slope, hr] using f.factor_bound
  | some row =>
    obtain ⟨a,k⟩ := row
    have h := f.slope_bound a k hr
    have he := f.exclusive (by simp [hr])
    simp [Link.slope, hr, he]
    omega

/-- Product of the layer factors bounds every coordinate, not only the references. -/
theorem product_grid_of_unique_links {n L : Nat} (hn : 0 < n)
    (x : Fin L → Fin (n+1) → Rat)
    (forms : ∀ r, LocalForm n (x r) (successorValue (fun j => x j 0) r))
    (hs : ∀ r, (forms r).link.Holds (x r 0) (successorValue (fun j => x j 0) r))
    (hu : ∀ z : Fin L → Rat,
      (∀ r, (forms r).link.Holds (z r) (successorValue z r)) → z = fun r => x r 0) :
    ∃ d, ProductDenominator n L d ∧ ∀ r i, On d (x r i) := by
  let links : Fin L → Link := fun r => (forms r).link
  let z : Fin L → Rat := fun r => x r 0
  have hsol : Solution (List.ofFn links) (List.ofFn z) := solution_ofFn_iff.mpr hs
  have huniq : ∀ ys, Solution (List.ofFn links) ys → ys = List.ofFn z := by
    intro ys hy
    have hl : ys.length = L := hy.length_eq.trans List.length_ofFn
    let v (r : Fin L) := ys[r.val]'(by omega)
    have hv : List.ofFn v = ys := by
      apply List.ext_getElem
      · simp [hl]
      · intro i hi hj
        rw [List.getElem_ofFn]
    rw [← hv] at hy ⊢
    exact congrArg List.ofFn (hu v (solution_ofFn_iff.mp hy))
  let d := denominator (List.ofFn links)
  have hd : ∀ r, On d (z r) := fun r =>
    (path_denominator hsol huniq).2 _ (List.mem_ofFn.mpr ⟨r,rfl⟩)
  have ht (r : Fin L) : On d (successorValue z r) := by
    unfold successorValue
    split
    · exact hd _
    · exact On.zero _
  let factor : Fin L → Nat := fun r => (forms r).factor
  let slope : Fin L → Nat := fun r => max 1 (links r).slope
  let fs := List.ofFn fun r => factor r * slope r
  refine ⟨fs.prod, ⟨fs, List.length_ofFn, ?_, rfl⟩, ?_⟩
  · intro a ha
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp ha
    exact (forms r).layer_bound hn
  · intro r i
    have hr : On (factor r * d) (x r i) := (forms r).on d (hd r) (ht r) i
    have hdiv : factor r ∣ (List.ofFn factor).prod :=
      dvd_prod_of_mem (List.mem_ofFn.mpr ⟨r,rfl⟩)
    have he : fs.prod = (List.ofFn factor).prod * d := by
      rw [show fs.prod = _ from prod_ofFn_mul (f := factor) (g := slope)]
      simp only [d, denominator, List.map_ofFn, slope, Function.comp_def]
    rw [he]
    exact hr.of_dvd (Nat.mul_dvd_mul_right hdiv _)

end LeanProofs.LaminatedGauge
