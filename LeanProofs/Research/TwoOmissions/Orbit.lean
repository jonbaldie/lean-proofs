import LeanProofs.Research.TwoOmissions.Basic

namespace TwoOmissions

variable {n : Nat}

def iter (b : Q n → Q n) (x : Q n) : Nat → Q n
  | 0 => x
  | k+1 => b (iter b x k)

private theorem iter_add (b : Q n → Q n) (x : Q n) (i j : Nat) :
    iter b (iter b x i) j = iter b x (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg b ih

private theorem leastReturn {b : Q n → Q n} {e : Q n} (k : Nat)
    (hk : 0 < k ∧ iter b e k = e) :
    ∃ p, (0 < p ∧ iter b e p = e) ∧ ∀ j, 0 < j → j < p → iter b e j ≠ e := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, 0 < j ∧ j < k ∧ iter b e j = e
    · obtain ⟨j, hj, hjk, he⟩ := h
      exact ih j hjk ⟨hj, he⟩
    · exact ⟨k, hk, fun j hj hjk he => h ⟨j, hj, hjk, he⟩⟩

private theorem sizeOfSurjection {s t : Nat} (f : Q s → Q t) (onto : ∀ y, ∃ x, f x = y) :
    t ≤ s := by
  have cover : List.finRange t ⊆ (List.finRange s).map f := by
    intro y _
    obtain ⟨x, hx⟩ := onto y
    exact List.mem_map.2 ⟨x, List.mem_finRange x, hx⟩
  simpa using (List.nodup_finRange t).length_le_of_subset cover

/-- Enumerate a transitive finite permutation orbit starting from the excluded state. -/
theorem orbitLabels (b : Q n → Q n) (e : Q n) (onto : ∀ y, ∃ x, b x = y)
    (orbit : ∀ y, ∃ k, iter b e k = y) :
    ∃ label : Q n → Q n, (∀ x y, label x = label y → x = y) ∧
      (∀ y, ∃ x, label x = y) ∧ (∀ i : Q n, i.val = 0 → label i = e) ∧
      ∀ i, label (rot i 1) = b (label i) := by
  obtain ⟨last, hl⟩ := onto e
  obtain ⟨k, hk⟩ := orbit last
  have hret : iter b e (k+1) = e := (congrArg b hk).trans hl
  obtain ⟨p, ⟨hp, hperiod⟩, first⟩ := leastReturn (k+1) ⟨by omega, hret⟩
  let f (i : Q p) := iter b e i.val
  have period (j : Nat) : iter b e (p+j) = iter b e j := by
    rw [← iter_add, hperiod]
  have covered (j : Nat) : ∃ i : Q p, f i = iter b e j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hj : j < p
      · exact ⟨⟨j, hj⟩, rfl⟩
      · obtain ⟨i, hi⟩ := ih (j-p) (by omega)
        rw [← period (j-p), show p+(j-p)=j by omega] at hi
        exact ⟨i, hi⟩
  have surj (y : Q n) : ∃ i : Q p, f i = y := by
    obtain ⟨j, rfl⟩ := orbit y
    exact covered j
  have different (i j : Q p) (hij : i.val < j.val) : f i ≠ f j := by
    intro he
    have eqn := congrArg (fun u => iter b u (p-j.val)) he
    change iter b (iter b e i.val) (p-j.val) = iter b (iter b e j.val) (p-j.val) at eqn
    rw [iter_add, iter_add, show j.val+(p-j.val)=p by omega, hperiod] at eqn
    exact first _ (by omega) (by omega) eqn
  have inj (i j : Q p) (he : f i = f j) : i = j := by
    apply Fin.ext
    by_cases h : i.val < j.val
    · exact False.elim (different i j h he)
    · by_cases h' : j.val < i.val
      · exact False.elim (different j i h' he.symm)
      · omega
  let g (y : Q n) := Classical.choose (surj y)
  have rightInv (y : Q n) : f (g y) = y := Classical.choose_spec (surj y)
  have surj' (i : Q p) : ∃ y, g y = i := ⟨f i, inj _ _ (rightInv (f i))⟩
  have size := Nat.le_antisymm (sizeOfSurjection g surj') (sizeOfSurjection f surj)
  subst p
  refine ⟨f, inj, surj, ?_, ?_⟩
  · intro i hi
    simp [f, hi, iter]
  · intro i
    change iter b e ((i.val+1)%n) = iter b e (i.val+1)
    by_cases h : i.val+1 < n
    · rw [Nat.mod_eq_of_lt h]
    · have hi := i.isLt
      rw [show i.val+1=n by omega, Nat.mod_self]
      exact hperiod.symm

end TwoOmissions
