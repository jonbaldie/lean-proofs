import LeanProofs.Research.ProtectedEraser.Seeds

namespace LeanProofs.Research.ProtectedEraser

open LeanProofs.Results.EraserFork

private theorem repeatsAfter_replicate_end (x : Letter) (n : Nat) (tail : Word) :
    repeatsAfter x (List.replicate n x ++ tail) = n + repeatsAfter x tail := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, repeatsAfter, ih]; omega

theorem constant_optimal (x : Letter) (n : Nat) (ge : 3 ≤ n) :
    Optimal (List.replicate n x) (4 * n - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have pal : InPalette x (other x) (List.replicate (k + 1) x) :=
    fun _ h => Or.inl (List.eq_of_mem_replicate h)
  have rep : repeats (List.replicate (k + 1) x) = k := by
    simpa [List.replicate_succ, repeats, repeatsAfter] using repeatsAfter_replicate_end x k []
  have m : (List.replicate (k + 1) x).length + 3 * repeats (List.replicate (k + 1) x) = 4 * (k + 1) - 3 := by
    simp [rep]; omega
  have h := binary_optimal (Ne.symm (other_ne x)) pal
  rwa [binaryCost, m, ite_eq_right (by omega : 4 * (k + 1) - 3 ≠ 1),
    ite_eq_right (by omega : ¬ (4 * (k + 1) - 3 = 2 ∨ 4 * (k + 1) - 3 = 4))] at h

theorem one_change_optimal (x y : Letter) (ne : x ≠ y) (n : Nat) (ge : 3 ≤ n) :
    Optimal (List.replicate (n - 1) x ++ [y]) (4 * n - 6) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
  let t := List.replicate (n - 1) x ++ [y]
  have pal : InPalette x y t := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (List.mem_singleton.mp h)
  have rep : repeats t = k := by
    simpa [t, hk, List.replicate_succ, repeats, repeatsAfter, ne] using repeatsAfter_replicate_end x k [y]
  have m : t.length + 3 * repeats t = 4 * n - 6 := by
    simp [t, rep]; omega
  have h := binary_optimal ne pal
  rwa [binaryCost, m, ite_eq_right (by omega : 4 * n - 6 ≠ 1),
    ite_eq_right (by omega : ¬ (4 * n - 6 = 2 ∨ 4 * n - 6 = 4))] at h

theorem pair_optimal (x y : Letter) : Optimal [x,y] 5 := by
  by_cases h : x = y
  · subst y
    simpa [binaryCost, repeats, repeatsAfter] using
      binary_optimal (t := [x,x]) (Ne.symm (other_ne x)) (by simp [InPalette])
  · simpa [binaryCost, repeats, repeatsAfter, h] using
      binary_optimal (t := [x,y]) h (by simp [InPalette])

theorem nonconstant_fits {t : Word} (hc : ¬ Constant t) (ge : 3 ≤ t.length) :
    Fits t (4 * t.length - 6) := by
  suffices h : ∀ n (v : Word), v.length = n → ¬ Constant v → 3 ≤ n → Fits v (4 * n - 6) from
    h _ t rfl hc ge
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v len nc ge
    by_cases small : n ≤ 4
    · simpa only [len] using short_nonconstant_fits nc (by omega) (by omega)
    obtain ⟨x, y, r, rfl⟩ : ∃ x y r, v = x :: y :: r := by
      cases v with
      | nil => simp at len; omega
      | cons x v => cases v with
        | nil => simp at len; omega
        | cons y r => exact ⟨x,y,r,rfl⟩
    simp only [List.length_cons] at len
    have size : 3 ≤ r.length := by omega
    by_cases htail : Constant r
    · obtain ⟨z, eq⟩ := constant_iff_replicate.mp htail
      let m := r.length - 2
      let u := x :: y :: List.replicate m z
      have split : x :: y :: r = u ++ [z,z] := by
        have lens : r.length = m + 2 := by dsimp [m]; omega
        have hr : r = List.replicate (m + 2) z := eq.trans (congrArg (List.replicate · z) lens)
        rw [hr, ← List.replicate_append_replicate]
        rfl
      have hu : ¬ Constant u := by
        rintro ⟨v, hv⟩
        have hmem : z ∈ u := by simp [u, List.mem_replicate, show m ≠ 0 by dsimp [m]; omega]
        apply nc
        rw [split]
        refine ⟨v, fun j hj => ?_⟩
        rcases List.mem_append.mp hj with hj | hj
        · exact hv j hj
        · simpa [show j = z by simpa using hj] using hv z hmem
      have lu : u.length = r.length := by simp [u, m]; omega
      have fit := ih u.length (by omega) u rfl hu (by omega)
      have ext := fit.snoc_pair z z
      rw [split]
      apply ext.mono
      have := pairPrice_le z z
      omega
    · have fit := (ih r.length (by omega) r rfl htail size).cons_pair x y
      apply fit.mono
      have := pairPrice_le x y
      omega

theorem maximal_target_iff {t : Word} (ge : 3 ≤ t.length) :
    Optimal t (4 * t.length - 3) ↔ Constant t := by
  constructor
  · intro h
    by_cases hc : Constant t
    · exact hc
    · have ht := (h.budget_iff _).mp (nonconstant_fits hc ge)
      omega
  · intro hc
    obtain ⟨x, eq⟩ := constant_iff_replicate.mp hc
    exact Eq.subst (motive := fun t' => Optimal t' (4 * t.length - 3)) eq.symm (constant_optimal x t.length ge)

theorem worst_budget_iff (n budget : Nat) (ge : 3 ≤ n) :
    (∀ t : Word, t.length = n → Fits t budget) ↔ 4 * n - 3 ≤ budget := by
  constructor
  · intro h
    exact ((constant_optimal .a n ge).budget_iff budget).mp (h _ (by simp))
  · intro hb t ht
    by_cases c : Constant t
    · exact ((maximal_target_iff (by omega)).mpr c).1.mono (by omega)
    · exact (nonconstant_fits c (by omega)).mono (by omega)

theorem worst_nonconstant_budget_iff (n budget : Nat) (ge : 3 ≤ n) :
    (∀ t : Word, t.length = n → ¬ Constant t → Fits t budget) ↔ 4 * n - 6 ≤ budget := by
  constructor
  · intro h
    have len : (List.replicate (n - 1) Letter.a ++ [Letter.b]).length = n := by simp; omega
    have nonconst : ¬ Constant (List.replicate (n - 1) Letter.a ++ [Letter.b]) := by
      rintro ⟨x, hx⟩
      have ha := hx .a (List.mem_append_left _ (by simp [List.mem_replicate, show n - 1 ≠ 0 by omega]))
      have hb := hx .b (by simp)
      exact Letter.noConfusion (ha.trans hb.symm)
    exact ((one_change_optimal .a .b (by decide) n ge).budget_iff budget).mp (h _ len nonconst)
  · intro hb t ht hc
    exact (nonconstant_fits hc (by omega)).mono (by omega)

end LeanProofs.Research.ProtectedEraser
