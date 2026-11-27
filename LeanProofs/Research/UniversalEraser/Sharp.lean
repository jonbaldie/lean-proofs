import LeanProofs.Research.UniversalEraser.AtThreshold
import LeanProofs.Research.UniversalEraser.Small
import LeanProofs.Research.UniversalEraser.Periodic

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Research.ProtectedEraser LeanProofs.Results.EraserFork

theorem three_lower_bound {s : Word} (ha : AdjFrom none s) (hc : TopCovers s 3) :
    19 ≤ s.length := by
  have lower := two_sided_lower_bound ha hc (by decide)
  apply Nat.le_of_not_gt
  intro h
  have len : s.length = 18 := by omega
  apply exclude_eighteen ha hc len
  · exact threshold_first_block ha hc (by decide) (by simp [len])
  · apply threshold_first_block (protected_reverse ha) (topCovers_reverse hc) (by decide)
    simp [len]

theorem four_lower_bound {s : Word} (ha : AdjFrom none s) (hc : TopCovers s 4) :
    25 ≤ s.length := by
  have lower := sharp_odd_lower_bound ha hc (by decide)
  apply Nat.le_of_not_gt
  intro h
  have len : s.length = 24 := by omega
  apply exclude_twentyfour ha hc len
  · exact threshold_first_block ha hc (by decide) (by simp [len])
  · apply threshold_first_block (protected_reverse ha) (topCovers_reverse hc) (by decide)
    simp [len]

theorem sharp_lower_odd_or_small {s : Word} {n : Nat} (hs : Host s n) (h : n ≤ 4 ∨ n % 2 = 1) :
    periodicLength n ≤ s.length := by
  have top : TopCovers s n := fun t ht => hs.2 t (Nat.le_of_eq ht)
  by_cases large : 4 < n
  · have odd : n % 2 = 1 := by omega
    have lower := sharp_odd_lower_bound hs.1 top (by omega)
    simp [periodicLength,show n ≠ 0 by omega,show n ≠ 2 by omega,odd]
    omega
  · obtain rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    · exact Nat.zero_le _
    · exact singleton_lower_bound hs.1 ⟨hs.2 [] (by decide), top⟩
    · exact pair_lower_bound hs.1 top
    · exact three_lower_bound hs.1 top
    · exact four_lower_bound hs.1 top

theorem sharp_budget_iff (n budget : Nat) (h : n ≤ 4 ∨ n % 2 = 1) :
    (∃ s : Word, Host s n ∧ s.length ≤ budget) ↔ periodicLength n ≤ budget := by
  constructor
  · rintro ⟨s,host,len⟩
    exact Nat.le_trans (sharp_lower_odd_or_small host h) len
  · intro len
    exact ⟨_, periodic_host n, (periodic_host_length n).symm ▸ len⟩

theorem odd_minimum (n budget : Nat) (odd : n % 2 = 1) :
    (∃ s : Word, Host s n ∧ s.length ≤ budget) ↔ 5*n+4 ≤ budget := by
  rw [sharp_budget_iff n budget (Or.inr odd)]
  simp [periodicLength,show n ≠ 0 by omega,show n ≠ 2 by omega,odd]

theorem four_minimum (budget : Nat) :
    (∃ s : Word, Host s 4 ∧ s.length ≤ budget) ↔ 25 ≤ budget :=
  sharp_budget_iff _ _ (Or.inl (by decide))

end LeanProofs.Research.UniversalEraser
