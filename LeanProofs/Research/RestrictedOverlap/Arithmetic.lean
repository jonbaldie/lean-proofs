import Std

namespace RestrictedOverlap

/-- A half-length factor is long enough for the collision loss to be at most 1/n. -/
theorem cube_le_half_power {q n : Nat} (hq : 2 ≤ q) (hn : 128 ≤ n) :
    n^3 ≤ q^(n/2) := by
  apply Nat.le_trans _ (Nat.pow_le_pow_left hq _)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 129
    · have : n = 128 ∨ n = 129 := by omega
      rcases this with rfl | rfl <;> decide
    · have prev := ih (n-2) (by omega) (by omega)
      have inc : 8*n ≤ 9*(n-2) := by omega
      have scale := Nat.pow_le_pow_left inc 3
      simp only [Nat.mul_pow] at scale
      have growth : n^3 ≤ (n-2)^3 * 2 := by omega
      have exp : n/2 = (n-2)/2+1 := by omega
      rw [exp, Nat.pow_succ]
      exact Nat.le_trans growth (Nat.mul_le_mul_right 2 prev)

end RestrictedOverlap
