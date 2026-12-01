import Lean

namespace LeanProofs.TripleMoves.BufferSafety

/-- Within a simultaneous crossing, positive sites advance first. Each pass goes by increasing site. -/
def advanced (negativePass : Bool) (cut site : Nat) (coefficient : Int) : Prop :=
  if 0 < coefficient then negativePass = true ∨ site < cut
  else negativePass = true ∧ site < cut

instance : Decidable (advanced negativePass cut site coefficient) := by
  unfold advanced
  infer_instance

/-- At a tie, a positive crossing ends high and a negative crossing starts high. -/
def high (negativePass : Bool) (cut site : Nat) (coefficient : Int) : Prop :=
  if 0 < coefficient then advanced negativePass cut site coefficient
  else ¬ advanced negativePass cut site coefficient

private theorem no_low_high_low (negativePass : Bool) (cut site : Nat) (a b c : Int)
    (hmean : a - 2 * b + c = 0)
    (hl : ¬ high negativePass cut site a)
    (hm : high negativePass cut (site + 1) b)
    (hr : ¬ high negativePass cut (site + 2) c) : False := by
  by_cases ap : 0 < a <;> by_cases bp : 0 < b <;> by_cases cp : 0 < c <;>
    cases negativePass <;> simp [high, advanced, ap, bp, cp] at hl hm hr <;> omega

/-- The only dangerous errors are the exact lower, upper, lower extremes. At a zero
interpolated row, the tie order forbids that pattern. Errors are scaled by twice the
positive time denominator `D`; `base` is the interpolated entry at the same scale. -/
theorem one_buffer_at_cut (negativePass : Bool) (cut site : Nat) (D base row a b c u v w : Int)
    (hD : 0 < D) (hbase : 0 ≤ base)
    (hu : -D ≤ u ∧ u ≤ D) (hv : -D ≤ v ∧ v ≤ D) (hw : -D ≤ w ∧ w ≤ D)
    (hrow : 2 * (D * row) = base + u - 2 * v + w)
    (hzero : base = 0 → a - 2 * b + c = 0)
    (hl : u = -D → ¬ high negativePass cut site a)
    (hm : v = D → high negativePass cut (site + 1) b)
    (hr : w = -D → ¬ high negativePass cut (site + 2) c) : -1 ≤ row := by
  apply Classical.byContradiction
  intro h
  have hmul := Int.mul_nonneg (a := D) (b := -2 - row) (by omega) (by omega)
  rw [Int.mul_sub] at hmul
  have hneg : D * (-2) = -2 * D := Int.mul_comm ..
  rw [hneg] at hmul
  have ⟨hz, hu', hv', hw'⟩ : base = 0 ∧ u = -D ∧ v = D ∧ w = -D := by omega
  exact no_low_high_low negativePass cut site a b c (hzero hz) (hl hu') (hm hv') (hr hw')

end LeanProofs.TripleMoves.BufferSafety
