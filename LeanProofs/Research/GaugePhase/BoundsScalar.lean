import Std

namespace LeanProofs.GaugePhase.BoundsScalar

open Lean.Grind

theorem square_div_nonneg (b s : Rat) (hs : 0 < s) : 0 ≤ b * b / s := by
  have hs' : 0 ≤ s⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hs)
  have hsq : 0 ≤ b * b := by
    simpa only [Semiring.pow_two] using (OrderedRing.sq_nonneg (a := b))
  exact Rat.mul_nonneg hsq hs'

theorem full_square (α b d s : Rat) (hα : α < 1) (hs : 0 < s) :
    (b / (1 - α) + d) * (b / (1 - α) + d) / s -
      (2 * ((b / (1 - α)) / s) * d + α * (b / (1 - α)) * ((b / (1 - α)) / s)) =
      b * b / s / (1 - α) + d * d / s := by
  have hk : 1 - α ≠ 0 := by grind
  have hs' : s ≠ 0 := by grind
  grind => ring

theorem half_square (ρ b d s : Rat) (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : 0 < s) :
    (b + d) * (b + d) / s / 2 - (d * d / s) / ρ ≤ (b * b / s) / (2 - ρ) := by
  have hκ : 0 < 2 - ρ := by grind
  have hρ₀ : ρ ≠ 0 := by grind
  have hs₀ : s ≠ 0 := by grind
  have hκ₀ : 2 - ρ ≠ 0 := by grind
  let k : Rat := 2 * s * ρ * (2 - ρ)
  have hk : 0 < k := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) hs) hρ) hκ
  have hsq : 0 ≤ ((2 - ρ) * d - ρ * b) * ((2 - ρ) * d - ρ * b) := by
    simpa only [Semiring.pow_two] using (OrderedRing.sq_nonneg (a := (2 - ρ) * d - ρ * b))
  have hgap :
      (b * b / s / (2 - ρ) - ((b + d) * (b + d) / s / 2 - (d * d / s) / ρ)) * k =
        ((2 - ρ) * d - ρ * b) * ((2 - ρ) * d - ρ * b) := by
    dsimp [k]
    grind => ring
  apply Rat.le_of_mul_le_mul_right _ hk
  grind

end LeanProofs.GaugePhase.BoundsScalar
