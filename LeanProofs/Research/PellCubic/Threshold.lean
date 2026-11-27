import LeanProofs.Research.PellCubic.Encoding
import LeanProofs.Research.PellCubic.Exact

namespace PellCubic

def gap (r h d : Int) : Int :=
  if d < 0 then 2*h*(r^2-h^2) else 2*h*(r-h)*(2*r-h)

private theorem outer_budget (r h : Int) (hh : 0 < h) (hr : h < r) :
    2*h*(r-h)*(2*r-h) ≤ r^2*(4*h) := by
  have hp := Int.mul_nonneg (Int.sq_nonneg h) (show 0 ≤ 3*r-h by omega)
  grind only

private theorem central_budget (r h : Int) (hh : 0 < h) :
    2*h*(r^2-h^2) ≤ r^2*(2*h) := by
  have hp := Int.mul_nonneg (Int.le_of_lt hh) (Int.sq_nonneg h)
  grind only

theorem gap_le_budget (r h d : Int) (hh : 0 < h) (hr : h < r) :
    gap r h d ≤ 4*h*r^2 := by
  unfold gap
  split
  · have hp := Int.mul_nonneg (Int.le_of_lt hh) (Int.sq_nonneg r)
    have := central_budget r h hh
    grind only
  · have := outer_budget r h hh hr
    grind only

open Bands Edit

theorem nearOptimum (r h d : Int) (xs : List Bands.Edit)
    (hh : 0 < h) (hr : 144*h^2 < r) (hd : d = -h ∨ d = h)
    (hs : BandMoments r h d xs) (hcost : sum xs (cost r) ≤ gap r h d) :
    sum xs (cost r) = gap r h d ∧ ∀ z ∈ xs, z.t = 0 ∨ (z.t = h ∧
      (if d < 0 then z.region = .center else
        ((z.region = .left ∧ z.positive = false) ∨
         (z.region = .right ∧ z.positive = true)))) := by
  have hp := Int.mul_nonneg (Int.le_of_lt hh) (show 0 ≤ h-1 by omega)
  have hrh : h < r := by grind only
  have hlead := leading xs r h hh hr hs.distance hs.squares
  have bounds := size_bounds xs r
  have hfirst := (sums xs r).first
  have hbalance := hs.first
  rcases hd with hd | hd
  · subst d
    have hneg : -h < 0 := by omega
    simp only [gap, ite_eq_left hneg] at hcost ⊢
    have away : sum xs l + sum xs v = 0 := by
      by_cases haz : sum xs l + sum xs v = 0
      · exact haz
      · have protrude : 2*h ≤ sum xs p + sum xs n + 2*(sum xs l+sum xs v)-1 := by omega
        have hlower := Int.mul_le_mul_of_nonneg_left protrude (Int.sq_nonneg r)
        have hupper := central_budget r h hh
        omega
    have exactCost := exactCenter xs r h hh hrh away (by omega) hs.second
    have eq := Int.le_antisymm hcost exactCost.1
    exact ⟨eq,exactCost.2 eq⟩
  · subst d
    have hpos : ¬h < 0 := by omega
    simp only [gap, ite_eq_right hpos] at hcost ⊢
    have away : sum xs p + sum xs n = 0 := by
      by_cases haz : sum xs p + sum xs n = 0
      · exact haz
      · have protrude : 4*h ≤ sum xs p + sum xs n + 2*(sum xs l+sum xs v)-1 := by omega
        have hlower := Int.mul_le_mul_of_nonneg_left protrude (Int.sq_nonneg r)
        have hupper := outer_budget r h hh hrh
        omega
    have exactCost := exactOuter xs r h hh hrh away hbalance hs.mixed
    have eq := Int.le_antisymm hcost exactCost.1
    exact ⟨eq,exactCost.2 eq⟩

end PellCubic
