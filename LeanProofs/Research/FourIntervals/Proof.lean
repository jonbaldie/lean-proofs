import LeanProofs.Research.FourIntervals.GapWall
import LeanProofs.Research.FourIntervals.WidthWall
import LeanProofs.Research.FourIntervals.WallSound

namespace FourIntervals

open Std Lean.Grind
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

private def weights (x₀ x₁ x₂ x₃ x₄ x₅ : K) (k : Nat) :=
  [x₀,x₁,x₂,x₃,x₄,x₅].getD k 0

private theorem at_weights {m : Matrix} (hm : Checked m) (x₀ x₁ x₂ x₃ x₄ x₅ : K)
    (hn : ∀ t ∈ [x₀,x₁,x₂,x₃,x₄,x₅], 0 ≤ t) :
    let pt := value (matrixCone m) (weights x₀ x₁ x₂ x₃ x₄ x₅)
    excess (pt 0) (pt 1) (pt 2) (pt 3) (pt 4) (pt 5) (pt 6) ≤ 0 := by
  apply hm.nonpositive
  refine ⟨_, ?_, fun _ => rfl⟩
  intro k
  unfold weights
  rw [List.getD_eq_getElem?_getD]
  cases h : [x₀,x₁,x₂,x₃,x₄,x₅][k]? with
  | none => exact Std.le_refl _
  | some v => exact hn _ (List.mem_of_getElem? h)

theorem equal_outer_gaps_nonpositive (w a x b y z : K)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    excess w a x b y a z ≤ 0 := by
  have h := at_weights (m := gapsMatrix) gapsChecked w a x b y z (by simp [*])
  simp only [value, total, matrixCone,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl] at h
  simpa [gapsMatrix, weights, Ring.intCast_zero, Ring.intCast_one,
    Semiring.zero_mul, Semiring.one_mul, Semiring.add_zero, AddCommMonoid.zero_add] using h

theorem equal_inner_widths_nonpositive (w a x b c z : K)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    excess w a x b x c z ≤ 0 := by
  have h := at_weights (m := widthsMatrix) widthsChecked w a x b c z (by simp [*])
  simp only [value, total, matrixCone,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl] at h
  simpa [widthsMatrix, weights, Ring.intCast_zero, Ring.intCast_one,
    Semiring.zero_mul, Semiring.one_mul, Semiring.add_zero, AddCommMonoid.zero_add] using h

/-- Positive excess forces both strict sign choices, even on the boundary of the orthant. -/
theorem positive_off_walls (w a x b y c z : K)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 ≤ b) (hy : 0 ≤ y) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (h : 0 < excess w a x b y c z) : a ≠ c ∧ x ≠ y := by
  constructor
  · rintro rfl
    exact (Std.not_lt_of_ge (equal_outer_gaps_nonpositive w a x b y z hw ha hx hb hy hz)) h
  · rintro rfl
    exact (Std.not_lt_of_ge (equal_inner_widths_nonpositive w a x b c z hw ha hx hb hc hz)) h

end FourIntervals
