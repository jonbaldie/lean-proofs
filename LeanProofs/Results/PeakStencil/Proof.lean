import Lean

namespace LeanProofs.Results.PeakStencil

/-- A signed formulation of an absolute peak and bounded stencil outputs. -/
theorem peak_bound (a b c d e m D : Int)
    (ha : -m ≤ a ∧ a ≤ m) (_hb : -m ≤ b ∧ b ≤ m)
    (_hd : -m ≤ d ∧ d ≤ m) (he : -m ≤ e ∧ e ≤ m)
    (hc : c = m ∨ c = -m)
    (h₁ : -D ≤ 3*b+a-c ∧ 3*b+a-c ≤ D)
    (h₂ : -D ≤ 3*c+b-d ∧ 3*c+b-d ≤ D)
    (h₃ : -D ≤ 3*d+c-e ∧ 3*d+c-e ≤ D) :
    9*m ≤ 5*D := by
  rcases hc with hc | hc <;> omega

/-- The readings 5, -3, 5, 3, 5 attain the bound with D = 9. -/
theorem sharp_witness :
    let a : Int := 5
    let b : Int := -3
    let c : Int := 5
    let d : Int := 3
    let e : Int := 5
    let m : Int := 5
    let D : Int := 9
    (-m ≤ a ∧ a ≤ m) ∧ (-m ≤ b ∧ b ≤ m) ∧
    (-m ≤ d ∧ d ≤ m) ∧ (-m ≤ e ∧ e ≤ m) ∧
    (c = m ∨ c = -m) ∧
    (-D ≤ 3*b+a-c ∧ 3*b+a-c ≤ D) ∧
    (-D ≤ 3*c+b-d ∧ 3*c+b-d ≤ D) ∧
    (-D ≤ 3*d+c-e ∧ 3*d+c-e ≤ D) ∧ 9*m = 5*D := by
  dsimp
  omega

end LeanProofs.Results.PeakStencil
