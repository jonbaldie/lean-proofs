import Lean

namespace LeanProofs.Results.SparseEdits

def Allowed (x : Int) : Prop := x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2

/-- Three allowed corrections hide from both totals exactly in the two stated cases. -/
theorem invisible_iff (i j k x y z : Int)
    (hij : i < j) (hjk : j < k)
    (hx : Allowed x) (hy : Allowed y) (hz : Allowed z) :
    (x + y + z = 0 ∧ i*x + j*y + k*z = 0) ↔
      (i + k = 2*j ∧ ((x = 1 ∧ y = -2 ∧ z = 1) ∨
                        (x = -1 ∧ y = 2 ∧ z = -1))) := by
  unfold Allowed at hx hy hz
  rcases hx with hx | hx | hx | hx <;>
  rcases hy with hy | hy | hy | hy <;>
  rcases hz with hz | hz | hz | hz <;>
  subst x <;> subst y <;> subst z <;> omega

/-- Corrections at positions 0, 1, and 2 can cancel both totals. -/
theorem example_invisible :
    (1 : Int) + (-2) + 1 = 0 ∧
    (0 : Int)*1 + 1*(-2) + 2*1 = 0 := by
  omega

end LeanProofs.Results.SparseEdits
