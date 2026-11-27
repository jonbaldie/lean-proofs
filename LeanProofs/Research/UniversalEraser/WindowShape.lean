import LeanProofs.Results.EraserFork.Proof

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork

/-- A five-position advance from a retained letter to the third distinct letter. -/
def TightWindow (s : Word) (p : Nat) : Prop :=
  ∃ x y z t : Letter, s[p]? = some x ∧ s[p+1]? = some y ∧ s[p+2]? = some z ∧
    s[p+3]? = some y ∧ s[p+4]? = some x ∧ s[p+5]? = some t ∧
    x ≠ y ∧ x ≠ t ∧ y ≠ t ∧ (z = x ∨ z = t)

end LeanProofs.Research.UniversalEraser
