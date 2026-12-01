import LeanProofs.Research.ProtectedEraser.Extremes
import LeanProofs.Research.ProtectedEraser.Inflation

namespace LeanProofs.Research.ProtectedEraser

open LeanProofs.Results.EraserFork
open Letter

example : Fork [a,b,a,b,a,b,a,c,a,c] [a,a,b,a,c,a,c] := by
  constructor
  · simp [AdjFrom]
  · exact .tail (Step.sandwich [a] [a,b,a,c,a,c] b a (by decide)) (.refl _)
  · have er := alternate_erase a b (by decide) 7 (by decide) (by decide)
    exact (er.context [] [c,a,c]).trans (.tail (Step.sandwich [] [] c a (by decide)) (.refl []))

example : Optimal [a,a,b,a,c,a,c] 10 := by
  have h : RunInflation [a,b,a,c,a,c] [a,a,b,a,c,a,c] :=
    .dup (p := []) (q := [b,a,c,a,c]) (x := a) (.refl _)
  exact h.erasable_skeleton_optimal (by simp [AdjFrom])
    (.tail (Step.sandwich [] [c,a,c] a b (by decide))
      (.tail (Step.sandwich [] [] c a (by decide)) (.refl [])))

#print axioms run_lower_bound
#print axioms binary_optimal
#print axioms maximal_target_iff
#print axioms worst_budget_iff
#print axioms worst_nonconstant_budget_iff
#print axioms Fits.around_pairs
#print axioms Fits.duplicate
#print axioms RunInflation.erasable_skeleton_optimal

end LeanProofs.Research.ProtectedEraser
