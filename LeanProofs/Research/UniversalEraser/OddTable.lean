import LeanProofs.Research.UniversalEraser.OddRows

namespace LeanProofs.Research.UniversalEraser.Odd
open LeanProofs.Results.EraserFork

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem initial_checked (alt : Bool) : initialOK (readLetters (normalLetter alt) 0 25) := by
  cases alt <;> decide +kernel

theorem transfer_checked (alt : Bool) (r : Fin 3) (par : Fin 2) :
    transferOK (readLetters (normalLetter alt) (5*(3+(r.val : Int))-5) 15) par.val := by
  have h : ∀ (a : Bool) (p : Fin 3) (b : Fin 2),
      transferOK (readLetters (normalLetter a) (5*(3+(p.val : Int))-5) 15) b.val = true := by
    decide +kernel
  exact h alt r par

theorem finish_checked (alt variant : Bool) (r : Fin 3) :
    finishOK (readLetters (templateLetter alt variant (6+r.val)) (5*(6+(r.val:Int))-20) 24) := by
  have h : ∀ (a v : Bool) (p : Fin 3),
      finishOK (readLetters (templateLetter a v (6+p.val)) (5*(6+(p.val:Int))-20) 24) = true := by
    decide +kernel
  exact h alt variant r

theorem five_checked (alt variant : Bool) : fiveOK (template alt variant 5) := by
  cases alt <;> cases variant <;> decide +kernel

end LeanProofs.Research.UniversalEraser.Odd
