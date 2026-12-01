import LeanProofs.Research.NetworkLeastAction.Proof

namespace LeanProofs.Research.NetworkLeastAction

variable {V : Type}

def StockLegal (e : V → V → Int) (active : V → Stock V → Prop) :
    Stock V → List V → Prop
  | _, [] => True
  | s, v :: w => active v s ∧ StockLegal e active (fire e s v) w

def StockStable (active : V → Stock V → Prop) (s : Stock V) : Prop :=
  ∀ v, ¬ active v s

def CountsLE [DecidableEq V] (a b : List V) : Prop :=
  ∀ v, a.count v ≤ b.count v

def Bounds [DecidableEq V] (e : V → V → Int) (active : V → Stock V → Prop)
    (s : Stock V) (budget : List V) : Prop :=
  ∀ w, StockLegal e active s w → CountsLE w budget

theorem run_append (e : V → V → Int) (s : Stock V) (a b : List V) :
    run e s (a ++ b) = run e (run e s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons v w ih => exact ih (fire e s v)

theorem stockLegal_append (e : V → V → Int) (active : V → Stock V → Prop)
    (s : Stock V) (a b : List V) :
    StockLegal e active s (a ++ b) ↔ StockLegal e active s a ∧
      StockLegal e active (run e s a) b := by
  induction a generalizing s with
  | nil => simp [StockLegal, run]
  | cons v w ih => simp [StockLegal, run, ih, and_assoc]

end LeanProofs.Research.NetworkLeastAction
