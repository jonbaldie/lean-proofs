import LeanProofs.Results.TripleMoveReachability.GraphTie

namespace LeanProofs.TripleMoves.GraphTie

/-- An integer-scaled nearest-integer prefix, exposing the tie information
needed for the two walls. The endpoint alternatives avoid division at time zero. -/
def RoundedPrefix (c : α → Int) (rank : α → Nat) (q : α → Int) : Prop :=
  q = (fun _ => 0) ∨ q = c ∨ ∃ (D T : Int) (done_ : α → Prop),
    0 < T ∧ T < D ∧ (∀ a b, Before c rank a b → done_ b → done_ a) ∧
    ∀ v, let e := 2 * (D * q v - T * c v)
         (c v = 0 → q v = 0) ∧ (-D ≤ e ∧ e ≤ D) ∧
         (e = -D → ¬ High c done_ v) ∧ (e = D → High c done_ v)

end LeanProofs.TripleMoves.GraphTie
