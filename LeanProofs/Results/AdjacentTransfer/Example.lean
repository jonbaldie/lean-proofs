import LeanProofs.Results.AdjacentTransfer.Lookahead

namespace LeanProofs.AdjacentTransfer

private def examplePrice : Nat → Nat
  | 0 => 2
  | 1 => 9
  | 2 => 4
  | _ => 12

private def exampleTrace (t : Nat) : Request := if t < 3 then ⟨0, 1⟩ else ⟨1, 0⟩

theorem worked_preview_costs :
    (List.range 4).map (fun h => cost examplePrice (lookahead examplePrice h 4 exampleTrace) 4) =
      [12, 4, 4, 2] := by decide

theorem worked_offline_minimum :
    (∃ x, Fits exampleTrace x 4 ∧ cost examplePrice x 4 = 2) ∧
      ∀ x, Fits exampleTrace x 4 → 2 ≤ cost examplePrice x 4 := by
  have he : cost examplePrice (lookahead examplePrice 3 4 exampleTrace) 4 = 2 := by decide
  have hf : (exampleTrace (4-1)).radius = 0 := rfl
  refine ⟨⟨_, lookahead_valid _ _ _ _ hf, he⟩, fun x hx => ?_⟩
  have hw : WindowBound examplePrice 3 1 1 4 := by
    intro j i hj hi
    exact ⟨j, by omega, hj, Nat.le_refl _⟩
  have h := lookahead_competitive examplePrice 3 1 1 4 hw exampleTrace hf x hx
  simpa [he] using h

end LeanProofs.AdjacentTransfer
