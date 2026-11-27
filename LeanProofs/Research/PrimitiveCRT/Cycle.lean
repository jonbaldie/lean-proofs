import LeanProofs.Research.PrimitiveCRT.Lift
import LeanProofs.Research.PrimitiveCRT.Necessity

namespace PrimitiveCRT.Chord

open LeanProofs.Research.PrimitiveCRT (run_edge_cycle separated_forward_cycle)

/-- The length spectrum of a cycle with any subset of its step-two chords. -/
theorem cycle_iff {p k : Nat} (hk : 3 ≤ k) (hkp : k ≤ p) (marked : Fin p → Prop) :
    (∃ row : Fin k → Fin p, (∀ i j, row i = row j → i = j) ∧
      ∀ i, Edge marked (row i) (row (advance i 1))) ↔
    Run marked (k - 2) ∨ Separated marked (p - k) := by
  constructor
  · rintro ⟨row, inj, edges⟩
    exact cycle_necessary (by omega) hk marked row (fun {i j} => inj i j) edges
  · rintro (run | separated)
    · exact run_edge_cycle hk hkp run
    · obtain ⟨row, inj, steps⟩ := separated_forward_cycle hk hkp separated
      exact ⟨row, inj, fun i => Or.inl (steps i)⟩

end PrimitiveCRT.Chord
