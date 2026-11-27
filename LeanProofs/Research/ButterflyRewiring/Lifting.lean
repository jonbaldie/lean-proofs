import LeanProofs.Research.ButterflyRewiring.Projection
import LeanProofs.Research.ButterflyRewiring.Relabel
import LeanProofs.Research.ButterflyRewiring.Incidence

namespace ButterflyRewiring

theorem lift_path {d b q s t}
    (relabel : ∀ {x w z}, Spectral d (b+d) x → Realizes w x → Realizes z x →
      Path (fun w z => Fiber d b z ∧ removed w z ≤ q) w z)
    (hs : Spectral d (b+d) s) (p : Path (fun x y => Spectral d (b+d) y ∧ x.dist y ≤ q) s t) :
    Spectral d (b+d) t ∧ ∀ u v, Realizes u s → Realizes v t →
      Path (fun w z => Fiber d b z ∧ removed w z ≤ q) u v := by
  induction p with
  | refl => exact ⟨hs, fun _ _ hu hv => relabel hs hu hv⟩
  | @tail a z _ h ih =>
    refine ⟨h.1, ?_⟩
    intro u v hu hv
    obtain ⟨w,z',hw,hz,he⟩ := exists_optimal a z (ih.1.1.trans h.1.1.symm)
    exact ((ih.2 _ _ hu hw).tail ⟨fiber_of_realizes hz h.1, he ▸ h.2⟩).trans
      (relabel h.1 hz hv)

theorem connected_of_quotient {d b q} (hq : 2 ≤ q) (hc : QuotConnected d (b+d) q) :
    Connected d b q := by
  intro u v hu hv
  have p := hc _ _ (spectral_of_fiber hu) (spectral_of_fiber hv)
  exact (lift_path (relabel_in_fiber hq hc) (spectral_of_fiber hu) p).2 _ _
    (realizes_regular hu.1) (realizes_regular hv.1)

/-- Every nontrivial step uses a positive number of distinct old edges and a derangement
    of their right endpoints, with each fresh edge absent before the move. -/
abbrev SwapPath (d b q : Nat) := Path (fun w z =>
  Fiber d b z ∧ ∃ n, 0 < n ∧ n ≤ q ∧ Nonempty (SwapWitness n w z))

def SwapConnected (d b q : Nat) := ∀ u v, Fiber d b u → Fiber d b v → SwapPath d b q u v

theorem swapPath_iff {d b q : Nat} {u v : List Kind} (hu : Fiber d b u) :
    SwapPath d b q u v ↔ Path (fun w z => Fiber d b z ∧ removed w z ≤ q) u v := by
  constructor
  · intro p
    suffices result : Fiber d b v ∧ Path (fun w z => Fiber d b z ∧ removed w z ≤ q) u v from result.2
    induction p with
    | refl => exact ⟨hu,.refl _⟩
    | tail _ h ih =>
      obtain ⟨hz,n,_,hn,sw⟩ := h
      have he := (swapWitness_iff ih.1.1 hz.1 ((fiber_length ih.1).trans (fiber_length hz).symm)).mp sw
      exact ⟨hz,.tail ih.2 ⟨hz, he ▸ hn⟩⟩
  · intro p
    suffices result : Fiber d b v ∧ SwapPath d b q u v from result.2
    induction p with
    | refl => exact ⟨hu,.refl _⟩
    | @tail a z _ h ih =>
      refine ⟨h.1, ?_⟩
      by_cases h0 : removed a z = 0
      · exact equal_of_unit_step ih.1 h.1 (by omega) ▸ ih.2
      · have len := (fiber_length ih.1).trans (fiber_length h.1).symm
        exact .tail ih.2 ⟨h.1, _, by omega, h.2, (swapWitness_iff ih.1.1 h.1.1 len).mpr rfl⟩

theorem swapConnected_iff (d b q : Nat) : SwapConnected d b q ↔ Connected d b q :=
  ⟨fun hc u v hu hv => (swapPath_iff hu).mp (hc u v hu hv),
   fun hc u v hu hv => (swapPath_iff hu).mpr (hc u v hu hv)⟩

end ButterflyRewiring
