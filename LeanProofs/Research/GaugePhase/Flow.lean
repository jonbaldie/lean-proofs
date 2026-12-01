import LeanProofs.Research.GaugePhase.Balance
import LeanProofs.Research.GaugePhase.Transport

namespace LeanProofs.GaugePhase

/-- A nonnegative weight for each undirected contact, stored symmetrically. -/
structure EdgeFlow (G : Graph n) (w : Cells n → Rat) where
  flow : Cells n → Cells n → Rat
  nonneg : ∀ i j, 0 ≤ flow i j
  symmetric : ∀ i j, flow i j = flow j i
  support : ∀ i j, G.adj i j = false → flow i j = 0
  degree : ∀ i, total (flow i) = w i

theorem EdgeFlow.diagonal {G : Graph n} {w : Cells n → Rat} (T : EdgeFlow G w) (i : Cells n) :
    T.flow i i = 0 := T.support i i (G.loopless i)

theorem balanced_flow {G : Graph n} {p : Rat} (C : ColoringWitness G p) (W : WeightWitness G p)
    (he : ∃ i j, G.adj i j = true) : Nonempty (EdgeFlow G W.weights) := by
  obtain ⟨f,hf,hs,hr,hc⟩ := transport_of_hall G.adj W.weights W.nonnegative
    (optimal_weight_hall C W he)
  let t (i j : Cells n) := (1/2 : Rat) * (f i j + f j i)
  refine ⟨⟨t,?_,?_,?_,?_⟩⟩
  · intro i j
    exact Rat.mul_nonneg (by decide +kernel) (by have := hf i j; have := hf j i; grind)
  · intro i j
    unfold t
    rw [Rat.add_comm (f i j)]
  · intro i j h
    have hh : G.adj j i = false := (G.symm j i).trans h
    simp [t, hs i j h, hs j i hh, Rat.add_zero, Rat.mul_zero]
  · intro i
    unfold t
    rw [total_scale, total_add, hr, hc]
    grind

end LeanProofs.GaugePhase
