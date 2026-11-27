import LeanProofs.Research.ButterflyRewiring.Components
import LeanProofs.Research.ButterflyRewiring.Lifting

namespace ButterflyRewiring

theorem swapPath_iff_signature_path {d b q : Nat} {u v : List Kind} (interior : b+d < d*d)
    (hq : 2 ≤ q) (hu : Fiber d b u) (hv : Fiber d b v) :
    SwapPath d b q u v ↔ OrderPath d (b+d) q (signature u) (signature v) := by
  rw [swapPath_iff hu]
  constructor
  · exact fun p => (project_path hu p).2
  · intro p
    exact (lift_path (relabel_nonaxial hq interior) (spectral_of_fiber hu) p).2
      _ _ (realizes_regular hu.1) (realizes_regular hv.1)

/-- Two labeled graphs in an interior fiber communicate exactly when their sorted
    signatures lie in the same median block and their coordinate orders have the
    same component index there. -/
theorem graph_component_iff {d b q : Nat} {u v : List Kind} {s t : Triple}
    (interior : b+d < d*d) (hq : 2 ≤ q) (hu : Fiber d b u) (hv : Fiber d b v)
    (ss : Sorted s) (st : Sorted t) (p r : Order6)
    (us : p.act s = signature u) (vt : r.act t = signature v)
    (lo hi : Bool) (hlo : lo = true ↔ LowerOpen d (b+d) q s)
    (hhi : hi = true ↔ UpperOpen d (b+d) q s) :
    SwapPath d b q u v ↔ MedianBlock d (b+d) q s t ∧
      componentIndex lo hi p = componentIndex lo hi r := by
  have hs := (p.spectral_iff s).mp (us ▸ spectral_of_fiber hu)
  have ht := (r.spectral_iff t).mp (vt ▸ spectral_of_fiber hv)
  rw [swapPath_iff_signature_path interior hq hu hv, ← us, ← vt]
  exact block_component_iff ss st hs ht lo hi hlo hhi p r

/-- Each index names one labeled graph in the base block. Every graph in the block
    can reach exactly one of these representatives by positive bounded swaps. -/
theorem graph_block_component_representatives {d b q : Nat} {s : Triple}
    (interior : b+d < d*d) (hq : 2 ≤ q) (ss : Sorted s) (hs : Spectral d (b+d) s)
    (lo hi : Bool) (hlo : lo = true ↔ LowerOpen d (b+d) q s)
    (hhi : hi = true ↔ UpperOpen d (b+d) q s) :
    ∃ graphs : Fin (blockComponentCount lo hi) → List Kind,
      (∀ i, Fiber d b (graphs i) ∧ ∃ p : Order6, signature (graphs i) = p.act s) ∧
      (∀ i j, SwapPath d b q (graphs i) (graphs j) ↔ i = j) ∧
      (∀ w, Fiber d b w → (∃ t, MedianBlock d (b+d) q s t ∧
            ∃ r : Order6, r.act t = signature w) →
        ∃ i, SwapPath d b q (graphs i) w ∧ ∀ j, SwapPath d b q (graphs j) w → j = i) := by
  obtain ⟨rep, separate, cover⟩ := block_component_representatives ss hs lo hi hlo hhi
  let graphs (i : Fin (blockComponentCount lo hi)) := blocks ((rep i).act s)
  have hf (i) : Fiber d b (graphs i) :=
    fiber_of_realizes (realizes_blocks _) (((rep i).spectral_iff s).mpr hs)
  have sig (i) : signature (graphs i) = (rep i).act s := realizes_signature (realizes_blocks _)
  refine ⟨graphs,fun i => ⟨hf i, rep i, sig i⟩,?_,?_⟩
  · intro i j
    rw [swapPath_iff_signature_path interior hq (hf i) (hf j), sig i, sig j]
    exact separate i j
  · rintro w hw ⟨t,mem,r,eq⟩
    obtain ⟨i,path,unique⟩ := cover t mem r
    have iff (j) : SwapPath d b q (graphs j) w ↔
        OrderPath d (b+d) q ((rep j).act s) (r.act t) := by
      rw [swapPath_iff_signature_path interior hq (hf j) hw, sig j, eq]
    exact ⟨i,(iff i).mpr path,fun j p => unique j ((iff j).mp p)⟩

end ButterflyRewiring
