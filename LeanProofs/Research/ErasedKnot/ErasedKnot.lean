import Asymptotic
import Barrier
import Circle
import Sharp
import MarkedSiblingCertificate
import Matching
import Recovery
import Sequence

namespace ErasedKnot

/-- The history-dependent insertion bound for the actual marked states, with no
    scalar estimate assumed: the finite certificate supplies that estimate. -/
theorem checked_marked_increment {s t : State} (step : MarkedStep s t)
    (hs : Valid s) (hn : 2 ≤ (gaps s).length) :
    potential (5411 / 20000) (1 / 2000) t - potential (5411 / 20000) (1 / 2000) s ≤
      largestPair (gaps s) * (34589 / 49878) := by
  apply step.increment_le_24939 hs hn
  intro a b ha hab hg
  have cert := MarkedSibling.objective_le_limit ha hab hg
  norm_num [MarkedSibling.objective, MarkedSibling.entropyWeight, MarkedSibling.massWeight,
    scalarObjective, entropyObjective, mul_ite] at cert ⊢
  exact cert

private theorem history_rate : Sequence.MarkedStepBound :=
  fun _ _ step hs hn => checked_marked_increment step hs (by omega)

/-- No marks or entropy hypotheses are imposed on the sequence of gaps. At stage
    `n` there are `n+1` sites, because stage zero already has one site. -/
theorem two_gap_lower_bound {xs : ℕ → List ℝ} (start : xs 0 = [1])
    (insertions : ∀ n, GapStep (xs n) (xs (n+1))) :
    ((24939 / 10000 : ℝ) : EReal) ≤ Filter.limsup
      (fun n : ℕ => (((↑(n+1) : ℝ) * largestPair (xs n) : ℝ) : EReal)) Filter.atTop :=
  Sequence.le_limsup_largestPair_zero_based history_rate start insertions

/-- Even the optimal fixed linear combination of the two entropies cannot
    certify the result obtained with live sibling tags. -/
theorem strict_method_separation : (2-sharpLambda)/Real.log 2 < (24939/10000 : ℝ) := by
  obtain ⟨A,B,K,hK,hlocal,heq⟩ := sharp_affine_ceiling_attained.1
  rw [heq]
  have h := local_entropy_ceiling hK hlocal
  exact ((div_lt_iff₀ hK).2 h).trans (by norm_num)

open scoped Classical
open Filter Set

noncomputable def erasureError (S : Finset UnitAddCircle) : ℝ :=
  sInf {r | ∃ A : PeriodicErasureRecovery S, PeriodicErasureBoundOn S A univ r}

private theorem twoGap_translate {S S' : Finset UnitAddCircle} {u : ℝ}
    (shift : ∀ z : ℝ, z ∈ lifts S ↔ z+u ∈ lifts S') : TwoGapLengths S ⊆ TwoGapLengths S' := by
  have go {a b : ℝ} (h : CyclicGap S a b) : CyclicGap S' (a+u) (b+u) := by
    obtain ⟨hab, ha, hb, hempty⟩ := h
    refine ⟨by linarith, (shift a).mp ha, (shift b).mp hb, ?_⟩
    intro z hz hz'
    apply hempty (z-u) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    apply (shift (z-u)).mpr
    simpa using hz'
  rintro d ⟨a,c,b,h₁,h₂,hd⟩
  exact ⟨a+u,c+u,b+u,go h₁,go h₂,by linarith⟩

/-- The one-erasure lower bound for the minimax uniform error of real periodic
    Lipschitz functions, for any injective sequence of sites without fixing its origin. -/
theorem nested_erasure_lower_bound (f : ℕ → UnitAddCircle) (hf : Function.Injective f) :
    ((24939 / 10000 : ℝ) : EReal) ≤ limsup (fun n : ℕ =>
      ((2 * (↑(n+1) : ℝ) * erasureError (Circle.prefixSites f n) : ℝ) : EReal)) atTop := by
  let g := fun n => f n - f 0
  have hg : Function.Injective g := fun i j h => hf (sub_left_inj.mp h)
  obtain ⟨s, hs₀, hs, hstep⟩ := Circle.lift_injective_sites hg (by simp [g])
  have hgap := two_gap_lower_bound (xs := fun n => gaps (s n)) (by simp [hs₀])
    (fun n => (hstep n).projects)
  apply hgap.trans
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let u : ℝ := AddCircle.equivIco (1 : ℝ) 0 (f 0)
  have hu : (u : UnitAddCircle) = f 0 := AddCircle.coe_equivIco
  have shift (z : ℝ) : z ∈ lifts (Circle.prefixSites g n) ↔ z+u ∈ lifts (Circle.prefixSites f n) := by
    simp only [lifts, mem_ofPred_eq, Circle.prefixSites, Finset.mem_image, AddCircle.coe_add, hu]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,sub_eq_iff_eq_add.mp he⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,sub_eq_iff_eq_add.mpr he⟩
  have cf : (Circle.prefixSites f n).card = n+1 := by simp [Circle.prefixSites, Finset.card_image_of_injective _ hf]
  have cg : (gaps (s n)).length = n+1 := by
    rw [← Circle.circleSites_card (hs n).1, (hs n).2]
    simp [Circle.prefixSites, Finset.card_image_of_injective _ hg]
  have hm := largestPair_is_span (xs := gaps (s n)) (by intro h; simp [h] at cg)
  have ht := Circle.pairSpan_mem_twoGapLengths (hs n).1 (by omega) hm
  rw [(hs n).2] at ht
  obtain ⟨D,hD,-⟩ := exists_largest_two_gap (Circle.prefixSites f n) (by omega)
  have he : erasureError (Circle.prefixSites f n) = D/2 :=
    (periodic_adversarial_uniform_minimax _ (by omega) hD).csInf_eq
  have hh := hD.2 (twoGap_translate shift ht)
  rw [EReal.coe_le_coe_iff, he]
  calc
    _ ≤ (↑(n+1) : ℝ) * D := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end ErasedKnot
