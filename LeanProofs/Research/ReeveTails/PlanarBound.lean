import LeanProofs.Research.ReeveTails.Tropical
import LeanProofs.Research.ReeveTails.StrongRestriction
import LeanProofs.Research.GaussianMidpoint.Normalization

namespace ReeveTails.Planar
open GaussianMidpoint Lean.Grind Std

section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {ι : Rat → R}

/-- For each fixed order, the same positive midpoint-ratio floor works at *all* sites. -/
theorem planar_midpoint_bound (e : MassEmbedding ι) {E : Vec → Nat}
    (hc : Convex E) (hs : ParityStrongConvex E) {m : Nat} (hm : 0 < m)
    {x y h : Vec} (hx : x.1 + y.1 = 2*h.1) (hy : x.2 + y.2 = 2*h.2)
    {L U Q : R} (hL : IsMassSup ι (ParityFiniteMass m x E) L)
    (hU : IsMassSup ι (ParityFiniteMass m y E) U)
    (hQ : IsMassSup ι (ParityFiniteMass m h E) Q) :
    L*U ≤ ι (((8 : Rat)^(2*m))^2) * (Q*Q) := by
  obtain ⟨a, ha, haM, _⟩ := infimalConvolution_spec E hm h
  obtain ⟨_, _, _, lx⟩ := infimalConvolution_spec E hm x
  obtain ⟨_, _, _, ly⟩ := infimalConvolution_spec E hm y
  have b := parity_mass_midpoint_bound e hL hU hQ hs lx ly ha haM
    (K := 0) (by simpa only [Nat.add_zero] using tropical_midpoint hc hm x y h hx hy)
  simpa only [dyadic, Rat.pow_zero, e.one, Semiring.one_mul] using b

/-- The planar comparison under the same ambient curvature convention as the 3D law. -/
theorem planar_strong_midpoint_bound (e : MassEmbedding ι) {φ : Rat × Rat → Rat}
    {E : Vec → Nat} (hc : OneStrongConvex φ) (he : ∀ p, φ (ratPoint p) = (E p : Rat))
    {m : Nat} (hm : 0 < m) {x y h : Vec}
    (hx : x.1 + y.1 = 2*h.1) (hy : x.2 + y.2 = 2*h.2)
    {L U Q : R} (hL : IsMassSup ι (ParityFiniteMass m x E) L)
    (hU : IsMassSup ι (ParityFiniteMass m y E) U)
    (hQ : IsMassSup ι (ParityFiniteMass m h E) Q) :
    L*U ≤ ι (((8 : Rat)^(2*m))^2) * (Q*Q) :=
  planar_midpoint_bound e (convex_of_oneStrongConvex hc he)
    (parityStrongConvex_of_oneStrongConvex hc he) hm hx hy hL hU hQ

/-- No existence hypothesis on a particular fiber: completeness gives positive masses at all sites. -/
theorem planar_positive_mass_floor (e : MassEmbedding ι) (complete : HasBoundedSuprema ι)
    {φ : Rat × Rat → Rat} {E : Vec → Nat} (hc : OneStrongConvex φ)
    (he : ∀ p, φ (ratPoint p) = (E p : Rat)) {m : Nat} (hm : 0 < m) :
    ∃ F : Vec → R, (∀ z, 0 < F z ∧ IsMassSup ι (ParityFiniteMass m z E) (F z)) ∧
      ∀ x y h : Vec, x.1+y.1 = 2*h.1 → x.2+y.2 = 2*h.2 →
        F x * F y ≤ ι (((8 : Rat)^(2*m))^2) * (F h * F h) := by
  have hs := parityStrongConvex_of_oneStrongConvex hc he
  have existsMass (z : Vec) : ∃ f, IsMassSup ι (ParityFiniteMass m z E) f := by
    apply complete
    · exact ⟨0, [], by simp, by simp, rfl⟩
    · refine ⟨(8 : Rat)^(2*m) * dyadic 0, ?_⟩
      rintro _ ⟨rs, hd, hf, rfl⟩
      exact parity_finite_mass_bound hs (fun _ _ => Nat.zero_le _) hd hf
  let F (z : Vec) := Classical.choose (existsMass z)
  have sup (z : Vec) : IsMassSup ι (ParityFiniteMass m z E) (F z) := Classical.choose_spec (existsMass z)
  refine ⟨F, ?_, fun x y h hx hy => planar_strong_midpoint_bound e hc he hm hx hy (sup x) (sup y) (sup h)⟩
  intro z
  obtain ⟨r, hr, _⟩ := parity_minimum_exists hm z E
  exact ⟨lt_of_lt_of_le (e.zero ▸ e.lt (dyadic_pos _)) ((sup z).upper _ (parity_singleton_mass hr)), sup z⟩

open ParityEnvelope in
/-- The corresponding location-independent floor and positive masses on the integer line. -/
theorem line_positive_mass_floor (e : MassEmbedding ι) (complete : HasBoundedSuprema ι)
    {φ : Rat → Rat} {E : Int → Nat} (hc : OneStrongConvex1 φ)
    (he : ∀ z : Int, φ z = (E z : Rat)) {m : Nat} (hm : 0 < m) :
    ∃ F : Int → R, (∀ z, 0 < F z ∧ IsMassSup ι (OneDimensionalFiniteMass m z E) (F z)) ∧
      ∀ x y h : Int, x+y = 2*h → F x * F y ≤ ι (((8 : Rat)^m)^2) * (F h * F h) := by
  have ex (z : Int) : ∃ M, IsMassSup ι (OneDimensionalFiniteMass m z E) M := by
    apply complete
    · exact ⟨0, [], by simp, by simp, rfl⟩
    · refine ⟨(8 : Rat)^m * dyadic 0, ?_⟩
      rintro _ ⟨rs, hd, hf, rfl⟩
      simpa only [Nat.one_mul] using ParityEnvelope.finite_mass_bound
        (parityEnvelope_one_of_oneStrongConvex1 hc he) (M := 0) (fun _ _ => Nat.zero_le _) hd hf
  let F (z : Int) := Classical.choose (ex z)
  have sup (z : Int) : IsMassSup ι (OneDimensionalFiniteMass m z E) (F z) := Classical.choose_spec (ex z)
  refine ⟨F, ?_, fun x y h hz => oneDimensional_mass_midpoint_bound e hc he hm hz (sup x) (sup y) (sup h)⟩
  intro z
  let r := [z] :: List.replicate (m-1) [(0 : Int)]
  have witness : OneDimensionalFiniteMass m z E (dyadic (rowEnergy (fun p => E (coord p 0)) r)) :=
    ⟨[r], by simp, by simpa [r] using oneDimensional_fiber hm z,
      by simp [ParityEnvelope.partialMass, Rat.add_zero]⟩
  exact ⟨lt_of_lt_of_le (e.zero ▸ e.lt (dyadic_pos _)) ((sup z).upper _ witness), sup z⟩

/-- The bound still holds when the convolution atoms receive a common normalization. -/
theorem planar_scaled_midpoint_bound (e : MassEmbedding ι) {E : Vec → Nat}
    (hc : Convex E) (hs : ParityStrongConvex E) {m : Nat} (hm : 0 < m)
    {x y h : Vec} (hx : x.1 + y.1 = 2*h.1) (hy : x.2 + y.2 = 2*h.2)
    {L U Q : R} (hL : IsMassSup ι (ParityFiniteMass m x E) L)
    (hU : IsMassSup ι (ParityFiniteMass m y E) U)
    (hQ : IsMassSup ι (ParityFiniteMass m h E) Q) {s : R} (hs0 : 0 ≤ s) :
    (s*L)*(s*U) ≤ ι (((8 : Rat)^(2*m))^2) * ((s*Q)*(s*Q)) := by
  have hb := planar_midpoint_bound e hc hs hm hx hy hL hU hQ
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hb (OrderedRing.mul_nonneg hs0 hs0)
  grind only [CommRing.mul_comm, Semiring.mul_assoc]

end
end ReeveTails.Planar
