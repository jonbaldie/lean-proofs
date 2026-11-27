import LeanProofs.Research.ReeveTails.Convexity
import LeanProofs.Research.ReeveTails.Mass

namespace ReeveTails

open GaussianMidpoint (dyadic dyadic_pos MassEmbedding IsMassSup HasBoundedSuprema scale_sup)
open Lean.Grind Std

private def encode (p : P) : List Int := [p.x, p.y, p.z]

private theorem encode_injective (p q : P) (h : encode p = encode q) : p = q := by
  simp only [encode, List.cons.injEq] at h
  exact P.ext h.1 h.2.1 h.2.2.1

private theorem encode_length (p : P) : (encode p).length = 3 := rfl

private theorem encode_size (p : P) : coordinateSize encode p = size p := by
  simp only [coordinateSize, encode, size, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc]

def atom (p : P) : Rat := signedDyadic (E p)

theorem atom_pos (p : P) : 0 < atom p := signedDyadic_pos _

theorem atom_symmetric (p : P) : atom p.neg = atom p := by
  rw [atom, atom, E_neg]

/-- The strong integer midpoint inequality expressed directly in dyadic weights. -/
theorem atom_strong_midpoint {p q r : P} (h : p.add q = r.add r) :
    (atom p * atom q) * (atom p * atom q) ≤
      signedDyadic (sqNorm (p.sub q)) * ((atom r * atom r) * (atom r * atom r)) := by
  simp only [atom, ← signedDyadic_add]
  have he := E_strong_midpoint h
  apply signedDyadic_antitone
  omega

/-- Every finite subsum of the unnormalized atom masses, expressed as one-letter rows. -/
def PartitionPartial (q : Rat) : Prop := FiniteMass E (fun r : List P => r.length = 1) q

def ConvolutionPartial (m : Nat) (z : P) (q : Rat) : Prop :=
  FiniteMass E (fun r : List P => r.length = m ∧ P.sum r = z) q

private theorem partition_bound {q : Rat} (h : PartitionPartial q) :
    q ≤ (4 : Rat)^3 := by
  exact bounded_mass_of_majorant encode encode_injective encode_length
    (fun _ hr => hr) (fun p => by rw [encode_size]; exact size_le_E p) h

private theorem convolution_bound {m : Nat} {z : P} {q : Rat} (h : ConvolutionPartial m z q) :
    q ≤ (4 : Rat)^(3*m) := by
  exact bounded_mass_of_majorant encode encode_injective encode_length
    (fun _ hr => hr.1) (fun p => by rw [encode_size]; exact size_le_E p) h

def tailThreshold (m b : Nat) : Nat := b + 5 + 2*(3*m)

private theorem mid_mass_bound {N m b : Nat} (hN : tailThreshold m b ≤ N) {q : Rat}
    (hq : ConvolutionPartial m (target N m mid) q) :
    q ≤ signedDyadic (baseline N m mid + (b+5 : Nat)) := by
  let enc (p : P) := encode (p.sub (a N))
  have hinj (p q : P) (h : enc p = enc q) : p = q := by
    have hsub := encode_injective _ _ h
    simpa using congrArg (a N).add hsub
  have hsize (r : List P) : rowCost (coordinateSize enc) r = rowSize (relative N r) := by
    simp only [rowCost, rowSize, relative, List.map_map, Function.comp_def]
    congr 1
    exact List.map_inj_left.mpr (fun p _ => encode_size (p.sub (a N)))
  apply affine_mass_bound enc hinj (fun _ => encode_length _) (fun _ hr => hr.1) _ hq
  intro r hr
  rw [hsize]
  have hf : Fiber N m mid r := ⟨hr.1, hr.2⟩
  obtain ⟨p, hp, ho⟩ := exists_odd_of_sum_odd (relative N r) (by
    rw [fiber_relative hf]
    decide)
  have hpenalty := rowCost_penalty
    (r := relative N r) (fun p _ => residualNat_lower N p)
    ⟨p, hp, residualNat_odd_lower N p ho⟩
  have hsq : tailThreshold m b ≤ N ^ 2 := Nat.le_trans hN (by
    simpa [Nat.pow_succ] using Nat.le_mul_self N)
  have hsum := int_rowCost (residualNat N) (relative N r)
  simp only [residualNat_cast] at hsum
  change _ ≤ cost r
  rw [fiber_cost hf, hsum]
  exact Int.add_le_add_left (Int.ofNat_le.mpr (Nat.le_trans
    (Nat.add_le_add_right hsq (rowSize (relative N r))) hpenalty)) _

private theorem endpoint_masses (N m : Nat) (hm : 2 ≤ m) :
    ConvolutionPartial m (target N m left) (signedDyadic (baseline N m left + 2)) ∧
    ConvolutionPartial m (target N m right) (signedDyadic (baseline N m right + 6)) := by
  obtain ⟨l, hl, hc⟩ := left_witness N m hm
  obtain ⟨r, hr, hd⟩ := right_witness N m hm
  constructor
  · rw [← hc]
    exact finite_single (energy := E)
      (fiber := fun xs => xs.length = m ∧ P.sum xs = target N m left)
      ⟨hl.length_eq, hl.sum_eq⟩
  · rw [← hd]
    exact finite_single (energy := E)
      (fiber := fun xs => xs.length = m ∧ P.sum xs = target N m right)
      ⟨hr.length_eq, hr.sum_eq⟩

theorem finite_tail_defect {N m b : Nat} (hm : 2 ≤ m) (hN : tailThreshold m b ≤ N) :
    ∃ l r, ConvolutionPartial m (target N m left) l ∧
      ConvolutionPartial m (target N m right) r ∧
      ∀ x y, ConvolutionPartial m (target N m mid) x →
        ConvolutionPartial m (target N m mid) y →
        x*y < dyadic b * (l*r) := by
  obtain ⟨hl, hr⟩ := endpoint_masses N m hm
  refine ⟨_, _, hl, hr, ?_⟩
  intro x y hx hy
  have hpos (v : Rat) (hv : ConvolutionPartial m (target N m mid) v) : 0 ≤ v := by
    obtain ⟨rows, _, _, rfl⟩ := hv
    exact partialMass_nonneg E rows
  have bx := mid_mass_bound hN hx
  have by' := mid_mass_bound hN hy
  exact lt_of_le_of_lt
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right bx (hpos _ hy))
      (Rat.mul_le_mul_of_nonneg_left by' (Rat.le_of_lt (signedDyadic_pos _)))) <|
    affine_gap b (baseline_midpoint N m)

theorem targets_distant {N m : Nat} (hm : 2 ≤ m) :
    (N : Int) ≤ (target N m left).x ∧ (N : Int) ≤ (target N m mid).x ∧
      (N : Int) ≤ (target N m right).x := by
  have h := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (m : Int) by omega)
    (show 0 ≤ 2*(N : Int) by omega)
  simp only [Int.one_mul] at h
  simp only [target, P.add, P.smulNat, a, left, mid, right]
  omega

section OrderedMass

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem scaled_tail_defect {ι : Rat → R} (e : MassEmbedding ι)
    {N m b : Nat} (hm : 2 ≤ m) (hN : tailThreshold m b ≤ N)
    {s : R} (hs : 0 < s) (F : P → R)
    (mass : ∀ z, IsMassSup (fun q => s * ι q) (ConvolutionPartial m z) (F z)) :
    F (target N m mid) * F (target N m mid) <
      ι (dyadic b) * (F (target N m left) * F (target N m right)) := by
  obtain ⟨hl, hr⟩ := endpoint_masses N m hm
  exact sup_defect e (mass _) (mass _) (mass _) hs (dyadic_pos b)
    (finite_zero ..) (fun _ => mid_mass_bound hN) hl hr
    (Rat.le_of_lt (signedDyadic_pos _)) (Rat.le_of_lt (signedDyadic_pos _))
    (affine_gap b (baseline_midpoint N m))

theorem unnormalized_tail_defect {ι : Rat → R} (e : MassEmbedding ι)
    {N m b : Nat} (hm : 2 ≤ m) (hN : tailThreshold m b ≤ N) (F : P → R)
    (mass : ∀ z, IsMassSup ι (ConvolutionPartial m z) (F z)) :
    F (target N m mid) * F (target N m mid) <
      ι (dyadic b) * (F (target N m left) * F (target N m right)) :=
  scaled_tail_defect e hm hN (OrderedRing.zero_lt_one (R := R)) F
    (fun z => by simpa only [Semiring.one_mul] using mass z)

theorem arbitrarily_distant_scaled_defect {ι : Rat → R} (e : MassEmbedding ι)
    {m : Nat} (hm : 2 ≤ m) (b distance : Nat) {s : R} (hs : 0 < s) (F : P → R)
    (mass : ∀ z, IsMassSup (fun q => s * ι q) (ConvolutionPartial m z) (F z)) :
    ∃ l h r : P, l.add r = h.add h ∧
      (distance : Int) ≤ l.x ∧ (distance : Int) ≤ h.x ∧ (distance : Int) ≤ r.x ∧
      F h * F h < ι (dyadic b) * (F l * F r) := by
  let N := max distance (tailThreshold m b)
  have hd : (distance : Int) ≤ (N : Int) := Int.ofNat_le.mpr (Nat.le_max_left ..)
  obtain ⟨hl, hh, hr⟩ := targets_distant (N := N) hm
  exact ⟨_, _, _, target_midpoint N m, Int.le_trans hd hl, Int.le_trans hd hh,
    Int.le_trans hd hr, scaled_tail_defect e hm (Nat.le_max_right ..) hs F mass⟩

omit [LawfulOrderLT R] in
private theorem power_positive {s : R} (h : 0 < s) (n : Nat) : 0 < s^n := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using (OrderedRing.zero_lt_one (R := R))
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

end OrderedMass

section Normalization

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A single partition function normalizes the fixed symmetric full-support law.
Its convolution masses at every order m ≥ 2 have arbitrarily small midpoint ratios,
with the inequality holding on the whole indicated tail. -/
theorem fixed_normalized_tail_counterexample {ι : Rat → R} (e : MassEmbedding ι)
    (complete : HasBoundedSuprema ι) :
    ∃ (Z : R) (F : Nat → P → R),
      0 < Z ∧ IsMassSup ι PartitionPartial Z ∧
      IsMassSup (fun q => Z⁻¹ * ι q) PartitionPartial 1 ∧
      (∀ p, 0 < Z⁻¹ * ι (atom p)) ∧
      (∀ p, Z⁻¹ * ι (atom p.neg) = Z⁻¹ * ι (atom p)) ∧
      (∀ m z, IsMassSup (fun q => (Z⁻¹)^m * ι q) (ConvolutionPartial m z) (F m z)) ∧
      (∀ m b N, 2 ≤ m → tailThreshold m b ≤ N →
        F m (target N m mid) * F m (target N m mid) <
          ι (dyadic b) * (F m (target N m left) * F m (target N m right))) := by
  have hsingle : PartitionPartial (atom P.zero) := by
    have h := finite_single (energy := E) (fiber := fun r => r.length = 1)
      (r := [P.zero]) rfl
    simpa [PartitionPartial, rowWeight, atom] using h
  obtain ⟨Z, hZ⟩ := complete PartitionPartial ⟨0, finite_zero ..⟩
    ⟨_, fun _ => partition_bound⟩
  have hpos (p : P) : 0 < ι (atom p) := e.zero ▸ e.lt (atom_pos p)
  have hZpos := lt_of_lt_of_le (hpos _) (hZ.upper _ hsingle)
  have hs := Field.IsOrdered.inv_pos_iff.mpr hZpos
  have unitMass := scale_sup hZ hs
  rw [Field.inv_mul_cancel (Preorder.ne_of_gt hZpos)] at unitMass
  have exists_mass (m : Nat) (z : P) : ∃ u, IsMassSup ι (ConvolutionPartial m z) u :=
    complete _ ⟨0, finite_zero ..⟩ ⟨_, fun _ => convolution_bound⟩
  let F (m : Nat) (z : P) := (Z⁻¹)^m * Classical.choose (exists_mass m z)
  have mass (m : Nat) (z : P) :
      IsMassSup (fun q => (Z⁻¹)^m * ι q) (ConvolutionPartial m z) (F m z) :=
    scale_sup (Classical.choose_spec (exists_mass m z)) (power_positive hs m)
  exact ⟨Z, F, hZpos, hZ, unitMass, fun p => OrderedRing.mul_pos hs (hpos p),
    fun p => by rw [atom_symmetric], mass,
    fun m b N hm hN => scaled_tail_defect e hm hN (power_positive hs m) (F m) (mass m)⟩

end Normalization

end ReeveTails
