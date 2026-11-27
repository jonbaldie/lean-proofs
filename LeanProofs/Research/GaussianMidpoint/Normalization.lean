import LeanProofs.Research.GaussianMidpoint.Proof

namespace GaussianMidpoint

def PartitionPartial (k t : Nat) (q : Rat) : Prop :=
  ∃ ps : List Point, ps.Nodup ∧ (∀ p ∈ ps, Valid k p) ∧ (ps.map (gaussian t)).sum = q

private theorem partition_bounded {k t : Nat} (ht : 1 ≤ t) {q : Rat}
    (h : PartitionPartial k t q) : q ≤ (4 : Rat)^(5+k) := by
  obtain ⟨ps, hd, hv, rfl⟩ := h
  let rows := ps.map (fun p => [p])
  have distinct : rows.Nodup := List.pairwise_map.mpr (hd.imp (by simp))
  have singleton {r : Row} (hr : r ∈ rows) : ∃ p ∈ ps, r = [p] := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨p, hp, rfl⟩
  have bound := uniform_mass_bound ht distinct (m := 1) (k := k)
    (by intro r hr; obtain ⟨_, _, rfl⟩ := singleton hr; rfl)
    (by intro r hr p hp; obtain ⟨x, hx, rfl⟩ := singleton hr
        obtain rfl := List.mem_singleton.mp hp
        exact (hv _ hx).length_eq)
  change (ps.map (fun p => dyadic (t * energy p))).sum ≤ _
  simpa [partialMass, rows, center, List.map_map, Function.comp_def] using bound

open Lean.Grind Std

section
variable {R : Type} [Field R] [LE R] [LT R]

/-- Only inhabited, rationally bounded families of rationals need have suprema in R. -/
def HasBoundedSuprema (ι : Rat → R) : Prop :=
  ∀ S : Rat → Prop, (∃ q, S q) → (∃ b, ∀ q, S q → q ≤ b) → ∃ s, IsMassSup ι S s

/-- Multiplying all atoms by s multiplies the product of a row of m atoms by s^m. -/
theorem normalized_tuple {ι : Rat → R} (e : MassEmbedding ι) (s : R) (t : Nat) (r : Row) :
    (r.map (fun p => s * ι (gaussian t p))).prod =
      s^r.length * ι (dyadic (t * center r)) := by
  induction r with
  | nil => simp [center, dyadic, e.one, Semiring.pow_zero, Semiring.one_mul]
  | cons p r ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Semiring.pow_succ]
    change _ = _ * ι (dyadic (t * (energy p + center r)))
    rw [Nat.mul_add, dyadic_add, e.mul]
    unfold gaussian
    grind

/-- For finite subsums of the normalized convolution the same factor pulls outside the sum. -/
theorem normalized_partial {ι : Rat → R} (e : MassEmbedding ι) (s : R) (t m : Nat)
    (rows : List Row) (hm : ∀ r ∈ rows, r.length = m) :
    (rows.map (fun r => (r.map (fun p => s * ι (gaussian t p))).prod)).sum =
      s^m * ι (partialMass t rows) := by
  induction rows with
  | nil => simp [partialMass, e.zero, Semiring.mul_zero]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [normalized_tuple e, hm r (by simp), ih (fun x hx => hm x (by simp [hx]))]
    change _ = s^m * ι (dyadic (t * center r) + partialMass t rs)
    rw [e.add, Semiring.left_distrib]

variable [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Multiplication by a positive field element transports a least upper bound. -/
theorem scale_sup {ι : Rat → R} {S : Rat → Prop} {u : R} (hu : IsMassSup ι S u)
    {a : R} (ha : 0 < a) : IsMassSup (fun q => a * ι q) S (a * u) := by
  refine ⟨fun q hq => OrderedRing.mul_le_mul_of_nonneg_left (hu.upper q hq) (le_of_lt ha), ?_⟩
  intro b hb
  have hinv := Field.inv_mul_cancel (Preorder.ne_of_gt ha)
  have cancel := Field.mul_inv_cancel (Preorder.ne_of_gt ha)
  have upper := hu.least (a⁻¹ * b) (by
    intro q hq
    have step := OrderedRing.mul_le_mul_of_nonneg_left (hb q hq)
      (le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ha))
    simpa only [← Semiring.mul_assoc, hinv, Semiring.one_mul] using step)
  simpa only [← Semiring.mul_assoc, cancel, Semiring.one_mul] using
    OrderedRing.mul_le_mul_of_nonneg_left upper (le_of_lt ha)

omit [LawfulOrderLT R] in
private theorem power_positive {s : R} (h : 0 < s) (n : Nat) : 0 < s^n := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using (OrderedRing.zero_lt_one (R := R))
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_pos ih h

/-- A positive partition function and normalized convolution masses exist in every such
ordered field. Both the atom weights and every convolution fiber use all finite subsums. -/
theorem normalized_counterexample {ι : Rat → R} (e : MassEmbedding ι)
    (complete : HasBoundedSuprema ι) (k m : Nat) (hm : 3 ≤ m) :
    let t := precision k m
    ∃ (Z : R) (P : Point → R),
      IsMassSup ι (PartitionPartial k t) Z ∧ 0 < Z ∧
      IsMassSup (fun q => Z⁻¹ * ι q) (PartitionPartial k t) 1 ∧
      (∀ p, Valid k p → 0 < Z⁻¹ * ι (gaussian t p)) ∧
      (∀ z, Valid k z →
        IsMassSup (fun q => (Z⁻¹)^m * ι q) (FiniteMass k m t z) (P z)) ∧
      P (mid k) * P (mid k) < P (left k) * P (right k) := by
  let t := precision k m
  have ht : 1 ≤ t := by simp [t, precision]
  have witness : PartitionPartial k t (gaussian t (mid k)) :=
    ⟨[mid k], by simp, by simpa using mid_valid k, by simp [Rat.add_zero]⟩
  obtain ⟨Z, hZ⟩ := complete (PartitionPartial k t) ⟨_, witness⟩
    ⟨_, fun _ => partition_bounded ht⟩
  have pos (p : Point) : 0 < ι (gaussian t p) := e.zero ▸ e.lt (full_support t p)
  have hZpos := lt_of_lt_of_le (pos _) (hZ.upper _ witness)
  have hinv := Field.IsOrdered.inv_pos_iff.mpr hZpos
  have hex (z : Point) : ∃ f, IsMassSup ι (FiniteMass k m t z) f := by
    apply complete
    · exact ⟨0, [], by simp, by simp, rfl⟩
    · refine ⟨(4 : Rat)^((5+k)*m), ?_⟩
      rintro _ ⟨rows, hd, hf, rfl⟩
      exact uniform_mass_bound ht hd (fun r hr => (hf r hr).length_eq)
        (fun r hr p hp => ((hf r hr).valid p hp).length_eq)
  let F := fun z => Classical.choose (hex z)
  have lub (z : Point) : IsMassSup ι (FiniteMass k m t z) (F z) := Classical.choose_spec (hex z)
  have gap := midpoint_failure e k m hm F (fun z _ => lub z)
  have unitMass := scale_sup hZ hinv
  rw [Field.inv_mul_cancel (Preorder.ne_of_gt hZpos)] at unitMass
  exact ⟨Z, fun z => (Z⁻¹)^m * F z, hZ, hZpos, unitMass, fun p _ => OrderedRing.mul_pos hinv (pos p),
    fun z _ => scale_sup (lub z) (power_positive hinv m),
    scale_midpoint_failure (power_positive hinv m) gap⟩

end
end GaussianMidpoint
