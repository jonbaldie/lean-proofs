import Std

namespace GaussianMidpoint

/-- All rational numbers strictly below some finite product of partial masses. -/
def ProductBelow (S T : Rat → Prop) (q : Rat) : Prop :=
  ∃ a b, S a ∧ T b ∧ q < a * b

/-- A rational upper bound on every midpoint product and an attained, larger endpoint product
give a proper inclusion between the two lower cuts. -/
theorem product_cuts_separated {M L U : Rat → Prop} {c a b : Rat}
    (hM : ∀ x, M x → 0 ≤ x ∧ x ≤ c) (hc : 0 ≤ c)
    (ha : L a) (hb : U b) (gap : c * c < a * b) :
    (∀ q, ProductBelow M M q → ProductBelow L U q) ∧
      (∃ q, ProductBelow L U q ∧ ¬ ProductBelow M M q) := by
  have bound {q} (hq : ProductBelow M M q) : q < c * c := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hq
    exact Std.lt_of_lt_of_le hxy (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (hM x hx).2 (hM y hy).1)
      (Rat.mul_le_mul_of_nonneg_left (hM y hy).2 hc))
  exact ⟨fun _ h => ⟨a, b, ha, hb, Std.lt_trans (bound h) gap⟩,
    c * c, ⟨a, b, ha, hb, gap⟩, fun h => Rat.lt_irrefl (bound h)⟩

section OrderedMass

open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- An ordered embedding of the rational weights into the ambient ring. -/
structure MassEmbedding (ι : Rat → R) : Prop where
  zero : ι 0 = 0
  one : ι 1 = 1
  add : ∀ a b, ι (a + b) = ι a + ι b
  mul : ∀ a b, ι (a * b) = ι a * ι b
  le : ∀ {a b}, a ≤ b → ι a ≤ ι b
  lt : ∀ {a b}, a < b → ι a < ι b

/-- The ordinary least-upper-bound property, with the upper bound ranging over the ambient type. -/
structure IsMassSup (ι : Rat → R) (S : Rat → Prop) (s : R) : Prop where
  upper : ∀ q, S q → ι q ≤ s
  least : ∀ y, (∀ q, S q → ι q ≤ y) → s ≤ y

theorem sup_product_lt {ι : Rat → R} (e : MassEmbedding ι)
    {M L U : Rat → Prop} {mid left right : R}
    (sm : IsMassSup ι M mid) (sl : IsMassSup ι L left) (sr : IsMassSup ι U right)
    {c a b : Rat} (zero_mem : M 0) (bound : ∀ q, M q → q ≤ c)
    (ha : L a) (hb : U b) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (gap : c * c < a * b) :
    mid * mid < left * right := by
  have mid0 := sm.upper 0 zero_mem
  rw [e.zero] at mid0
  have mc := sm.least (ι c) (fun q hq => e.le (bound q hq))
  have a0' := e.le a0
  have b0' := e.le b0
  rw [e.zero] at a0' b0'
  have gap' := e.lt gap
  rw [e.mul, e.mul] at gap'
  have lower := sl.upper a ha
  have upper := sr.upper b hb
  exact lt_of_le_of_lt (le_trans
    (OrderedRing.mul_le_mul_of_nonneg_right mc mid0)
    (OrderedRing.mul_le_mul_of_nonneg_left mc (le_trans mid0 mc))) <|
    lt_of_lt_of_le gap' (le_trans
      (OrderedRing.mul_le_mul_of_nonneg_right lower b0')
      (OrderedRing.mul_le_mul_of_nonneg_left upper (le_trans a0' lower)))

/-- A common positive scaling includes the normalization of an m-fold convolution. -/
theorem scale_midpoint_failure {h l r s : R} (hs : 0 < s) (gap : h * h < l * r) :
    (s * h) * (s * h) < (s * l) * (s * r) := by
  have scaled := OrderedRing.mul_lt_mul_of_pos_left gap (OrderedRing.mul_pos hs hs)
  grind only [CommRing.mul_comm, Semiring.mul_assoc]

end OrderedMass
end GaussianMidpoint
