import LeanProofs.Research.FourIntervals.Proof
import LeanProofs.Research.FourIntervals.Segments

namespace FourIntervals.Paths

open Lean.Grind Std

abbrev Point (K : Type u) := Fin 7 → K

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

def Dominant (p : Point K) : Prop :=
  (∀ i, 0 ≤ p i) ∧ 0 < excess (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)

def Segment (p q : Point K) : Prop :=
  ∀ s t : K, 0 ≤ s → 0 ≤ t → s + t = 1 → Dominant (fun i => s * p i + t * q i)

inductive PolygonalPath : Point K → Point K → Prop where
  | single {p} : Dominant p → PolygonalPath p p
  | extend {p q r} : PolygonalPath p q → Segment q r → PolygonalPath p r

def SameSector (p q : Point K) : Prop :=
  (p 1 < p 5 ↔ q 1 < q 5) ∧ (p 2 < p 4 ↔ q 2 < q 4)

omit [DecidableLE K] in
private theorem stays_negative {a b : K}
    (avoid : ∀ s t : K, 0 ≤ s → 0 ≤ t → s + t = 1 → s*a + t*b ≠ 0)
    (ha : a < 0) : b < 0 := by
  apply Classical.byContradiction
  intro h
  have hb := LinearOrder.le_of_not_lt h
  let d := b - a
  have hd : 0 < d := by dsimp [d]; grind
  have hinv := Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hd)
  have hs := OrderedRing.mul_nonneg hb hinv
  have ht := OrderedRing.mul_nonneg (show 0 ≤ -a by grind) hinv
  have hsum : b * d⁻¹ + (-a) * d⁻¹ = 1 := calc
    _ = d * d⁻¹ := by dsimp [d]; grind
    _ = 1 := Field.mul_inv_cancel (Preorder.ne_of_gt hd)
  exact avoid _ _ hs ht hsum (by grind)

private theorem segment_side {p q : Point K} (segment : Segment p q) (i j : Fin 7)
    (off : ∀ r : Point K, Dominant r → r i ≠ r j) :
    p i < p j ↔ q i < q j := by
  have noZero (s t : K) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t=1) :
      s*(p i-p j) + t*(q i-q j) ≠ 0 := by
    have hn := off _ (segment s t hs ht h)
    intro he
    apply hn
    grind
  constructor
  · intro h
    have := stays_negative noZero (show p i-p j < 0 by grind)
    grind
  · intro h
    have rev (s t : K) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t=1) :
        s*(q i-q j) + t*(p i-p j) ≠ 0 := by
      have := noZero t s ht hs (by grind)
      grind
    have := stays_negative rev (show q i-q j < 0 by grind)
    grind

/-- Every finite chain of closed segments in the dominant region preserves both signs.
    The coordinates may vanish, and the ordered field need not be complete. -/
theorem polygonalPath_sameSector {p q : Point K} (path : PolygonalPath p q) : SameSector p q := by
  have walls (r : Point K) (hr : Dominant r) : r 1 ≠ r 5 ∧ r 2 ≠ r 4 :=
    positive_off_walls _ _ _ _ _ _ _ (hr.1 0) (hr.1 1) (hr.1 2) (hr.1 3)
      (hr.1 4) (hr.1 5) (hr.1 6) hr.2
  induction path with
  | single => exact ⟨Iff.rfl, Iff.rfl⟩
  | extend _ segment ih => exact ⟨ih.1.trans (segment_side segment 1 5 fun r h => (walls r h).1),
      ih.2.trans (segment_side segment 2 4 fun r h => (walls r h).2)⟩

attribute [local instance] Ring.intCast

def witnessCoordinates : Bool × Bool → List Int
  | (true, false) => [3,2,2,4,1,3,3]
  | (true, true) => [1,2,2,5,9,9,1]
  | (false, true) => [3,3,1,4,2,2,3]
  | (false, false) => [1,9,9,5,2,2,1]

def witness (label : Bool × Bool) : Point K :=
  fun i => (Segments.ray (witnessCoordinates label) i : K)

omit [DecidableLE K] in
private theorem cast_lt {a b : Int} : ((a : K) < (b : K)) ↔ a < b := by
  constructor
  · apply OrderedRing.lt_of_intCast_lt_intCast
  · intro hab
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.le_of_intCast_le_intCast b a (LinearOrder.le_of_not_lt hn : (b : K) ≤ a)
    omega

theorem witness_positive (label : Bool × Bool) :
    (∀ i, 0 < witness (K := K) label i) ∧ Dominant (witness (K := K) label) := by
  have hi : ∀ i : Fin 7, 0 < Segments.ray (witnessCoordinates label) i := by
    obtain ⟨a,b⟩ := label
    cases a <;> cases b <;> decide
  have positive (i : Fin 7) : 0 < witness (K := K) label i := by
    change 0 < (Segments.ray (witnessCoordinates label) i : K)
    rw [← Ring.intCast_zero]
    exact cast_lt.mpr (hi i)
  refine ⟨positive, fun i => Std.le_of_lt (positive i), ?_⟩
  have linked : ∃ r, (r, witnessCoordinates label) ∈ Segments.links := by
    obtain ⟨a,b⟩ := label
    cases a <;> cases b
    · exact ⟨[0,3,3,1,0,1,1], by decide⟩
    · exact ⟨[2,2,0,3,1,1,2], by decide⟩
    · exact ⟨[2,1,1,3,0,2,2], by decide⟩
    · exact ⟨[0,1,1,2,4,4,0], by decide⟩
  obtain ⟨r,hr⟩ := linked
  have h := Segments.positive_link hr (0 : K) 1 (Std.le_refl _) (by grind) (by grind)
  let w := Segments.ray (witnessCoordinates label)
  change 0 < excess (w 0 : K) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  simpa only [w, Segments.excessAt, Segments.blend, Segments.columnPair, dot, List.headD_cons,
    List.tail_cons, Semiring.mul_zero, Semiring.mul_one, Semiring.add_zero, AddCommMonoid.zero_add,
    witness] using h

omit [DecidableLE K] in
private theorem witness_label (label : Bool × Bool) :
    (witness (K := K) label 1 < witness label 5 ↔ label.1 = true) ∧
    (witness (K := K) label 2 < witness label 4 ↔ label.2 = true) := by
  simp only [witness, cast_lt]
  obtain ⟨a,b⟩ := label
  cases a <;> cases b <;> decide

omit [DecidableLE K] in
theorem witness_sector_injective {l r : Bool × Bool}
    (sector : SameSector (witness (K := K) l) (witness r)) : l = r := by
  obtain ⟨la,lb⟩ := witness_label (K := K) l
  obtain ⟨ra,rb⟩ := witness_label (K := K) r
  have h₁ := la.symm.trans (sector.1.trans ra)
  have h₂ := lb.symm.trans (sector.2.trans rb)
  apply Prod.ext <;> grind

/-- The four strictly positive witnesses are pairwise separated even if a path
    may use zero widths or zero gaps. -/
theorem four_separated_witnesses :
    (∀ label, (∀ i, 0 < witness (K := K) label i) ∧ Dominant (witness (K := K) label)) ∧
    (∀ l r, PolygonalPath (witness (K := K) l) (witness r) → l = r) := by
  refine ⟨witness_positive, ?_⟩
  intro l r h
  exact witness_sector_injective (polygonalPath_sameSector h)

end FourIntervals.Paths
