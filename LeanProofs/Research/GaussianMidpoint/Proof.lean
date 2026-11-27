import LeanProofs.Research.GaussianMidpoint.Geometry
import LeanProofs.Research.GaussianMidpoint.Mass
import LeanProofs.Research.GaussianMidpoint.Supremum

namespace GaussianMidpoint

def precision (k m : Nat) := 2 * ((5 + k) * m) + 22

def gaussian (t : Nat) (p : Point) : Rat := dyadic (t * energy p)

theorem full_support (t : Nat) (p : Point) : 0 < gaussian t p := dyadic_pos _

theorem tuple_weight (t : Nat) (r : Row) :
    (r.map (gaussian t)).prod = dyadic (t * center r) := by
  induction r with
  | nil => simp [center, dyadic]
  | cons p r ih =>
    change gaussian t p * (r.map (gaussian t)).prod = dyadic (t * (energy p + center r))
    rw [ih, Nat.mul_add, dyadic_add]
    rfl

/-- Each occurrence in a row is a labeled summand. Distinct rows count separately. -/
def partialMass (t : Nat) (rows : List Row) : Rat :=
  (rows.map (fun r => dyadic (t * center r))).sum

def FiniteMass (k m t : Nat) (z : Point) (q : Rat) : Prop :=
  ∃ rows : List Row, rows.Nodup ∧ (∀ r ∈ rows, Fiber k m z r) ∧ partialMass t rows = q

private theorem finite_zero (k m t : Nat) (z : Point) : FiniteMass k m t z 0 :=
  ⟨[], by simp, by simp, rfl⟩

private theorem single_mass {k m t z r} (hr : Fiber k m z r) :
    FiniteMass k m t z (dyadic (t * center r)) := by
  exact ⟨[r], by simp, by simpa using hr, by simp [partialMass, Rat.add_zero]⟩

private theorem partial_nonneg (t : Nat) (rows : List Row) : 0 ≤ partialMass t rows := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons r rows ih =>
    change 0 ≤ dyadic (t * center r) + partialMass t rows
    have := dyadic_pos (t * center r)
    grind

private theorem sum_majorant {rows : List Row} {t : Nat} {a : Rat}
    (h : ∀ r ∈ rows, dyadic (t * center r) ≤ a * dyadic (size r)) :
    partialMass t rows ≤ a * (rows.map (fun r => dyadic (size r))).sum := by
  induction rows with
  | nil => simp [partialMass]
  | cons r rs ih =>
    have hr := h r (by simp)
    have hrs := ih (fun x hx => h x (by simp [hx]))
    change dyadic (t * center r) + partialMass t rs ≤
      a * (dyadic (size r) + (rs.map (fun x => dyadic (size x))).sum)
    rw [Rat.mul_add]
    grind

/-- This also bounds the unnormalized partition sum (take one-point rows and omit
the target constraint). The bound applies before filtering by a target. -/
theorem uniform_mass_bound {k m t : Nat} (ht : 1 ≤ t) {rows : List Row}
    (hd : rows.Nodup) (hm : ∀ r ∈ rows, r.length = m)
    (hw : ∀ r ∈ rows, ∀ p ∈ r, p.length = 5 + k) :
    partialMass t rows ≤ (4 : Rat)^((5+k)*m) := by
  have h := sum_majorant (a := 1) (rows := rows) (t := t) (by
    intro r _
    rw [Rat.one_mul]
    apply dyadic_antitone
    exact Nat.le_trans (size_le_center r) (by simpa using Nat.mul_le_mul_right (center r) ht))
  rw [Rat.one_mul] at h
  exact Rat.le_trans h (geometric_mass_bound rows m (5+k) hd hm hw)

private theorem mid_exponent {k m : Nat} {r : Row} (hr : Fiber k m (mid k) r) :
    20 * precision k m + 1 + 2 * ((5+k)*m) + size r ≤ precision k m * center r := by
  let n := (5+k)*m
  change 20 * (2*n+22) + 1 + 2*n + size r ≤ (2*n+22) * center r
  have g := Nat.mul_le_mul_left (2*n+21) (mid_center_bound hr)
  have s := size_le_center r
  rw [show 2*n+22 = (2*n+21)+1 by omega, Nat.add_mul, Nat.one_mul]
  omega

/-- Arbitrary finite subsums at the midpoint, including subsums in boxes of any size. -/
theorem midpoint_mass_bound {k m q} (h : FiniteMass k m (precision k m) (mid k) q) :
    q ≤ dyadic (20 * precision k m + 1) := by
  obtain ⟨rows, hd, hf, rfl⟩ := h
  let n := (5+k)*m
  let c := 20 * precision k m + 1
  have major := sum_majorant (a := dyadic (c + 2*n)) (rows := rows) (t := precision k m) (by
    intro r hr
    rw [← dyadic_add]
    exact dyadic_antitone (mid_exponent (hf r hr)))
  have total := geometric_mass_bound rows m (5+k) hd
    (fun r hr => (hf r hr).length_eq) (fun r hr p hp => ((hf r hr).valid p hp).length_eq)
  apply Rat.le_trans major
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left total (Rat.le_of_lt (dyadic_pos _)))
  change dyadic (c+2*n) * (4 : Rat)^n ≤ dyadic c
  rw [dyadic_add, Rat.mul_assoc, dyadic_cancel, Rat.mul_one]
  exact Rat.le_refl

private theorem rational_gap (t : Nat) :
    dyadic (20*t+1) * dyadic (20*t+1) < dyadic (t*16) * dyadic (t*24) := by
  rw [← dyadic_add, ← dyadic_add, show 20*t+1+(20*t+1) = (t*16+t*24)+2 by omega, dyadic_add]
  have h : dyadic 2 < 1 := by unfold dyadic; grind [Rat.pow_succ]
  simpa using Rat.mul_lt_mul_of_pos_left h (dyadic_pos (t*16+t*24))

private theorem endpoint_masses (k m : Nat) (hm : 3 ≤ m) (t : Nat) :
    FiniteMass k m t (left k) (dyadic (t*16)) ∧
    FiniteMass k m t (right k) (dyadic (t*24)) := by
  obtain ⟨l, hl, el⟩ := left_witness k m hm
  obtain ⟨r, hr, er⟩ := right_witness k m hm
  exact ⟨el ▸ single_mass hl, er ▸ single_mass hr⟩

/-- Strict comparison of concrete rational lower cuts, without choosing an ambient real type. -/
theorem midpoint_cut_failure (k m : Nat) (hm : 3 ≤ m) :
    let F := FiniteMass k m (precision k m)
    (∀ q, ProductBelow (F (mid k)) (F (mid k)) q →
      ProductBelow (F (left k)) (F (right k)) q) ∧
    ∃ q, ProductBelow (F (left k)) (F (right k)) q ∧
      ¬ ProductBelow (F (mid k)) (F (mid k)) q := by
  obtain ⟨hl, hr⟩ := endpoint_masses k m hm (precision k m)
  apply product_cuts_separated _ (Rat.le_of_lt (dyadic_pos _)) hl hr (rational_gap _)
  intro q hq
  refine ⟨?_, midpoint_mass_bound hq⟩
  obtain ⟨rows, _, _, rfl⟩ := hq
  exact partial_nonneg _ _

open Lean.Grind Std in
theorem midpoint_failure {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {ι : Rat → R} (e : MassEmbedding ι)
    (k m : Nat) (hm : 3 ≤ m) (F : Point → R)
    (sums : ∀ z, Valid k z → IsMassSup ι (FiniteMass k m (precision k m) z) (F z)) :
    F (mid k) * F (mid k) < F (left k) * F (right k) := by
  obtain ⟨hl, hr⟩ := endpoint_masses k m hm (precision k m)
  exact sup_product_lt e (sums _ (mid_valid k)) (sums _ (left_valid k)) (sums _ (right_valid k))
    (finite_zero ..) (fun _ => midpoint_mass_bound) hl hr
    (Rat.le_of_lt (dyadic_pos _)) (Rat.le_of_lt (dyadic_pos _)) (rational_gap _)

end GaussianMidpoint
