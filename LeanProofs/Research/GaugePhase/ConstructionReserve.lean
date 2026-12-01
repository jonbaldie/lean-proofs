import LeanProofs.Research.GaugePhase.ConstructionCoordinates

namespace LeanProofs.GaugePhase.Construction

/-- The work of a mode on its private channel and on both orientations of its incident edges. -/
def moment (A : Fin n → Rat) (B : Fin n → Fin n → Rat)
    (y : Fin n → Rat) (z : Fin n → Fin n → Rat) (i : Fin n) : Rat :=
  A i * y i + total (fun j => B i j * z i j) + total (fun j => B j i * z j i)

private theorem discr_bound {b m e : Rat} (hb : 0 ≤ b)
    (h : ∀ q, 2 * m * q ≤ b * q * q + e) : m * m ≤ b * e := by
  by_cases hzero : b = 0
  · subst b
    by_cases hm : m = 0
    · simp [hm]
    have hden : 2 * m ≠ 0 := by grind
    have h' := h ((e + 1) / (2 * m))
    rw [Rat.mul_comm (2 * m), Rat.div_mul_cancel hden] at h'
    grind
  have h' := Rat.mul_le_mul_of_nonneg_right (h (m / b)) hb
  have hleft : 2 * m * (m / b) * b = 2 * m * m := by
    rw [Rat.mul_assoc (2 * m), Rat.div_mul_cancel hzero]
  have hright : (b * (m / b) * (m / b) + e) * b = m * m + b * e := by
    rw [Rat.mul_comm b (m / b), Rat.div_mul_cancel hzero, Rat.add_mul,
      Rat.mul_assoc, Rat.div_mul_cancel hzero, Rat.mul_comm e b]
  rw [hleft, hright] at h'
  grind

private theorem edge_squares (w x : Fin n → Rat) (hw : ∀ j, 0 ≤ w j) (q : Rat) :
    2 * q * total (fun j => w j * x j) ≤
      2 * q * q * total w + (1 / 2 : Rat) * total (fun j => w j * x j * x j) := by
  have h (j : Fin n) :
      2 * q * (w j * x j) ≤ 2 * q * q * w j + (1 / 2 : Rat) * (w j * x j * x j) := by
    have hs := Rat.mul_nonneg (hw j) (Lean.Grind.OrderedRing.sq_nonneg (a := x j - 2 * q))
    grind
  have ht := total_mono h
  simpa only [total_add, total_mul] using ht

/-- Charging half of each oriented edge's energy to each endpoint gives the reserve bound. -/
theorem reserve_bound (A : Fin n → Rat) (B : Fin n → Fin n → Rat) (d : Fin n → Rat)
    (ρ : Rat) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i j, 0 ≤ B i j) (hS : ∀ i j, B i j = B j i)
    (hd : ∀ i, 0 < d i) (hr : 0 ≤ ρ) (hb : ∀ i, A i + 4 * total (B i) ≤ ρ * d i)
    (y : Fin n → Rat) (z : Fin n → Fin n → Rat) :
    total (fun i => moment A B y z i * moment A B y z i / d i) ≤
      ρ * (total (fun i => A i * y i * y i) +
        total (fun i => total (fun j => B i j * z i j * z i j))) := by
  let edge (i j : Fin n) := B i j * z i j * z i j
  let energy (i : Fin n) := A i * y i * y i + (1 / 2 : Rat) * total (edge i) +
    (1 / 2 : Rat) * total (fun j => edge j i)
  have localBound (i : Fin n) : moment A B y z i * moment A B y z i / d i ≤ ρ * energy i := by
    apply Rat.le_of_mul_le_mul_right (hc := hd i)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (hd i))]
    have hm : moment A B y z i * moment A B y z i ≤ (ρ * d i) * energy i := by
      apply discr_bound (Rat.mul_nonneg hr (Rat.le_of_lt (hd i)))
      intro q
      have privateSq : 2 * q * (A i * y i) ≤ q * q * A i + A i * y i * y i := by
        have hs := Rat.mul_nonneg (hA i) (Lean.Grind.OrderedRing.sq_nonneg (a := y i - q))
        grind
      have outgoing := edge_squares (B i) (z i) (hB i) q
      have incoming := edge_squares (fun j => B j i) (fun j => z j i) (fun j => hB j i) q
      have hrow : (fun j => B j i) = B i := funext fun j => hS j i
      rw [show total (fun j => B j i) = total (B i) from congrArg total hrow] at incoming
      have hqq : 0 ≤ q*q := by
        have := Lean.Grind.OrderedRing.sq_nonneg (a := q)
        grind
      have budget := Rat.mul_le_mul_of_nonneg_left (hb i) hqq
      change 2 * (A i * y i + _ + _) * q ≤ ρ * d i * q * q +
        (A i * y i * y i + (1 / 2 : Rat) * total (fun j => B i j * z i j * z i j) +
          (1 / 2 : Rat) * total (fun j => B j i * z j i * z j i))
      grind only
    calc
      _ ≤ _ := hm
      _ = _ := by grind only
  calc
    _ ≤ total (fun i => ρ * energy i) := total_mono localBound
    _ = _ := by
      rw [total_mul]
      congr 1
      change total (fun i => _ + _ + _) = total (fun i => A i * y i * y i) + total (fun i => total (edge i))
      simp only [total_add, total_mul]
      rw [← total_swap edge]
      grind only

end LeanProofs.GaugePhase.Construction
