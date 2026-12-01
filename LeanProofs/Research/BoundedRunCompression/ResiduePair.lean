import LeanProofs.Research.BoundedRunCompression.Cycle

namespace LeanProofs.Research.BoundedRunCompression

private def signedCeil (x : Int) (c : Nat) : Int := (x + c - 1) / c

private theorem cast_ceilRuns (n c : Nat) (hc : 0 < c) :
    (ceilRuns n c : Int) = signedCeil n c := by
  unfold ceilRuns signedCeil
  rw [Int.natCast_ediv, Int.natCast_sub (by omega), Int.natCast_add]
  rfl

private theorem signedCeil_le_cost (x : Int) (c : Nat) (hc : 0 < c) :
    signedCeil x c ≤ (ceilRuns x.natAbs c : Int) := by
  rw [cast_ceilRuns _ _ hc]
  exact Int.ediv_le_ediv (by omega) (by omega)

private theorem signedCeil_eq_cost (x : Int) (c : Nat) (hc : 0 < c) (hx : 0 ≤ x) :
    signedCeil x c = (ceilRuns x.natAbs c : Int) := by
  rw [cast_ceilRuns _ _ hc]
  congr 1
  omega

private theorem signed_pair (c : Nat) (hc : 2 ≤ c) (k x : Int) :
    signedCeil x c + signedCeil (k * c + 2 - x) c =
      k + 1 + if x % (c : Int) = 1 then 1 else 0 := by
  let q := x / (c : Int)
  let u := x % (c : Int)
  have hc' : (0 : Int) < c := by omega
  have hu0 : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have huc : u < c := Int.emod_lt_of_pos _ hc'
  have hxu : x = q * (c : Int) + u := (Int.ediv_mul_add_emod ..).symm
  have h₁ : x + (c : Int) - 1 = (u + c - 1) + q * c := by omega
  have h₂ : k * (c : Int) + 2 - x + c - 1 = (1 - u + c) + (k - q) * c := by
    rw [Int.sub_mul]
    omega
  unfold signedCeil
  rw [h₁, h₂, Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_ediv_right _ _ (by omega)]
  change (u + c - 1) / (c : Int) + q + ((1 - u + c) / (c : Int) + (k - q)) = _
  have ho (z : Int) (hl : (c : Int) ≤ z) (hr : z < c + (c : Int)) : z / (c : Int) = 1 := by
    have h : z = (z - c) + 1 * (c : Int) := by omega
    conv => lhs; rw [h]
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.zero_add]
  change _ = k + 1 + if u = 1 then 1 else 0
  by_cases hz : u = 0
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), ho _ (by omega) (by omega), ite_eq_right (by omega)]
    omega
  · rw [ho _ (by omega) (by omega)]
    by_cases h1 : u = 1
    · rw [ho _ (by omega) (by omega), ite_eq_left h1]
      omega
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), ite_eq_right h1]
      omega

structure Exclusion where
  modulus : Nat
  forbidden : Int
  two_le : 2 ≤ modulus

namespace Exclusion

def phase (g : Exclusion) : Int := -((1 - g.forbidden) % (g.modulus : Int))

def right (g : Exclusion) (M : Nat) : Int := g.phase + 2 * (M : Int) + 2

def edges (g : Exclusion) (M : Nat) : List Edge :=
  [⟨g.phase, g.modulus⟩, ⟨g.right M, g.modulus⟩]

def baseline (g : Exclusion) (M : Nat) : Nat := 2 * (M / g.modulus) + 1

def penalty (g : Exclusion) (t : Int) : Nat :=
  if t % (g.modulus : Int) = g.forbidden % (g.modulus : Int) then 1 else 0

private theorem phase_shift (g : Exclusion) (t : Int) :
    (t - g.phase) % (g.modulus : Int) = 1 ↔
      t % (g.modulus : Int) = g.forbidden % (g.modulus : Int) := by
  let c := (g.modulus : Int)
  have hc : 1 < c := by have := g.two_le; omega
  have h1 : (1 : Int) % c = 1 := Int.emod_eq_of_lt (by omega) hc
  change (t - -((1 - g.forbidden) % c)) % c = 1 ↔ _
  rw [Int.sub_neg, Int.add_emod_emod]
  calc
    (t + (1 - g.forbidden)) % c = 1 ↔ (t + (1 - g.forbidden)) % c = 1 % c := by rw [h1]
    _ ↔ (t - g.forbidden) % c = 0 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      rw [show t + (1 - g.forbidden) - 1 = t - g.forbidden by omega]
    _ ↔ _ := Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

private theorem signed_cost (g : Exclusion) (M : Nat) (hd : g.modulus ∣ M) (t : Int) :
    signedCeil (t - g.phase) g.modulus + signedCeil (g.right M - t) g.modulus =
      (g.baseline M + g.penalty t : Nat) := by
  have hmul : ((M / g.modulus : Nat) : Int) * (g.modulus : Int) = M := by
    rw [← Int.natCast_mul, Nat.div_mul_cancel hd]
  have hright : g.right M - t = (2 * ((M / g.modulus : Nat) : Int)) * (g.modulus : Int) +
      2 - (t - g.phase) := by
    rw [Int.mul_assoc, hmul]
    unfold right
    omega
  rw [hright, signed_pair _ g.two_le]
  simp only [g.phase_shift, baseline, penalty]
  split <;> simp

theorem cost_lower (g : Exclusion) (M : Nat) (hd : g.modulus ∣ M) (t : Int) :
    g.baseline M + g.penalty t ≤ cycleCost (g.edges M) t := by
  have hc : 0 < g.modulus := by have := g.two_le; omega
  have h := g.signed_cost M hd t
  have h₁ := signedCeil_le_cost (t - g.phase) g.modulus hc
  have h₂ := signedCeil_le_cost (g.right M - t) g.modulus hc
  change _ ≤ ceilRuns (t - g.phase).natAbs g.modulus +
    (ceilRuns (t - g.right M).natAbs g.modulus + 0)
  rw [← Int.natAbs_neg (g.right M - t), Int.neg_sub] at h₂
  omega

theorem cost_exact (g : Exclusion) (M : Nat) (hd : g.modulus ∣ M) (t : Int)
    (hl : g.phase ≤ t) (hr : t ≤ g.right M) :
    cycleCost (g.edges M) t = g.baseline M + g.penalty t := by
  have hc : 0 < g.modulus := by have := g.two_le; omega
  have h := g.signed_cost M hd t
  rw [signedCeil_eq_cost _ _ hc (by omega), signedCeil_eq_cost _ _ hc (by omega)] at h
  change ceilRuns (t - g.phase).natAbs g.modulus +
    (ceilRuns (t - g.right M).natAbs g.modulus + 0) = _
  rw [← Int.natAbs_neg (g.right M - t), Int.neg_sub] at h
  omega

theorem cost_in_window (g : Exclusion) (M : Nat) (hd : g.modulus ∣ M) (t : Int)
    (hl : 0 ≤ t) (hr : t < M) :
    cycleCost (g.edges M) t = g.baseline M + g.penalty t := by
  have hc : (0 : Int) < g.modulus := by have := g.two_le; omega
  have hlo := Int.emod_nonneg (1 - g.forbidden) (show (g.modulus : Int) ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos (1 - g.forbidden) hc
  have hle : g.modulus ≤ M := Nat.le_of_dvd (by omega) hd
  apply g.cost_exact M hd t <;> simp only [right, phase] <;> omega

theorem penalty_mod (g : Exclusion) (M : Nat) (hd : g.modulus ∣ M) (t : Int) :
    g.penalty (t % (M : Int)) = g.penalty t := by
  obtain ⟨k, hk⟩ := hd
  have hi : (g.modulus : Int) ∣ (M : Int) := ⟨k, by exact_mod_cast hk⟩
  simp only [penalty, Int.emod_emod_of_dvd _ hi]

end Exclusion
end LeanProofs.Research.BoundedRunCompression
