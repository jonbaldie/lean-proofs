import Std

namespace RollSpectrum.WeakThreshold

open Lean.Grind Std
open Lean.Grind.Semiring Lean.Grind.CommSemiring
open Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

attribute [local instance] Semiring.natCast

def Archimedean (K : Type u) [NatCast K] [LT K] : Prop :=
  ∀ x : K, ∃ n : Nat, x < (n : K)

def HasSquareRoots (K : Type u) [Field K] [LE K] : Prop :=
  ∀ x : K, 0 ≤ x → ∃ y : K, 0 ≤ y ∧ y ^ 2 = x

def Eventually (P : Nat → Prop) : Prop :=
  ∃ N, ∀ n, N ≤ n → P n

variable (q r s a : K)

def traceMagnitude (n : Nat) : K :=
  (s / (2 * r)) * q ^ (2 * n) + (s * r / 2) / q ^ (2 * n)

def halfAttenuation (n : Nat) : K :=
  a ^ (16 * n + 4)

def cycleGain (n : Nat) (lam : K) : K :=
  a ^ (32 * n + 8) * lam ^ 2

def TraceUnstable (n : Nat) : Prop :=
  1 + (halfAttenuation a n) ^ 4 <
    (halfAttenuation a n) ^ 2 * ((traceMagnitude q r s n) ^ 2 - 2)

variable {q r s a}

private theorem power_nonneg {x : K} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact Preorder.le_of_lt zero_lt_one
  | succ n ih => rw [pow_succ]; exact mul_nonneg ih hx

omit [LawfulOrderLT K] in
private theorem power_pos {x : K} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_lt_one
  | succ n ih => rw [pow_succ]; exact mul_pos ih hx

private theorem power_le_power {x y : K} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Std.le_trans (mul_le_mul_of_nonneg_right ih hx)
      (mul_le_mul_of_nonneg_left hxy (power_nonneg (Std.le_trans hx hxy) n))

private theorem power_at_most_one {x : K} (hx : 0 ≤ x) (h1 : x ≤ 1) (n : Nat) :
    x ^ n ≤ 1 := by
  simpa only [one_pow] using power_le_power hx h1 n

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem pow_mul_nat (x : K) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

private theorem bernoulli {x : K} (hx : 1 ≤ x) (n : Nat) :
    1 + (n : K) * (x - 1) ≤ x ^ n := by
  induction n with
  | zero => simp [natCast_zero, pow_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [pow_succ, natCast_succ]
    have hn := mul_nonneg (natCast_nonneg (R := K) (a := n)) (sq_nonneg (a := x - 1))
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ x by grind)
    grind

theorem eventually_power_gt (arch : Archimedean K) {x : K} (hx : 1 < x)
    (k : Nat) (hk : 0 < k) (M : K) : Eventually (fun n => M < x ^ (k * n)) := by
  have hd : 0 < x - 1 := by grind
  obtain ⟨N, hN⟩ := arch (M * (x - 1)⁻¹)
  refine ⟨N, fun n hn => ?_⟩
  have hcast := natCast_le_natCast_of_le (R := K) N (k * n)
    (by have := Nat.mul_le_mul_right n (show 1 ≤ k by omega); omega)
  have hb := bernoulli (Preorder.le_of_lt hx) (k * n)
  have h := mul_lt_mul_of_pos_right (Preorder.lt_of_lt_of_le hN hcast) hd
  rw [mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hd), mul_one] at h
  grind

private theorem eventually_scaled_power_lt (arch : Archimedean K) {x : K}
    (hx : 0 ≤ x) (hx1 : x < 1) (k : Nat) (hk : 0 < k) (C ε : K) (hε : 0 < ε) :
    Eventually (fun n => C * x ^ (k * n) < ε) := by
  rcases PartialOrder.le_iff_lt_or_eq.mp hx with hx | hx
  · have hxi := inv_pos_iff.mpr hx
    have hinv := Field.mul_inv_cancel (Preorder.ne_of_gt hx)
    have hgt : 1 < x⁻¹ := by
      have h := mul_lt_mul_of_pos_right hx1 hxi
      rwa [hinv, one_mul] at h
    obtain ⟨N, hN⟩ := eventually_power_gt arch hgt k hk (C * ε⁻¹)
    refine ⟨N, fun n hn => ?_⟩
    have hpow := power_pos hx (k * n)
    have h := (mul_inv_lt_iff_lt_mul C ((x⁻¹) ^ (k * n)) hε).mp (hN n hn)
    rw [← Field.inv_pow] at h
    have hh := mul_lt_mul_of_pos_left h hpow
    grind
  · refine ⟨1, fun n hn => ?_⟩
    have hp : 0 < k * n := Nat.mul_pos hk (by omega)
    change C * x ^ (k * n) < ε
    rw [← hx, show k * n = (k * n - 1) + 1 by omega, pow_succ, mul_zero, mul_zero]
    exact hε

private theorem normalize_trace (n : Nat) (hq : 0 < q) :
    halfAttenuation a n * traceMagnitude q r s n =
      (q * a ^ 8) ^ (2 * n) *
        (a ^ 4 * (s / (2 * r)) +
          (a ^ 4 * (s * r / 2)) * (q⁻¹) ^ (4 * n)) := by
  have e : 16 * n + 4 = 8 * (2 * n) + 4 := by omega
  have e' : 4 * n = 2 * n + 2 * n := by omega
  have hZ := power_pos hq (2 * n)
  have hZinv := Field.mul_inv_cancel (Preorder.ne_of_gt hZ)
  unfold halfAttenuation traceMagnitude
  rw [e, pow_add, pow_mul_nat, mul_pow, e', pow_add, ← Field.inv_pow]
  simp only [Field.div_eq_mul_inv]
  grind

private theorem quotient_pos {x y : K} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  rw [Field.div_eq_mul_inv]
  exact mul_pos hx (inv_pos_iff.mpr hy)

private theorem trace_gt_two (arch : Archimedean K)
    (hq : 1 < q) (hr : 0 < r) (hs : 0 < s) :
    Eventually (fun n => 2 < traceMagnitude q r s n) := by
  let A := s / (2 * r)
  have hA : 0 < A := quotient_pos hs (by grind)
  obtain ⟨N, hN⟩ := eventually_power_gt arch hq 2 (by decide) (2 * A⁻¹)
  refine ⟨N, fun n hn => ?_⟩
  have h := (mul_inv_lt_iff_lt_mul 2 (q ^ (2 * n)) hA).mp (hN n hn)
  have hZ := power_pos (show 0 < q by grind) (2 * n)
  have hB : 0 ≤ (s * r / 2) / q ^ (2 * n) :=
    Preorder.le_of_lt (quotient_pos (quotient_pos (mul_pos hs hr) (by grind)) hZ)
  change 2 < A * q ^ (2 * n) + (s * r / 2) / q ^ (2 * n)
  grind

private theorem square_lt_square_iff {x y : K} (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ 2 < y ^ 2 ↔ x < y := by
  have hp : 0 < y + x := by grind
  have h := mul_lt_mul_iff_of_pos_right (a := x) (b := y) hp
  grind

theorem traceUnstable_iff {n : Nat} (ha : 0 ≤ a) (hH : 2 < traceMagnitude q r s n) :
    TraceUnstable q r s a n ↔
      1 + (halfAttenuation a n) ^ 2 < halfAttenuation a n * traceMagnitude q r s n := by
  let b := halfAttenuation a n
  let H := traceMagnitude q r s n
  have hb : 0 ≤ b := power_nonneg ha _
  have hpos : 0 < 1 + b ^ 2 := by have := sq_nonneg (a := b); grind
  have hnonneg : 0 ≤ b * H := mul_nonneg hb (by grind)
  have hp : 0 < b * H + (1 + b ^ 2) := by grind
  have h := mul_lt_mul_iff_of_pos_right
    (a := 1 + b ^ 2) (b := b * H) hp
  change 1 + b ^ 4 < b ^ 2 * (H ^ 2 - 2) ↔ 1 + b ^ 2 < b * H
  grind

theorem exists_expanding_root (sqrt : HasSquareRoots K) {H : K} (hH : 2 < H) :
    ∃ lam : K, 1 < lam ∧ lam + lam⁻¹ = H := by
  have hsq : 0 ≤ H ^ 2 - 4 := by
    have := sq_nonneg (a := H - 2)
    grind
  obtain ⟨d, hd, hd2⟩ := sqrt _ hsq
  let lam := (H + d) / 2
  have hlam : 1 < lam := by dsimp [lam]; grind
  have he : lam * (H - lam) = 1 := by dsimp [lam]; grind
  exact ⟨lam, hlam, by have := Field.eq_inv_of_mul_eq_one (show (H - lam) * lam = 1 by grind); grind⟩

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem cycleGain_eq_half_sq (n : Nat) (lam : K) :
    cycleGain a n lam = (halfAttenuation a n * lam) ^ 2 := by
  unfold cycleGain halfAttenuation
  rw [show 32 * n + 8 = (16 * n + 4) + (16 * n + 4) by omega, pow_add]
  grind

theorem cycleGain_gt_one_iff_trace {n : Nat} {lam : K}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hlam : 1 < lam)
    (hH : 2 < traceMagnitude q r s n)
    (hroot : lam + lam⁻¹ = traceMagnitude q r s n) :
    1 < cycleGain a n lam ↔ TraceUnstable q r s a n := by
  let b := halfAttenuation a n
  have hb : 0 ≤ b := power_nonneg ha _
  have hb1 : b ≤ 1 := power_at_most_one ha ha1 _
  have hlam0 : 0 < lam := by grind
  have hi := Field.mul_inv_cancel (Preorder.ne_of_gt hlam0)
  have hf : 0 < 1 - b * lam⁻¹ := by
    have h := mul_lt_mul_of_pos_right (show b < lam by grind) (inv_pos_iff.mpr hlam0)
    grind
  have hmono := mul_lt_mul_iff_of_pos_right (a := 0) (b := b * lam - 1) hf
  have he : (b * lam - 1) * (1 - b * lam⁻¹) =
      b * (lam + lam⁻¹) - (1 + b ^ 2) := by grind
  rw [zero_mul, he] at hmono
  have ht : 1 + b ^ 2 < b * (lam + lam⁻¹) ↔ 1 < b * lam := by grind
  rw [cycleGain_eq_half_sq, traceUnstable_iff ha hH, ← hroot]
  change 1 < (b * lam) ^ 2 ↔ 1 + b ^ 2 < b * (lam + lam⁻¹)
  have hsq := square_lt_square_iff (x := 1) (y := b * lam)
  have hn := mul_nonneg hb (Preorder.le_of_lt hlam0)
  by_cases h0 : 0 < b * lam
  · have hsq' := hsq (Preorder.le_of_lt zero_lt_one) h0
    simpa only [one_pow] using hsq'.trans ht.symm
  · rw [ht, show b * lam = 0 by grind]; grind

private theorem inv_lt_one {x : K} (hx : 1 < x) : x⁻¹ < 1 := by
  have h0 : 0 < x := by grind
  have h := mul_lt_mul_of_pos_right hx (inv_pos_iff.mpr h0)
  rwa [one_mul, Field.mul_inv_cancel (Preorder.ne_of_gt h0)] at h

private theorem critical_half_sq (hp : q * a ^ 8 = 1) (n : Nat) :
    (halfAttenuation a n) ^ 2 = q⁻¹ * (q⁻¹) ^ (4 * n) := by
  have ha : a ^ 8 = q⁻¹ := Field.eq_inv_of_mul_eq_one (by grind)
  unfold halfAttenuation
  rw [← pow_mul_nat, show (16 * n + 4) * 2 = 8 * (4 * n) + 8 by omega,
    pow_add, pow_mul_nat, ha, mul_comm]

private theorem critical_coefficient {C : K} (hC : 0 < C)
    (hA : C ^ 2 * (4 * r ^ 2 * q) = 3) (hq : 0 < q) (hr : 0 < r) :
    (1 < C ↔ 4 * r ^ 2 * q < 3) := by
  have hpos : 0 < 4 * r ^ 2 * q :=
    mul_pos (mul_pos (by grind) (sq_pos (Preorder.ne_of_gt hr))) hq
  have hmono := square_lt_square_iff (x := 1) (y := C) (by grind) hC
  rw [one_pow] at hmono
  have hscale := mul_lt_mul_iff_of_pos_right (a := 1) (b := C ^ 2) hpos
  rw [one_mul, hA, hmono] at hscale
  exact hscale.symm

theorem trace_threshold (arch : Archimedean K)
    (hq : 1 < q) (hr : 0 < r) (hs : 0 < s) (hs2 : s * s = 3)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Eventually (fun n => 2 < traceMagnitude q r s n ∧
      (TraceUnstable q r s a n ↔
        1 < q * a ^ 8 ∨ (q * a ^ 8 = 1 ∧ 4 * r ^ 2 * q < 3))) := by
  let p := q * a ^ 8
  let C := a ^ 4 * (s / (2 * r))
  let D := a ^ 4 * (s * r / 2)
  have hq0 : 0 < q := by grind
  have hqi := inv_pos_iff.mpr hq0
  have hqi1 := inv_lt_one hq
  have hp0 : 0 ≤ p := mul_nonneg (Preorder.le_of_lt hq0) (power_nonneg ha 8)
  have hC0 : 0 ≤ C :=
    mul_nonneg (power_nonneg ha 4) (Preorder.le_of_lt (quotient_pos hs (by grind)))
  have hD0 : 0 ≤ D :=
    mul_nonneg (power_nonneg ha 4) (Preorder.le_of_lt (quotient_pos (mul_pos hs hr) (by grind)))
  have ht (n : Nat) (hH : 2 < traceMagnitude q r s n) :
      TraceUnstable q r s a n ↔
        1 + (halfAttenuation a n) ^ 2 < p ^ (2 * n) * (C + D * (q⁻¹) ^ (4 * n)) := by
    rw [traceUnstable_iff ha hH, normalize_trace n hq0]
  obtain ⟨NH, hNH⟩ := trace_gt_two arch hq hr hs
  change Eventually (fun n => 2 < traceMagnitude q r s n ∧
    (TraceUnstable q r s a n ↔ 1 < p ∨ (p = 1 ∧ 4 * r ^ 2 * q < 3)))
  rcases LinearOrder.trichotomy p 1 with hp | hp | hp
  · obtain ⟨N, hN⟩ := eventually_scaled_power_lt arch hp0 hp 2 (by decide) (C + D) 1 (by grind)
    refine ⟨max N NH, fun n hn => ?_⟩
    have hH := hNH n (by omega)
    refine ⟨hH, ?_⟩
    have hlt : (C + D) * p ^ (2 * n) < 1 := hN n (by omega)
    have hX := power_at_most_one (Preorder.le_of_lt hqi) (Preorder.le_of_lt hqi1) (4 * n)
    have hD := mul_le_mul_of_nonneg_left hX hD0
    have hupper := mul_le_mul_of_nonneg_left
      (show C + D * (q⁻¹) ^ (4 * n) ≤ C + D by grind) (power_nonneg hp0 (2 * n))
    have hb := sq_nonneg (a := halfAttenuation a n)
    rw [ht n hH]
    grind
  · have hAi : C ^ 2 * (4 * r ^ 2 * q) = 3 := by
      have hc : (a ^ 4) ^ 2 = a ^ 8 := by grind
      have hh : (s / (2 * r)) * (2 * r) = s := by grind
      calc
        C ^ 2 * (4 * r ^ 2 * q) = ((a ^ 4) ^ 2 * q) * (((s / (2 * r)) * (2 * r)) ^ 2) := by
          dsimp [C]
          grind
        _ = 3 := by rw [hc, hh, pow_two]; grind
    have hne : C ≠ 0 := by
      intro h
      rw [h, pow_two, zero_mul, zero_mul] at hAi
      grind
    have hC : 0 < C := by grind
    have hD : D = C * r ^ 2 := by dsimp [C, D]; grind
    have hc := critical_coefficient hC hAi hq0 hr
    have hcut (n : Nat) (hH : 2 < traceMagnitude q r s n) :
        TraceUnstable q r s a n ↔ 1 < C + (D - q⁻¹) * (q⁻¹) ^ (4 * n) := by
      rw [ht n hH, critical_half_sq hp, hp, one_pow, one_mul]
      grind
    rcases LinearOrder.trichotomy C 1 with hCL | hCE | hCG
    · obtain ⟨N, hN⟩ := eventually_scaled_power_lt arch (Preorder.le_of_lt hqi) hqi1
        4 (by decide) (D - q⁻¹) (1 - C) (by grind)
      refine ⟨max N NH, fun n hn => ?_⟩
      have hH := hNH n (by omega)
      have h := hN n (by omega)
      refine ⟨hH, ?_⟩
      rw [hcut n hH, ← hc]
      grind
    · have hh : 4 * r ^ 2 * q = 3 := by simpa [hCE, one_pow, one_mul] using hAi
      have hsmall : D - q⁻¹ < 0 := by
        have hmul : (D - q⁻¹) * q < 0 * q := by
          rw [hD, hCE, one_mul, zero_mul]
          have hi := Field.inv_mul_cancel (Preorder.ne_of_gt hq0)
          have he : 4 * (r ^ 2 * q) = 3 := by rwa [← mul_assoc]
          grind
        exact (mul_lt_mul_iff_of_pos_right hq0).mp hmul
      refine ⟨NH, fun n hn => ?_⟩
      have hH := hNH n hn
      refine ⟨hH, ?_⟩
      have herr := mul_lt_mul_of_pos_right hsmall (power_pos hqi (4 * n))
      rw [hcut n hH, ← hc]
      grind
    · obtain ⟨N, hN⟩ := eventually_scaled_power_lt arch (Preorder.le_of_lt hqi) hqi1
        4 (by decide) (q⁻¹ - D) (C - 1) (by grind)
      refine ⟨max N NH, fun n hn => ?_⟩
      have hH := hNH n (by omega)
      have h := hN n (by omega)
      refine ⟨hH, ?_⟩
      rw [hcut n hH, ← hc]
      grind
  · have ha0 : 0 < a := by
      rcases PartialOrder.le_iff_lt_or_eq.mp ha with h | h
      · exact h
      · have hz : (0 : K) ^ 8 = 0 := by rw [show (8 : Nat) = 7 + 1 by decide, pow_succ, mul_zero]
        dsimp [p] at hp
        rw [← h, hz, mul_zero] at hp
        grind
    have hC : 0 < C := mul_pos (power_pos ha0 4) (quotient_pos hs (by grind))
    obtain ⟨N, hN⟩ := eventually_power_gt arch hp 2 (by decide) (2 * C⁻¹)
    refine ⟨max N NH, fun n hn => ?_⟩
    have hH := hNH n (by omega)
    have h := (mul_inv_lt_iff_lt_mul 2 (p ^ (2 * n)) hC).mp (hN n (by omega))
    have hD := mul_nonneg hD0 (power_nonneg (Preorder.le_of_lt hqi) (4 * n))
    have hlower := mul_le_mul_of_nonneg_left
      (show C ≤ C + D * (q⁻¹) ^ (4 * n) by grind) (power_nonneg hp0 (2 * n))
    have hb : (halfAttenuation a n) ^ 2 ≤ 1 :=
      power_at_most_one (power_nonneg ha _) (power_at_most_one ha ha1 _) 2
    refine ⟨hH, ?_⟩
    rw [ht n hH]
    grind

theorem traceMagnitude_sq (n : Nat) (hs2 : s * s = 3) :
    (traceMagnitude q r s n) ^ 2 =
      (3 / 4) * (q ^ (2 * n) / r + r / q ^ (2 * n)) ^ 2 := by
  have h (z : K) : (s / (2 * r)) * z + (s * r / 2) / z =
      (s / 2) * (z / r + r / z) := by grind [Field.inv_mul]
  unfold traceMagnitude
  rw [h]
  grind

theorem stable_cycle_gain_le_one (n : Nat) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a ^ (32 * n + 8) ≤ 1 :=
  power_at_most_one ha ha1 _

theorem cycleGain_lower (n : Nat) {lam : K}
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hlam : 1 < lam)
    (hroot : lam + lam⁻¹ = traceMagnitude q r s n) :
    (a ^ 4 * (s / (2 * r)) / 2) ^ 2 * (q * a ^ 8) ^ (4 * n) ≤ cycleGain a n lam := by
  let p := q * a ^ 8
  let C := a ^ 4 * (s / (2 * r))
  let D := a ^ 4 * (s * r / 2)
  let b := halfAttenuation a n
  have hb : 0 ≤ b := power_nonneg ha _
  have hp : 0 ≤ p := mul_nonneg (Preorder.le_of_lt hq) (power_nonneg ha 8)
  have hC : 0 ≤ C :=
    mul_nonneg (power_nonneg ha 4) (Preorder.le_of_lt (quotient_pos hs (by grind)))
  have hD : 0 ≤ D :=
    mul_nonneg (power_nonneg ha 4) (Preorder.le_of_lt (quotient_pos (mul_pos hs hr) (by grind)))
  have hX : 0 ≤ D * (q⁻¹) ^ (4 * n) :=
    mul_nonneg hD (power_nonneg (Preorder.le_of_lt (inv_pos_iff.mpr hq)) _)
  have hlower := mul_le_mul_of_nonneg_left
    (show C ≤ C + D * (q⁻¹) ^ (4 * n) by grind) (power_nonneg hp (2 * n))
  have hupper := mul_le_mul_of_nonneg_left
    (show traceMagnitude q r s n ≤ 2 * lam by have := inv_lt_one hlam; grind) hb
  rw [mul_left_comm b 2 lam] at hupper
  have hnorm := normalize_trace (a := a) (r := r) (s := s) n hq
  change b * traceMagnitude q r s n = p ^ (2 * n) * (C + D * (q⁻¹) ^ (4 * n)) at hnorm
  have hsmall : C / 2 * p ^ (2 * n) ≤ b * lam := by
    have hh : p ^ (2 * n) * C ≤ 2 * (b * lam) := by rw [hnorm] at hupper; grind
    grind
  have hsmall0 : 0 ≤ C / 2 * p ^ (2 * n) := by
    have hi : 0 ≤ (2 : K)⁻¹ := Preorder.le_of_lt (inv_pos_iff.mpr (by grind))
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg hC hi) (power_nonneg hp _)
  have hsq := power_le_power hsmall0 hsmall 2
  rw [mul_pow, ← pow_mul_nat, show (2 * n) * 2 = 4 * n by omega] at hsq
  rw [cycleGain_eq_half_sq]
  exact hsq

theorem gain_threshold (arch : Archimedean K) (sqrt : HasSquareRoots K)
    (hq : 1 < q) (hr : 0 < r) (hs : 0 < s) (hs2 : s * s = 3)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Eventually (fun n =>
      ∃ lam : K, 1 < lam ∧ lam + lam⁻¹ = traceMagnitude q r s n ∧
        (1 < cycleGain a n lam ↔
          1 < q * a ^ 8 ∨ (q * a ^ 8 = 1 ∧ 4 * r ^ 2 * q < 3))) := by
  obtain ⟨N, hN⟩ := trace_threshold arch hq hr hs hs2 ha ha1
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hH, ht⟩ := hN n hn
  obtain ⟨lam, hlam, hroot⟩ := exists_expanding_root sqrt hH
  exact ⟨lam, hlam, hroot, (cycleGain_gt_one_iff_trace ha ha1 hlam hH hroot).trans ht⟩

theorem supercritical_gain (arch : Archimedean K) (sqrt : HasSquareRoots K)
    (hq : 1 < q) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 ≤ a) (hp : 1 < q * a ^ 8) :
    ∃ c : K, 0 < c ∧ Eventually (fun n =>
      ∃ lam : K, 1 < lam ∧ lam + lam⁻¹ = traceMagnitude q r s n ∧
        1 < cycleGain a n lam ∧ c * (q * a ^ 8) ^ (4 * n) ≤ cycleGain a n lam) := by
  let c := (a ^ 4 * (s / (2 * r)) / 2) ^ 2
  have ha0 : 0 < a := by
    rcases PartialOrder.le_iff_lt_or_eq.mp ha with h | h
    · exact h
    · rw [← h, show (8 : Nat) = 7 + 1 by decide, pow_succ, mul_zero, mul_zero] at hp
      grind
  have hc : 0 < c := power_pos
    (quotient_pos (mul_pos (power_pos ha0 4) (quotient_pos hs (by grind))) (by grind)) 2
  obtain ⟨N, hN⟩ := eventually_power_gt arch hp 4 (by decide) c⁻¹
  obtain ⟨NH, hNH⟩ := trace_gt_two arch hq hr hs
  refine ⟨c, hc, max N NH, fun n hn => ?_⟩
  obtain ⟨lam, hlam, hroot⟩ := exists_expanding_root sqrt (hNH n (by omega))
  have h0 : 0 < q := by grind
  have hlow := cycleGain_lower n h0 hr hs ha hlam hroot
  have hgreater : 1 < c * (q * a ^ 8) ^ (4 * n) := by
    have h := mul_lt_mul_of_pos_left (hN n (by omega)) hc
    rwa [Field.mul_inv_cancel (Preorder.ne_of_gt hc)] at h
  exact ⟨lam, hlam, hroot, Std.lt_of_lt_of_le hgreater hlow, hlow⟩

theorem maritime_parameter_bounds (h : Nat)
    (hq : q = 1 + 2 / (4 * (h : K) + 1))
    (hr : r = 1 - 1 / (3 * (4 * (h : K) + 1))) :
    1 < q ∧ 0 < r ∧ 3 < 4 * r ^ 2 * q := by
  let x := 4 * (h : K) + 1
  have hx : 1 ≤ x := by have := natCast_nonneg (R := K) (a := h); dsimp [x]; grind
  have hx0 : 0 < x := by grind
  let t := x⁻¹
  have ht : 0 < t := inv_pos_iff.mpr hx0
  have ht1 : t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hx (Preorder.le_of_lt ht)
    rwa [one_mul, Field.mul_inv_cancel (Preorder.ne_of_gt hx0)] at h
  have hq' : q = 1 + 2 * t := by rw [hq, Field.div_eq_mul_inv]
  have hr' : r = 1 - t / 3 := by
    change r = 1 - x⁻¹ / 3
    change r = 1 - 1 / (3 * x) at hr
    rw [hr]
    grind [Field.inv_mul]
  have ht2 : t * t ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 (Preorder.le_of_lt ht)
  have ht3 : 0 ≤ t * t * t := mul_nonneg (mul_nonneg (by grind) (by grind)) (by grind)
  have he : 4 * r ^ 2 * q =
      4 + (16 / 3) * t - (44 / 9) * (t * t) + (8 / 9) * (t * t * t) := by
    rw [hr', hq']
    grind
  exact ⟨by grind, by grind, by grind⟩

theorem maritime_trace_threshold (arch : Archimedean K) (h : Nat)
    (hq : q = 1 + 2 / (4 * (h : K) + 1))
    (hr : r = 1 - 1 / (3 * (4 * (h : K) + 1)))
    (hs : 0 < s) (hs2 : s * s = 3) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Eventually (fun n => 2 < traceMagnitude q r s n ∧
      (TraceUnstable q r s a n ↔ 1 < q * a ^ 8)) := by
  obtain ⟨hq1, hr0, hqr⟩ := maritime_parameter_bounds h hq hr
  obtain ⟨N, hN⟩ := trace_threshold arch hq1 hr0 hs hs2 ha ha1
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hH, ht⟩ := hN n hn
  exact ⟨hH, ht.trans (by grind)⟩

theorem maritime_gain_threshold (arch : Archimedean K) (sqrt : HasSquareRoots K) (h : Nat)
    (hq : q = 1 + 2 / (4 * (h : K) + 1))
    (hr : r = 1 - 1 / (3 * (4 * (h : K) + 1)))
    (hs : 0 < s) (hs2 : s * s = 3) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Eventually (fun n =>
      ∃ lam : K, 1 < lam ∧ lam + lam⁻¹ = traceMagnitude q r s n ∧
        (1 < cycleGain a n lam ↔ 1 < q * a ^ 8) ∧
        (cycleGain a n lam ≤ 1 ↔ q * a ^ 8 ≤ 1)) := by
  obtain ⟨N, hN⟩ := maritime_trace_threshold arch h hq hr hs hs2 ha ha1
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hH, ht⟩ := hN n hn
  obtain ⟨lam, hlam, hroot⟩ := exists_expanding_root sqrt hH
  have hg := (cycleGain_gt_one_iff_trace ha ha1 hlam hH hroot).trans ht
  exact ⟨lam, hlam, hroot, hg, by grind⟩

end RollSpectrum.WeakThreshold
