import LeanProofs.Research.CoupledCycleCalibration.SharedRepairs

namespace LeanProofs.Research.CoupledCycleCalibration.Precision

open LeanProofs.Research.CoupledCycleCalibration
open LeanProofs.Research.CalibrationIntervals (transfer)
open LeanProofs.Research.CoupledCycleCalibration.SharedRepairs (balancedPair pair_closes_iff zero_slope_of_bounds)

inductive Vertex (k : Nat) where
  | source
  | relay (i : Fin k)
  | join
  | sink (side : Bool)

structure Repair (k : Nat) where
  bypass : Int
  chain : Fin (k + 1) → Int
  discharge : Bool → Int

def Repair.Within (q : Repair k) (d : Int) : Prop :=
  (0 ≤ q.bypass ∧ q.bypass ≤ d) ∧
  (∀ i, 0 ≤ q.chain i ∧ q.chain i ≤ d) ∧
  (∀ b, 0 ≤ q.discharge b ∧ q.discharge b ≤ d)

def Repair.net (q : Repair k) : Vertex k → Int
  | .source => -q.bypass - q.chain 0
  | .relay i => 2 * q.chain i.castSucc - q.chain i.succ
  | .join => q.bypass + 2 * q.chain (Fin.last k) - q.discharge false - q.discharge true
  | .sink b => q.discharge b

def baseMoment {k : Nat} : Vertex k → Int
  | .source => 1
  | .relay _ | .join => 0
  | .sink _ => -1

def Repair.Closes (q : Repair k) (d v : Int) : Prop :=
  ∀ u : Vertex k, ∃ x, Fits (transfer (balancedPair (d * baseMoment u)) (q.net u)) 2 x (d * v)

theorem Repair.closes_iff (q : Repair k) (d v : Int) :
    q.Closes d v ↔ ∀ u, 2 * (d * v) = d * baseMoment u + q.net u := by
  simp only [Repair.Closes, pair_closes_iff]

def denominator (k : Nat) : Int := 2 ^ (k + 1) - 1

private theorem pow_two_pos (i : Nat) : 0 < (2 : Int) ^ i := by
  induction i with
  | zero => decide
  | succ i ih => rw [Int.pow_succ]; omega

private theorem pow_two_mono (i k : Nat) (hik : i ≤ k) : (2 : Int) ^ i ≤ 2 ^ k := by
  induction k with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with h | h
    · subst i; exact Int.le_refl _
    · have hlo := ih (by omega)
      have hp := pow_two_pos k
      rw [Int.pow_succ]
      omega

private theorem pow_le_denominator (k : Nat) (i : Fin (k + 1)) :
    (2 : Int) ^ i.val ≤ denominator k := by
  have h := pow_two_mono i.val k (by have := i.isLt; omega)
  have hp := pow_two_pos k
  unfold denominator
  rw [Int.pow_succ]
  omega

private theorem eq_chain_pow (q : Repair k)
    (step : ∀ i : Fin k, q.chain i.succ = 2 * q.chain i.castSucc) (i : Fin (k + 1)) :
    q.chain i = (2 : Int) ^ i.val * q.chain 0 := by
  have aux : ∀ j (hj : j < k + 1), q.chain ⟨j, hj⟩ = (2 : Int) ^ j * q.chain 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h := step ⟨j, by omega⟩
      have h' := ih (by omega)
      change q.chain ⟨j + 1, hj⟩ = 2 * q.chain ⟨j, by omega⟩ at h
      rw [h, h', Int.pow_succ]
      grind
  exact aux i.val i.isLt

private theorem denominator_pos (k : Nat) : 0 < denominator k := by
  have := pow_le_denominator k (0 : Fin (k + 1))
  change 1 ≤ denominator k at this
  omega

theorem coordinates_of_closure (q : Repair k) (hd : 0 < d)
    (hq : q.Within d) (hc : q.Closes d v) :
    v = 0 ∧ denominator k * q.chain 0 = d ∧
      q.bypass = d - q.chain 0 ∧
      (∀ i, q.chain i = (2 : Int) ^ i.val * q.chain 0) ∧
      (∀ b, q.discharge b = d) := by
  have h := (q.closes_iff d v).mp hc
  have hs := h .source
  have ht := h (.sink false)
  simp only [baseMoment, Repair.net, Int.mul_one, Int.mul_neg] at hs ht
  have vv : v = 0 := by
    have hlo := (hq.2.2 false).1
    have hb := hq.1.1
    have ha := (hq.2.1 0).1
    exact zero_slope_of_bounds d v hd (by omega) (by omega)
  subst v
  simp only [Int.mul_zero] at h
  have source := h .source
  simp [baseMoment, Repair.net] at source
  have sinks (b : Bool) : q.discharge b = d := by
    have tmp := h (.sink b)
    simp [baseMoment, Repair.net] at tmp
    omega
  have chain := eq_chain_pow q (fun i => by
    have tmp := h (.relay i)
    simp [baseMoment, Repair.net] at tmp
    omega)
  have join := h .join
  simp only [baseMoment, Repair.net, Int.mul_zero, Int.zero_add, sinks] at join
  rw [chain (Fin.last k)] at join
  simp only [Fin.val_last] at join
  refine ⟨rfl, ?_, by omega, chain, sinks⟩
  unfold denominator
  rw [Int.pow_succ]
  grind

theorem precision_spectrum (k : Nat) (d : Int) (hd : 0 < d) :
    (∃ v : Int, ∃ q : Repair k, q.Within d ∧ q.Closes d v) ↔ denominator k ∣ d := by
  constructor
  · rintro ⟨v, q, hq, hc⟩
    exact ⟨q.chain 0, (coordinates_of_closure q hd hq hc).2.1.symm⟩
  · rintro ⟨a, ha⟩
    have ht := denominator_pos k
    have ha0 : 0 ≤ a := by
      by_cases h : a < 0
      · have hneg := Int.mul_neg_of_pos_of_neg ht h
        omega
      · omega
    have hcap (i : Fin (k + 1)) :
        0 ≤ (2 : Int) ^ i.val * a ∧ (2 : Int) ^ i.val * a ≤ d := by
      refine ⟨Int.mul_nonneg (Int.le_of_lt (pow_two_pos _)) ha0, ?_⟩
      rw [ha]
      exact Int.mul_le_mul_of_nonneg_right (pow_le_denominator k i) ha0
    have ha1 : a ≤ d := by simpa using (hcap 0).2
    let q : Repair k := ⟨d - a, fun i => 2 ^ i.val * a, fun _ => d⟩
    refine ⟨0, q, ⟨⟨by dsimp [q]; omega, by dsimp [q]; omega⟩,
      hcap, fun _ => ⟨Int.le_of_lt hd, Int.le_refl _⟩⟩, (q.closes_iff d 0).mpr ?_⟩
    intro u
    cases u with
    | source => simp [q, baseMoment, Repair.net]; omega
    | relay i =>
      simp only [q, baseMoment, Repair.net, Fin.val_castSucc, Fin.val_succ, Int.pow_succ]
      grind
    | join =>
      simp only [q, baseMoment, Repair.net, Fin.val_last, Int.mul_zero, Int.zero_add]
      unfold denominator at ha
      rw [Int.pow_succ] at ha
      grind
    | sink b => simp [q, baseMoment, Repair.net]; omega

end LeanProofs.Research.CoupledCycleCalibration.Precision
