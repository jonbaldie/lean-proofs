import LeanProofs.Research.CoupledCycleCalibration.Intervals

namespace LeanProofs.Research.CoupledCycleCalibration.SharedRepairs

open LeanProofs.Research.CoupledCycleCalibration
open LeanProofs.Research.CalibrationIntervals (transfer transfer_invariants)

structure Arc (V : Type) where
  tail : V
  head : V
  gain : Int

def Arc.contribution [DecidableEq V] (arc : Arc V) (q : Int) (u : V) : Int :=
  (if arc.head = u then arc.gain * q else 0) - (if arc.tail = u then q else 0)

def netAt [DecidableEq V] (arcs : List E) (arc : E → Arc V) (q : E → Int) (u : V) : Int :=
  (arcs.map fun e => (arc e).contribution (q e) u).sum

theorem shared_path_bridge (residual : V → Nat → Int) (n : V → Nat)
    (length_ge_two : ∀ u, 2 ≤ n u) (net : V → Int) (v : Int) :
    (∀ u, ∃ x, Fits (transfer (residual u) (net u)) (n u) x v) ↔
      ∀ u, sum (residual u) (n u) = 0 ∧ (n u : Int) * v = moment (residual u) (n u) + net u := by
  apply forall_congr'
  intro u
  have h := transfer_invariants (residual u) (net u) (n u) (length_ge_two u)
  rw [fits_iff, h.1, h.2]

def balancedPair (m : Int) : Nat → Int
  | 0 => -m
  | 1 => m
  | _ + 2 => 0

theorem pair_closes_iff (m t v : Int) :
    (∃ x, Fits (transfer (balancedPair m) t) 2 x v) ↔ 2 * v = m + t := by
  simp [fits_iff, sum, moment, balancedPair, transfer]
  omega

theorem zero_slope_of_bounds (d v : Int) (hd : 0 < d)
    (lo : -d ≤ 2 * (d * v)) (hi : 2 * (d * v) ≤ d) : v = 0 := by
  rcases Int.lt_trichotomy v 0 with hv | hv | hv
  · have h := Int.mul_le_mul_of_nonneg_left (c := d) (b := -1) (by omega : v ≤ -1) (by omega)
    simp at h
    omega
  · exact hv
  · have h := Int.mul_le_mul_of_nonneg_left (c := d) (a := 1) (by omega : 1 ≤ v) (by omega)
    simp at h
    omega

theorem binary_gain_two_balance (a b c : Int)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (balance : 2 * a = b + c) : a = b ∧ a = c := by omega

end LeanProofs.Research.CoupledCycleCalibration.SharedRepairs
