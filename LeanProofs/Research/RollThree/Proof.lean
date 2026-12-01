import LeanProofs.Research.RollThree.counts
import LeanProofs.Research.RollThree.windows
import LeanProofs.Research.RollThree.dynamics
import LeanProofs.Research.RollThree.gain
import LeanProofs.Research.RollThree.Markers

namespace RollThree

open RollSpectrum Lean.Grind Std
open RollSpectrum.Cells (Cell Mat)
attribute [local instance] Semiring.natCast

/-- Equality of counts, not equality of phase-aligned readings. All three
    starts may overlap or coincide; the two independent lags are unrestricted. -/
def SameThreeWindows (k : Nat) (u v : List Cell) : Prop :=
  u.length = v.length ∧ ∀ i j l : Nat, i ≤ k → j ≤ k → l ≤ k → ∀ a b : Nat,
    ∀ p : List Cell → List Cell → List Cell → Bool,
    windowTripleCount u.length (GuardCells.periodicStream .j u) i j l a b p =
      windowTripleCount v.length (GuardCells.periodicStream .j v) i j l a b p

theorem observation_order (k n : Nat) :
    SameThreeWindows k (quietCells k n) (growingCells k n) ∧
    Markers.measurement k n quietBits [0,1,2,3] = 0 ∧
    Markers.measurement k n growingBits [0,1,2,3] = 1 := by
  have hg := GuardCells.memory_le_guardedPrefix k
  refine ⟨⟨(physical_lengths k n).1.trans (physical_lengths k n).2.symm, ?_⟩, ?_, ?_⟩
  · intro i j l hi hj hl a b p
    exact guardedRealize_windowTripleCount_eq (u := quietBits) (v := growingBits) rfl
      seeds_tripleCounts_eq k n (Nat.le_trans hi hg) (Nat.le_trans hj hg) (Nat.le_trans hl hg) a b p
  · rw [Markers.four_readout]; decide
  · rw [Markers.four_readout]; decide

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Fix the three stiffnesses *before* the memory bound. There is no minimum
    pumping stride for expansion, and for k<n the rate counts the whole guard. -/
theorem three_window_instability (arch : WeakThreshold.Archimedean K)
    (roots : WeakThreshold.HasSquareRoots K) (ε : K) (hε : 0 < ε) :
    ∃ (h : Nat) (s : K), 0 < s ∧ s*s = 3 ∧ (1 : K) < WeakCells.q h ∧
      WeakCells.stiffness (K := K) h .c / WeakCells.stiffness h .r ≤ 1+ε ∧
      ∀ k n : Nat, SameThreeWindows k (quietCells k n) (growingCells k n) ∧
        periodMap h s (quietCells k n) = Mat.one ∧
        ∃ G : K, Gain.ExpandingMode (periodMap h s (growingCells k n)) G ∧
          (WeakCells.q h : K)^(2*n)/WeakCells.r h < G ∧
          G < ((WeakCells.q h : K)^(2*n)/WeakCells.r h)^2 ∧
          (k < n → (WeakCells.q h : K)^(growingCells k n).length ≤ G^96) := by
  obtain ⟨h, hh⟩ := WeakCells.exists_weak_contrast
    (fun x => (arch x).imp (fun _ hx => Preorder.le_of_lt hx)) ε hε
  obtain ⟨s, hs, hs2⟩ := roots 3 (by grind)
  have hs' : s*s = 3 := by grind
  obtain ⟨hr, hr1, hq⟩ := WeakCells.ratio_order (K := K) h
  let q : K := WeakCells.q h
  let r : K := WeakCells.r h
  have hq0 : (WeakCells.q h : K) ≠ 0 := by grind
  have hr0 := Preorder.ne_of_gt hr
  refine ⟨h, s, by grind, hs', hq, hh h (Nat.le_refl h), fun k n => ?_⟩
  have det := growing_det hq0 hr0 hs' k n
  have tr := (growing_trace_polynomial hq0 hr0 hs' k n).trans
    (Gain.periodTrace_eq_magnitude s q r n).symm
  obtain ⟨G, mode, lo, hi⟩ := Gain.stride_mode roots n (Preorder.le_of_lt hq) hr hr1 hs' det tr
  refine ⟨(observation_order k n).1, quiet_product hq0 hr0 hs' k n, G, mode, lo, hi, fun hkn => ?_⟩
  have hp := Cells.scalar_pow_nonneg (show (0 : K) ≤ WeakCells.q h by grind) (2*n)
  have lower : q^(2*n) ≤ G := by
    apply Std.le_trans _ (Preorder.le_of_lt lo)
    rw [Field.div_eq_mul_inv]
    apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hr).mpr
    have := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt hr1) hp
    grind
  calc
    q^(growingCells k n).length ≤ q^(2*n*96) := by
      apply Cells.scalar_pow_mono_exponent (Preorder.le_of_lt hq)
      rw [(physical_lengths k n).2, GuardCells.guardedStride]; omega
    _ = (q^(2*n))^96 := Cells.scalar_pow_mul ..
    _ ≤ G^96 := Cells.scalar_pow_le_pow hp lower 96

end RollThree
