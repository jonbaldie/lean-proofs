import LeanProofs.Research.RollSpectrum.Proof

namespace RollSpectrum

open Lean.Grind Std Cells GuardCells

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

attribute [local instance] Semiring.natCast

/-- Arbitrarily weak stiffness contrast admits one physical parameter and one stride
    threshold for every observer length. The gain is for the full guarded period.
    The quiet map has determinant one, trace minus one, and order three. -/
theorem weak_contrast_normalized_rate (arch : WeakThreshold.Archimedean K)
    (sqrt : WeakThreshold.HasSquareRoots K) (ε : K) (hε : 0 < ε) :
    ∃ (h : Nat) (s : K), 0 < s ∧ s * s = 3 ∧ (1 : K) < WeakCells.q h ∧
      WeakCells.stiffness (K := K) h .c / WeakCells.stiffness h .r ≤ 1 + ε ∧
      ∃ N : Nat, ∀ k n : Nat, N ≤ n → k + 1 ≤ n →
        SameTwoWindowData k (quiet k n) (growing k n) ∧
        (growing k n).length = 32 * k + 32 * n + 8 ∧
        (periodMap h s (quiet k n)).det = 1 ∧
        (periodMap h s (quiet k n)).trace = -1 ∧
        (periodMap h s (quiet k n)).pow 3 = Mat.one ∧
        periodMap h s (quiet k n) ≠ Mat.one ∧
        ∃ gain : K, 1 < gain ∧ (WeakCells.q h : K) ^ (growing k n).length ≤ gain ^ 36 ∧
          ∃ v : K × K, v ≠ (0, 0) ∧ ∀ j : Nat,
            ((periodMap h s (growing k n)).pow j).act v = Mat.scale ((-gain) ^ j) v := by
  have cofinal (x : K) : ∃ h : Nat, x ≤ (h : K) := by
    obtain ⟨h, hh⟩ := arch x
    exact ⟨h, Preorder.le_of_lt hh⟩
  obtain ⟨h, contrast⟩ := WeakCells.exists_weak_contrast cofinal ε hε
  obtain ⟨s, hs0, hs_sq⟩ := sqrt 3 (by grind)
  have hs2 : s * s = 3 := by
    simpa only [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using hs_sq
  have hs : 0 < s := by grind
  let q : K := WeakCells.q h
  obtain ⟨hr, _, hq⟩ := WeakCells.ratio_order (K := K) h
  have hq0 : q ≠ 0 := by change WeakCells.q h ≠ (0 : K); grind
  obtain ⟨c, hc, N₁, hN₁⟩ := hidden_instability arch sqrt hs hs2 h
  obtain ⟨N₂, hN₂⟩ := WeakThreshold.eventually_power_gt arch hq 2 (by decide) c⁻¹
  refine ⟨h, s, hs, hs2, hq, contrast h (Nat.le_refl h), max N₁ N₂, ?_⟩
  intro k n hn hkn
  obtain ⟨hdata, hcube, gain, hgain, hbound, v, hv, hmode⟩ := hN₁ n (by omega) k
  have hlength : (growing k n).length = 32 * k + 32 * n + 8 := by
    change (guardedRealize k n WeakCells.unstableWord).length = _
    rw [guardedRealize_length, show WeakCells.unstableWord.length = 8 from rfl, guardedStride]
    omega
  have hguard : periodMap h s (quiet k n) =
      WeakCells.transfer q (WeakCells.r h) s (realize n WeakCells.stableWord) :=
    monodromy_guardedRealize _ Cells.J_pow_four k n WeakCells.stableWord
  have hdet : (periodMap h s (quiet k n)).det = 1 := by
    rw [hguard, WeakCells.stable_transfer hq0 (Preorder.ne_of_gt hr) hs2, Mat.det_neg]
    exact WeakCells.V_det hq0 (Preorder.ne_of_gt hr) hs2 n
  have htrace : (periodMap h s (quiet k n)).trace = -1 := by
    rw [hguard, WeakCells.stable_trace hq0 (Preorder.ne_of_gt hr) hs2]
  have hne : periodMap h s (quiet k n) ≠ Mat.one := by
    intro heq
    rw [heq, Mat.trace, Mat.one] at htrace
    grind
  have hperiod : (growing k n).length ≤ 72 * n := by rw [hlength]; omega
  have hq_nonneg : 0 ≤ q := by change 0 ≤ (WeakCells.q h : K); grind
  have hpower_nonneg := scalar_pow_nonneg hq_nonneg (2 * n)
  have hscaled : (1 : K) ≤ q ^ (2 * n) * c := by
    apply Preorder.le_of_lt ((Field.IsOrdered.mul_inv_lt_iff_lt_mul 1 _ hc).mp ?_)
    simpa only [Semiring.one_mul] using hN₂ n (by omega)
  have hlower : q ^ (2 * n) ≤ gain := by
    calc
      q ^ (2 * n) = 1 * q ^ (2 * n) := (Semiring.one_mul _).symm
      _ ≤ (q ^ (2 * n) * c) * q ^ (2 * n) :=
        OrderedRing.mul_le_mul_of_nonneg_right hscaled hpower_nonneg
      _ = c * q ^ (4 * n) := by
        rw [CommSemiring.mul_comm (q ^ (2 * n)) c, Semiring.mul_assoc, ← Semiring.pow_add]
        congr 2 <;> omega
      _ ≤ gain := hbound
  refine ⟨hdata, hlength, hdet, htrace, hcube, hne, gain, hgain, ?_, v, hv, hmode⟩
  change q ^ (growing k n).length ≤ gain ^ 36
  calc
    q ^ (growing k n).length ≤ q ^ (72 * n) :=
      scalar_pow_mono_exponent (Preorder.le_of_lt hq) hperiod
    _ = (q ^ (2 * n)) ^ 36 := by
      rw [show 72 * n = (2 * n) * 36 by omega, scalar_pow_mul]
    _ ≤ gain ^ 36 := scalar_pow_le_pow hpower_nonneg hlower 36

end RollSpectrum
