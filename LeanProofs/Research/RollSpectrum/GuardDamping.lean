import LeanProofs.Research.RollSpectrum.Damping
import LeanProofs.Research.RollSpectrum.GuardCells
import LeanProofs.Research.RollSpectrum.WeakCells
import LeanProofs.Research.RollSpectrum.WeakThreshold

namespace RollSpectrum.GuardDamping

open Cells (Cell Mat)
open GuardCells (guardedRealize)
open WeakCells (q r stableWord unstableWord)
open Lean.Grind Std
open Lean.Grind.Semiring Lean.Grind.CommSemiring
open Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered

attribute [local instance] Semiring.natCast

variable {K : Type u} [Field K]

def periodLength (k n : Nat) : Nat := 32 * k + 32 * n + 8

/-- Damping is applied to each cell of the full guarded physical period. -/
def transfer (h : Nat) (s g a : K) (k n : Nat) (word : List Bool) : Mat K :=
  Cells.monodromy (fun cell => Damping.damp g a (WeakCells.cellMatrix (q h) (r h) s cell))
    (guardedRealize k n word)

def gain (a : K) (k n : Nat) (lam : K) : K :=
  a ^ periodLength k n * lam ^ 2

private theorem gain_eq (a : K) (k n : Nat) (lam : K) :
    gain a k n lam = a ^ (32 * k) * WeakThreshold.cycleGain a n lam := by
  simp only [gain, periodLength, WeakThreshold.cycleGain, pow_add, mul_assoc]

private theorem run_eq_monodromy (f : Cell → Mat K) (word : List Cell) :
    Damping.run f word = Cells.monodromy f word := by
  induction word with
  | nil => rfl
  | cons cell word ih => rw [Damping.run, Cells.monodromy_cons, ih]

private theorem transfer_eq (h : Nat) (s g a : K) (k n : Nat) (word : List Bool)
    (hw : word.length = 8) :
    transfer h s g a k n word =
      Damping.damp g (a ^ periodLength k n)
        (WeakCells.transfer (q h) (r h) s (Cells.realize n word)) := by
  let f := WeakCells.cellMatrix (q h) (r h) s
  change Cells.monodromy (fun cell => Damping.damp g a (f cell)) (guardedRealize k n word) = _
  rw [← run_eq_monodromy, Damping.run_damped, run_eq_monodromy,
    GuardCells.monodromy_guardedRealize f Cells.J_pow_four,
    GuardCells.guardedRealize_length, hw]
  congr 2
  simp only [periodLength, GuardCells.guardedStride]
  omega

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- At every multiple of three periods, the stable schedule scales the full state. -/
theorem stable_every_three (h k n : Nat) {s : K} (hs2 : s * s = 3) (g a : K)
    (j : Nat) (v : K × K) :
    ((transfer h s g a k n stableWord).pow (3 * j)).act v =
      Mat.scale ((a ^ periodLength k n) ^ (3 * j)) v := by
  obtain ⟨hr, _, hq⟩ := WeakCells.ratio_order (K := K) h
  have hc := WeakCells.stable_cube (show (q h : K) ≠ 0 by grind)
    (Preorder.ne_of_gt hr) hs2 n
  rw [transfer_eq h s g a k n stableWord rfl]
  exact Damping.periodic_attenuation g (a ^ periodLength k n)
    (by rw [Mat.pow_mul, hc, Mat.one_pow]) v

private theorem unstable_mode (h k n : Nat) {s lam : K} (hs2 : s * s = 3) (g a : K)
    (hlam : 1 < lam) (hroot : lam + lam⁻¹ = WeakThreshold.traceMagnitude (q h) (r h) s n) :
    ∃ v : K × K, v ≠ (0, 0) ∧ ∀ j : Nat,
      ((transfer h s g a k n unstableWord).pow j).act v = Mat.scale ((-(gain a k n lam)) ^ j) v := by
  obtain ⟨hr, _, hq⟩ := WeakCells.ratio_order (K := K) h
  have hq0 : (q h : K) ≠ 0 := by grind
  have hr0 := Preorder.ne_of_gt hr
  let M := WeakCells.transfer (q h) (r h) s (Cells.realize n unstableWord)
  let H := WeakThreshold.traceMagnitude (q h) (r h) s n
  have ht : M.trace = 2 - H ^ 2 := by
    rw [show M.trace = _ from WeakCells.unstable_trace hq0 hr0 hs2 n,
      WeakThreshold.traceMagnitude_sq n hs2]
  have hd : M.det = 1 := WeakCells.unstable_det hq0 hr0 hs2 n
  have hi := Field.mul_inv_cancel (show lam ≠ 0 by grind)
  have hlin : lam * H - lam ^ 2 - 1 = 0 := by
    change lam + lam⁻¹ = H at hroot
    grind
  have he : (-(lam ^ 2) : K) ^ 2 - M.trace * (-(lam ^ 2)) + M.det = 0 := by
    rw [ht, hd]
    calc
      _ = (lam * H - lam ^ 2 - 1) * (-(lam * H) - lam ^ 2 - 1) := by grind
      _ = 0 := by rw [hlin, zero_mul]
  obtain ⟨v, hv, hm⟩ := Damping.has_mode he
  refine ⟨(Damping.shear (-g)).act v, Damping.shear_preserves_nonzero g hv, fun j => ?_⟩
  rw [transfer_eq h s g a k n unstableWord rfl]
  apply Mat.act_pow_of_eigen
  simpa only [gain, Ring.mul_neg] using Damping.eigen_damped g (a ^ periodLength k n) _ hm

private theorem attenuation_bounds {a : K} (ha : 0 ≤ a) (ha1 : a ≤ 1) (m : Nat) :
    0 ≤ a ^ m ∧ a ^ m ≤ 1 :=
  ⟨Cells.scalar_pow_nonneg ha m, by simpa only [one_pow] using Cells.scalar_pow_le_pow ha ha1 m⟩

private theorem guarded_gain_threshold (arch : WeakThreshold.Archimedean K)
    (sqrt : WeakThreshold.HasSquareRoots K) (h k : Nat) {s a : K}
    (hs : 0 < s) (hs2 : s * s = 3) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ c : K, 0 < c ∧ WeakThreshold.Eventually (fun n =>
      ∃ lam : K, 1 < lam ∧ lam + lam⁻¹ = WeakThreshold.traceMagnitude (q h) (r h) s n ∧
        0 ≤ gain a k n lam ∧ (1 < gain a k n lam ↔ 1 < q h * a ^ 8) ∧
        c * (q h * a ^ 8) ^ (4 * n) ≤ gain a k n lam) := by
  obtain ⟨hr, _, hq⟩ := WeakCells.ratio_order (K := K) h
  obtain ⟨N, hN⟩ := WeakThreshold.maritime_gain_threshold arch sqrt h
    (q := q h) (r := r h) rfl rfl hs hs2 ha ha1
  let p := q h * a ^ 8
  have hq0 : 0 < (q h : K) := by grind
  by_cases haz : a = 0
  · have hp0 : p = 0 := by
      dsimp [p]
      rw [haz, show (8 : Nat) = 7 + 1 by decide, pow_succ, mul_zero, mul_zero]
    refine ⟨1, zero_lt_one, max N 1, fun n hn => ?_⟩
    obtain ⟨lam, hlam, hroot, _, _⟩ := hN n (by omega)
    have hg0 : gain a k n lam = 0 := by
      unfold gain periodLength
      rw [haz, show (8 : Nat) = 7 + 1 by decide, ← Nat.add_assoc, pow_succ, mul_zero, zero_mul]
    have hlow : (1 : K) * p ^ (4 * n) ≤ gain a k n lam := by
      rw [hg0, hp0, show 4 * n = (4 * n - 1) + 1 by omega, pow_succ, mul_zero, mul_zero]
      exact Std.le_refl _
    exact ⟨lam, hlam, hroot, by grind, by grind, hlow⟩
  have ha0 : 0 < a := by grind
  let c := a ^ (32 * k) * (a ^ 4 * (s / (2 * r h)) / 2) ^ 2
  have hc : 0 < c := by
    have hpow (m : Nat) : 0 < a ^ m := by
      have hne : a ^ m ≠ 0 := fun hz => (Preorder.ne_of_gt ha0) (Field.of_pow_eq_zero a m hz)
      have hn := (attenuation_bounds ha ha1 m).1
      grind
    have hden : 0 < 2 * (r h : K) := mul_pos (by grind) hr
    have hsdiv : 0 < s / (2 * (r h : K)) := by
      rw [Field.div_eq_mul_inv]
      exact mul_pos hs (inv_pos_iff.mpr hden)
    have hcoef : 0 < a ^ 4 * (s / (2 * r h)) / 2 := by
      rw [Field.div_eq_mul_inv (a ^ 4 * _)]
      exact mul_pos (mul_pos (hpow 4) hsdiv) (inv_pos_iff.mpr (by grind))
    exact mul_pos (hpow _) (sq_pos (Preorder.ne_of_gt hcoef))
  have hbase (n : Nat) (hn : N ≤ n) :
      ∃ lam : K, 1 < lam ∧ lam + lam⁻¹ = WeakThreshold.traceMagnitude (q h) (r h) s n ∧
        (WeakThreshold.cycleGain a n lam ≤ 1 ↔ p ≤ 1) ∧
        0 ≤ gain a k n lam ∧ c * p ^ (4 * n) ≤ gain a k n lam := by
    obtain ⟨lam, hlam, hroot, _, hcut⟩ := hN n hn
    have hguard := (attenuation_bounds ha ha1 (32 * k)).1
    have hlow := WeakThreshold.cycleGain_lower n hq0 hr hs ha hlam hroot
    refine ⟨lam, hlam, hroot, hcut, mul_nonneg (attenuation_bounds ha ha1 _).1 sq_nonneg, ?_⟩
    rw [gain_eq, show c * p ^ (4 * n) =
      a ^ (32 * k) * ((a ^ 4 * (s / (2 * r h)) / 2) ^ 2 * p ^ (4 * n)) from mul_assoc ..]
    exact mul_le_mul_of_nonneg_left hlow hguard
  refine ⟨c, hc, ?_⟩
  by_cases hp : 1 < p
  · obtain ⟨N', hN'⟩ := WeakThreshold.eventually_power_gt arch hp 4 (by decide) c⁻¹
    refine ⟨max N N', fun n hn => ?_⟩
    obtain ⟨lam, hlam, hroot, _, hnonneg, hlow⟩ := hbase n (by omega)
    have hg := mul_lt_mul_of_pos_left (hN' n (by omega)) hc
    rw [Field.mul_inv_cancel (Preorder.ne_of_gt hc)] at hg
    exact ⟨lam, hlam, hroot, hnonneg, iff_of_true (Std.lt_of_lt_of_le hg hlow) hp, hlow⟩
  · have hp1 : p ≤ 1 := by grind
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨lam, hlam, hroot, hcut, hnonneg, hlow⟩ := hbase n hn
    have hguard := attenuation_bounds ha ha1 (32 * k)
    have hg : gain a k n lam ≤ 1 := by
      rw [gain_eq]
      exact Std.le_trans (mul_le_mul_of_nonneg_left (hcut.mpr hp1) hguard.1)
        (by simpa only [mul_one] using hguard.2)
    exact ⟨lam, hlam, hroot, hnonneg, by grind, hlow⟩

/-- For each fixed guard and physical frequency parameter, the two guarded schedules
    have the eventual cutoff `q h * a ^ 8 = 1`. The positive coefficient is uniform in `n`. -/
theorem sharp_threshold (arch : WeakThreshold.Archimedean K)
    (sqrt : WeakThreshold.HasSquareRoots K) (h k : Nat) {s g a : K}
    (hs : 0 < s) (hs2 : s * s = 3) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ c : K, 0 < c ∧ WeakThreshold.Eventually (fun n =>
      (∀ (j : Nat) (v : K × K), ((transfer h s g a k n stableWord).pow (3 * j)).act v =
        Mat.scale ((a ^ periodLength k n) ^ (3 * j)) v) ∧
      ∃ lam : K, 1 < lam ∧ lam + lam⁻¹ = WeakThreshold.traceMagnitude (q h) (r h) s n ∧
        0 ≤ gain a k n lam ∧ (1 < gain a k n lam ↔ 1 < q h * a ^ 8) ∧
        c * (q h * a ^ 8) ^ (4 * n) ≤ gain a k n lam ∧
        ∃ v : K × K, v ≠ (0, 0) ∧ ∀ j : Nat,
          ((transfer h s g a k n unstableWord).pow j).act v =
            Mat.scale ((-(gain a k n lam)) ^ j) v) := by
  obtain ⟨c, hc, N, hN⟩ := guarded_gain_threshold arch sqrt h k hs hs2 ha ha1
  refine ⟨c, hc, N, fun n hn => ⟨stable_every_three h k n hs2 g a, ?_⟩⟩
  obtain ⟨lam, hlam, hroot, hnonneg, hcut, hlow⟩ := hN n hn
  exact ⟨lam, hlam, hroot, hnonneg, hcut, hlow, unstable_mode h k n hs2 g a hlam hroot⟩

end RollSpectrum.GuardDamping
