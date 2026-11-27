import LeanProofs.Research.RollSpectrum.Proof
import LeanProofs.Research.RollSpectrum.RecoverableObservables

/-!
# Sampled powers and hold covariance of the guarded stiffness schedules

The signals come from the chronological lists `quiet` and `growing`. For
`WeakCells.stiffness h` the samples are the prescribed restoring stiffness
of the roll model.
-/

namespace RollSpectrum.PhysicalSpectrum

open Lean.Grind
open Cells (Cell)
open GuardCells
open Observables

/-- Number of physical cells in each guarded period. -/
def periodCells (k n : Nat) : Nat := 8 * guardedStride k n

theorem quiet_length (k n : Nat) : (quiet k n).length = periodCells k n :=
  guardedRealize_length k n WeakCells.stableWord

theorem growing_length (k n : Nat) : (growing k n).length = periodCells k n :=
  guardedRealize_length k n WeakCells.unstableWord

/-- Assign a value to each physical cell and repeat the list periodically. -/
def cellSignal (word : List Cell) (f : Cell → K) (i : Nat) : K :=
  f (periodicStream .j word i)

/-- Apply the same filter to each cyclic window of the given width. -/
def filteredSignal (word : List Cell) (width : Nat) (f : List Cell → K) : Nat → K :=
  LocalObservers.observerStream word.length (periodicStream .j word) width f

private theorem cellSignal_periodic (word : List Cell) (f : Cell → K) :
    Periodic word.length (cellSignal word f) :=
  fun i => congrArg f (periodicStream_periodic .j word i)

private theorem filteredSignal_periodic (word : List Cell) (width : Nat) (f : List Cell → K) :
    Periodic word.length (filteredSignal word width f) := by
  intro i
  unfold filteredSignal LocalObservers.observerStream LocalObservers.cyclicWindow
    Substitution.cyclicWindow
  apply congrArg f
  apply Substitution.map_range_congr
  intro j _ _
  rw [Nat.add_right_comm i word.length j, Nat.add_mod_right]

section Ring

variable {K : Type u} [CommRing K]

local instance : Std.Associative (α := K) (· + ·) where
  assoc := Semiring.add_assoc

local instance : Std.Commutative (α := K) (· + ·) where
  comm := Semiring.add_comm

local instance : Std.LawfulIdentity (α := K) (· + ·) 0 where
  left_id a := (Semiring.add_comm 0 a).trans (Semiring.add_zero a)
  right_id := Semiring.add_zero

theorem siteSum_eq_sumCells (n : Nat) (f : Nat → K) :
    Substitution.siteSum n f = sumCells n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Substitution.siteSum, sumCells, ih]

/-- The wrapped physical pair sum is the cyclic correlation of a periodic signal. -/
theorem cyclicCorrelation_eq_pairSum {n : Nat} {w : Nat → α} (f : α → K)
    (hp : Periodic n (f ∘ w)) (lag : Nat) :
    cyclicCorrelation n (f ∘ w) lag =
      Substitution.pairSum n w lag (fun a b => f a * f b) := by
  rw [cyclicCorrelation_eq_wrapped hp, Substitution.pairSum, siteSum_eq_sumCells]
  rfl

private theorem physical_pairSum_eq (k n lag : Nat) (weight : Cell → Cell → K) :
    Substitution.pairSum (periodCells k n) (periodicStream .j (quiet k n)) lag weight =
      Substitution.pairSum (periodCells k n) (periodicStream .j (growing k n)) lag weight := by
  rw [show periodicStream .j (quiet k n) = _ from
        funext (guardedRealize_stream k n WeakCells.stableWord),
      show periodicStream .j (growing k n) = _ from
        funext (guardedRealize_stream k n WeakCells.unstableWord)]
  exact Substitution.substitute_pairSum_eq (guardedStride_pos k n) witness_pairCountsEq
    (guardedProfile k n) lag weight

private theorem physical_windowPairSum_eq {k n a b : Nat} (ha : a ≤ 4 * k) (hb : b ≤ 4 * k)
    (lag : Nat) (weight : List Cell → List Cell → K) :
    LocalObservers.windowPairSum (periodCells k n) (periodicStream .j (quiet k n)) a b lag weight =
      LocalObservers.windowPairSum (periodCells k n) (periodicStream .j (growing k n)) a b lag
        weight := by
  rw [show periodicStream .j (quiet k n) = _ from
        funext (guardedRealize_stream k n WeakCells.stableWord),
      show periodicStream .j (growing k n) = _ from
        funext (guardedRealize_stream k n WeakCells.unstableWord)]
  exact LocalObservers.substitute_windowPairSum_eq (guardedStride_pos k n)
    (guardedPrefix_le_stride k n) ha hb witness_pairCountsEq (guardedProfile k n)
    (fun _ hr => guardedProfile_eq_of_lt k n false true hr) lag weight

theorem cellCorrelation_eq (k n : Nat) (f : Cell → K) (lag : Nat) :
    cyclicCorrelation (periodCells k n) (cellSignal (quiet k n) f) lag =
      cyclicCorrelation (periodCells k n) (cellSignal (growing k n) f) lag := by
  have h (word : List Cell) :
      cyclicCorrelation word.length (cellSignal word f) lag =
        Substitution.pairSum word.length (periodicStream .j word) lag (fun a b => f a * f b) :=
    cyclicCorrelation_eq_pairSum f (cellSignal_periodic word f) lag
  rw [← quiet_length k n, h, quiet_length, ← growing_length k n, h, growing_length]
  exact physical_pairSum_eq k n lag _

theorem cellSum_eq (k n : Nat) (f : Cell → K) :
    sumCells (periodCells k n) (cellSignal (quiet k n) f) =
      sumCells (periodCells k n) (cellSignal (growing k n) f) := by
  have h := physical_pairSum_eq k n 0 (fun a _ => f a)
  simp only [Substitution.pairSum, siteSum_eq_sumCells] at h
  exact h

theorem filteredCorrelation_eq {k n width : Nat} (hw : width ≤ 4 * k)
    (f : List Cell → K) (lag : Nat) :
    cyclicCorrelation (periodCells k n) (filteredSignal (quiet k n) width f) lag =
      cyclicCorrelation (periodCells k n) (filteredSignal (growing k n) width f) lag := by
  have h (word : List Cell) :
      cyclicCorrelation word.length (filteredSignal word width f) lag =
        LocalObservers.windowPairSum word.length (periodicStream .j word) width width lag
          (fun a b => f a * f b) :=
    cyclicCorrelation_eq_pairSum f (filteredSignal_periodic word width f) lag
  rw [← quiet_length k n, h, quiet_length, ← growing_length k n, h, growing_length]
  exact physical_windowPairSum_eq hw hw lag _

theorem filteredSum_eq {k n width : Nat} (hw : width ≤ 4 * k) (f : List Cell → K) :
    sumCells (periodCells k n) (filteredSignal (quiet k n) width f) =
      sumCells (periodCells k n) (filteredSignal (growing k n) width f) := by
  have h := physical_windowPairSum_eq (n := n) hw (Nat.zero_le (4 * k)) 0 (fun a _ => f a)
  simp only [LocalObservers.windowPairSum, siteSum_eq_sumCells] at h
  unfold filteredSignal
  rw [quiet_length, growing_length]
  exact h

/-- The guarded schedules have equal sampled DFT power at each pair of reciprocal roots. -/
theorem cellSamplePower_eq (k n : Nat) (f : Cell → K) {z zInv : K}
    (hInv : z * zInv = 1) (hRoot : zInv ^ periodCells k n = 1) :
    samplePower (periodCells k n) (cellSignal (quiet k n) f) z zInv =
      samplePower (periodCells k n) (cellSignal (growing k n) f) z zInv := by
  apply samplePower_eq_of_correlation _ _ (cellCorrelation_eq k n f) hInv hRoot
  · simpa only [quiet_length] using cellSignal_periodic (quiet k n) f
  · simpa only [growing_length] using cellSignal_periodic (growing k n) f

/-- Any common filter of width at most the guard length preserves the matched powers. -/
theorem filteredSamplePower_eq {k n width : Nat} (hw : width ≤ 4 * k)
    (f : List Cell → K) {z zInv : K} (hInv : z * zInv = 1)
    (hRoot : zInv ^ periodCells k n = 1) :
    samplePower (periodCells k n) (filteredSignal (quiet k n) width f) z zInv =
      samplePower (periodCells k n) (filteredSignal (growing k n) width f) z zInv := by
  apply samplePower_eq_of_correlation _ _ (filteredCorrelation_eq hw f) hInv hRoot
  · simpa only [quiet_length] using filteredSignal_periodic (quiet k n) width f
  · simpa only [growing_length] using filteredSignal_periodic (growing k n) width f

end Ring

section Field

variable {K : Type u} [Field K]

/-- The held schedules have equal covariance at every lag `(lag + fraction) * dwell`. -/
theorem cellHoldCovariance_eq (k n : Nat) (f : Cell → K) (dwell : K) (lag : Nat) (fraction : K) :
    holdCovariance (periodCells k n) (cellSignal (quiet k n) f) dwell lag fraction =
      holdCovariance (periodCells k n) (cellSignal (growing k n) f) dwell lag fraction :=
  holdCovariance_eq_of_correlation (cellSum_eq k n f) (cellCorrelation_eq k n f) dwell lag fraction

/-- The same fractional-lag covariance equality holds for the filtered outputs. -/
theorem filteredHoldCovariance_eq {k n width : Nat} (hw : width ≤ 4 * k)
    (f : List Cell → K) (dwell : K) (lag : Nat) (fraction : K) :
    holdCovariance (periodCells k n) (filteredSignal (quiet k n) width f) dwell lag fraction =
      holdCovariance (periodCells k n) (filteredSignal (growing k n) width f) dwell lag fraction :=
  holdCovariance_eq_of_correlation (filteredSum_eq hw f) (filteredCorrelation_eq hw f)
    dwell lag fraction

/-- Specialize the sampled-power and hold-covariance identities to restoring stiffness. -/
theorem stiffness_observables_eq [IsCharP K 0] (h k n : Nat) :
    (∀ z zInv : K, z * zInv = 1 → zInv ^ periodCells k n = 1 →
      samplePower (periodCells k n) (cellSignal (quiet k n) (WeakCells.stiffness h)) z zInv =
        samplePower (periodCells k n) (cellSignal (growing k n) (WeakCells.stiffness h)) z zInv) ∧
    (∀ (dwell : K) (lag : Nat) (fraction : K),
      holdCovariance (periodCells k n) (cellSignal (quiet k n) (WeakCells.stiffness h))
          dwell lag fraction =
        holdCovariance (periodCells k n) (cellSignal (growing k n) (WeakCells.stiffness h))
          dwell lag fraction) :=
  ⟨fun _ _ => cellSamplePower_eq k n (WeakCells.stiffness h),
    cellHoldCovariance_eq k n (WeakCells.stiffness h)⟩

end Field

end RollSpectrum.PhysicalSpectrum
