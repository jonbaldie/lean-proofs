import Lean

namespace RollSpectrum.Observables

open Lean.Grind

attribute [local instance] Semiring.natCast

variable {K : Type u} [CommRing K]

def sumCells (n : Nat) (f : Nat → K) : K :=
  match n with
  | 0 => 0
  | m + 1 => sumCells m f + f m

private theorem sum_congr {n : Nat} {f g : Nat → K} (h : ∀ i < n, f i = g i) :
    sumCells n f = sumCells n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumCells, sumCells, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sum_add (n : Nat) (f g : Nat → K) :
    sumCells n (fun i => f i + g i) = sumCells n f + sumCells n g := by
  induction n with
  | zero => simp only [sumCells, Semiring.add_zero]
  | succ n ih => simp only [sumCells, ih]; grind

private theorem mul_sum (n : Nat) (a : K) (f : Nat → K) :
    a * sumCells n f = sumCells n (fun i => a * f i) := by
  induction n with
  | zero => simp only [sumCells, Semiring.mul_zero]
  | succ n ih => rw [sumCells, sumCells, Semiring.left_distrib, ih]

private theorem sum_mul (n : Nat) (f : Nat → K) (a : K) :
    sumCells n f * a = sumCells n (fun i => f i * a) := by
  simpa only [CommSemiring.mul_comm] using mul_sum n a f

private theorem sum_append (m n : Nat) (f : Nat → K) :
    sumCells (m + n) f = sumCells m f + sumCells n (fun i => f (m + i)) := by
  induction n with
  | zero => simp only [sumCells, Semiring.add_zero]
  | succ n ih => rw [Nat.add_succ, sumCells, ih, sumCells, Semiring.add_assoc]

private theorem sum_swap (n m : Nat) (f : Nat → Nat → K) :
    sumCells n (fun i => sumCells m (f i)) = sumCells m (fun j => sumCells n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumCells]
    induction m with
    | zero => rfl
    | succ m ih => simp only [sumCells, ← ih, Semiring.add_zero]
  | succ n ih => simp only [sumCells, ih, sum_add]

def Periodic (n : Nat) (x : Nat → K) : Prop :=
  ∀ i, x (i + n) = x i

private theorem sum_rotate {n : Nat} {f : Nat → K} (hf : Periodic n f) (i : Nat) :
    sumCells n (fun j => f (i + j)) = sumCells n f := by
  have cut := sum_append i n f
  have wrap := sum_append n i f
  rw [Nat.add_comm n i] at wrap
  have h : sumCells i (fun j => f (n + j)) = sumCells i f :=
    sum_congr fun j _ => by rw [Nat.add_comm, hf]
  rw [h, cut] at wrap
  grind

omit [CommRing K] in
private theorem periodic_at_mod {n : Nat} {x : Nat → K} (hx : Periodic n x)
    (i : Nat) : x (i % n) = x i := by
  have multiple (j k : Nat) : x (j + n * k) = x j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hx, ih]
  simpa only [Nat.mod_add_div] using (multiple (i % n) (i / n)).symm

def cyclicCorrelation (n : Nat) (x : Nat → K) (lag : Nat) : K :=
  sumCells n (fun i => x i * x (i + lag))

theorem cyclicCorrelation_eq_wrapped {n : Nat} {x : Nat → K} (hx : Periodic n x)
    (lag : Nat) :
    cyclicCorrelation n x lag = sumCells n (fun i => x i * x ((i + lag) % n)) := by
  apply sum_congr
  intro i _
  rw [periodic_at_mod hx]

theorem cyclicCorrelation_periodic {n : Nat} {x : Nat → K} (hx : Periodic n x) :
    Periodic n (cyclicCorrelation n x) := by
  intro lag
  apply sum_congr
  intro i _
  show x i * x (i + (lag + n)) = x i * x (i + lag)
  rw [← Nat.add_assoc, hx (i + lag)]

def sampleDFT (n : Nat) (x : Nat → K) (z : K) : K :=
  sumCells n (fun i => x i * z ^ i)

/-- Evaluate at inverse roots. For real samples in ℂ these evaluations are conjugates. -/
def samplePower (n : Nat) (x : Nat → K) (z zInv : K) : K :=
  sampleDFT n x z * sampleDFT n x zInv

theorem samplePower_eq_correlationDFT {n : Nat} {x : Nat → K} (hx : Periodic n x)
    {z zInv : K} (hInv : z * zInv = 1) (hRoot : zInv ^ n = 1) :
    samplePower n x z zInv = sampleDFT n (cyclicCorrelation n x) zInv := by
  have hPeriodic : Periodic n (fun j => x j * zInv ^ j) := by
    intro j
    simp only [hx j, Semiring.pow_add, hRoot, Semiring.mul_one]
  calc
    samplePower n x z zInv = sumCells n (fun i => (x i * z ^ i) *
        sumCells n (fun j => x j * zInv ^ j)) := by
      unfold samplePower sampleDFT
      exact sum_mul _ _ _
    _ = sumCells n (fun i => sumCells n (fun lag =>
        (x i * z ^ i) * (x (i + lag) * zInv ^ (i + lag)))) := by
      apply sum_congr
      intro i _
      rw [← mul_sum, sum_rotate hPeriodic]
    _ = sumCells n (fun i => sumCells n (fun lag => (x i * x (i + lag)) * zInv ^ lag)) := by
      apply sum_congr
      intro i _
      apply sum_congr
      intro lag _
      have hPowers : z ^ i * zInv ^ i = 1 := by
        rw [← CommSemiring.mul_pow, hInv, Semiring.one_pow]
      rw [Semiring.pow_add]
      calc
        _ = (x i * x (i + lag) * zInv ^ lag) * (z ^ i * zInv ^ i) := by grind
        _ = _ := by rw [hPowers, Semiring.mul_one]
    _ = _ := by rw [sum_swap]; simp only [sampleDFT, cyclicCorrelation, sum_mul]

theorem samplePower_eq_of_correlation {n : Nat} {x y : Nat → K}
    (hx : Periodic n x) (hy : Periodic n y)
    (h : ∀ lag, cyclicCorrelation n x lag = cyclicCorrelation n y lag)
    {z zInv : K} (hInv : z * zInv = 1) (hRoot : zInv ^ n = 1) :
    samplePower n x z zInv = samplePower n y z zInv := by
  rw [samplePower_eq_correlationDFT hx hInv hRoot, samplePower_eq_correlationDFT hy hInv hRoot]
  exact congrArg (fun f => sampleDFT n f zInv) (funext h)

/-- Integrate the product on each cell. The shifted hold crosses its boundary
after a fraction `1 - fraction` of the dwell, leaving a fraction `fraction`. -/
def holdProductIntegral (n : Nat) (x : Nat → K) (dwell : K) (lag : Nat) (fraction : K) : K :=
  sumCells n (fun i =>
    (dwell * (1 - fraction)) * (x i * x (i + lag)) +
      (dwell * fraction) * (x i * x (i + lag + 1)))

theorem holdProductIntegral_eq (n : Nat) (x : Nat → K) (dwell : K)
    (lag : Nat) (fraction : K) :
    holdProductIntegral n x dwell lag fraction =
      (dwell * (1 - fraction)) * cyclicCorrelation n x lag +
        (dwell * fraction) * cyclicCorrelation n x (lag + 1) := by
  simp only [holdProductIntegral, cyclicCorrelation, sum_add, mul_sum, Nat.add_assoc]

section Covariance

variable {F : Type v} [Field F]

def holdMean (n : Nat) (x : Nat → F) : F :=
  sumCells n x / (n : F)

/-- Period-averaged covariance at a lag of `(lag + fraction) * dwell`.
For a real hold use positive period and dwell and `0 ≤ fraction ≤ 1`. -/
def holdCovariance (n : Nat) (x : Nat → F) (dwell : F) (lag : Nat) (fraction : F) : F :=
  holdProductIntegral n x dwell lag fraction / ((n : F) * dwell) - holdMean n x ^ 2

theorem holdCovariance_interpolate (n : Nat) (x : Nat → F) (dwell : F)
    (lag : Nat) (fraction : F) :
    holdCovariance n x dwell lag fraction =
      (1 - fraction) * holdCovariance n x dwell lag 0 +
        fraction * holdCovariance n x dwell (lag + 1) 0 := by
  simp only [holdCovariance, holdProductIntegral_eq, Field.div_eq_mul_inv,
    Ring.sub_eq_add_neg]
  grind

theorem holdCovariance_periodic {n : Nat} {x : Nat → F} (hx : Periodic n x)
    (dwell fraction : F) : Periodic n (fun lag => holdCovariance n x dwell lag fraction) := by
  intro lag
  have hc := cyclicCorrelation_periodic hx
  simp only [holdCovariance, holdProductIntegral_eq, hc lag,
    show lag + n + 1 = lag + 1 + n by omega, hc (lag + 1)]

theorem holdCovariance_eq_of_correlation {n : Nat} {x y : Nat → F}
    (mean : sumCells n x = sumCells n y)
    (h : ∀ lag, cyclicCorrelation n x lag = cyclicCorrelation n y lag)
    (dwell : F) (lag : Nat) (fraction : F) :
    holdCovariance n x dwell lag fraction = holdCovariance n y dwell lag fraction := by
  simp only [holdCovariance, holdProductIntegral_eq, holdMean, mean, h]

end Covariance

end RollSpectrum.Observables
