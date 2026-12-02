import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic

/-! Logarithmic comparison for insertion potentials and entropy of cyclic spans. -/

open Filter
open scoped BigOperators

namespace ErasedKnot.Asymptotic

private theorem inv_succ_le_log_step (n : ℕ) (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hs hn')
  rw [Real.log_div hs.ne' hn'.ne', inv_div] at h
  convert h using 1
  field_simp
  ring

/-- An eventual cap `n D n ≤ C` turns the increment bound into a logarithmic upper bound. -/
theorem exists_eventually_potential_le_log {D P : ℕ → ℝ} {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hincr : ∀ᶠ n in atTop, P (n + 1) - P n ≤ K * D n)
    (hcap : ∀ᶠ n : ℕ in atTop, (n : ℝ) * D n ≤ C) :
    ∃ U : ℝ, ∀ᶠ n : ℕ in atTop, P n ≤ (K * C) * Real.log (n : ℝ) + U := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hincr.and hcap)
  let M := N + 1
  let U := P (M + 1) - (K * C) * Real.log (M : ℝ)
  refine ⟨U, ?_⟩
  have hupper : ∀ n ≥ M, P (n + 1) ≤ (K * C) * Real.log (n : ℝ) + U := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => dsimp [U]; linarith
    | succ n hn ih =>
      have hnpos : 0 < n := by dsimp [M] at hn; omega
      obtain ⟨hi, hc⟩ := hN (n + 1) (by dsimp [M] at hn; omega)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Nat.cast_add, Nat.cast_one, mul_comm] at hc
      have hd : D (n + 1) ≤ C / ((n : ℝ) + 1) := (le_div_iff₀ hpos).2 hc
      have hd' : K * D (n + 1) ≤ (K * C) * (1 / ((n : ℝ) + 1)) := by
        simpa only [div_eq_mul_inv, one_mul, mul_assoc] using mul_le_mul_of_nonneg_left hd hK
      have hs := mul_le_mul_of_nonneg_left (inv_succ_le_log_step n hnpos) (mul_nonneg hK hC)
      rw [mul_sub] at hs
      push_cast
      linarith
  refine eventually_atTop.2 ⟨M + 1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hm : M ≤ n := by omega
    have hn' : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by dsimp [M] at hm; omega)
    have hlog : Real.log (n : ℝ) ≤ Real.log (↑(n + 1) : ℝ) :=
      Real.log_le_log hn' (by push_cast; linarith)
    exact (hupper n hm).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hlog (mul_nonneg hK hC)) U)

/-- If every positive eventual cap gives an entropy lower bound of rate `A`, the insertion
bound of rate `K` forces arbitrarily large indices with `n D n ≥ c` for each `c < A / K`. -/
theorem frequently_le_mul_of_log_potential {D P : ℕ → ℝ} {K A c : ℝ}
    (hK : 0 < K) (hA : 0 < A)
    (hincr : ∀ᶠ n in atTop, P (n + 1) - P n ≤ K * D n)
    (hlower : ∀ C : ℝ, 0 < C → (∀ᶠ n : ℕ in atTop, (n : ℝ) * D n ≤ C) →
      ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, A * Real.log (n : ℝ) - L ≤ P n)
    (hc : c < A / K) : ∃ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * D n := by
  by_contra h
  have hsmall := (not_frequently.1 h).mono (fun _ hn => (not_le.mp hn).le)
  obtain ⟨C, hC, hCA⟩ := exists_between (max_lt hc (div_pos hA hK))
  have hCpos : 0 < C := (le_max_right c 0).trans_lt hC
  have hcap : ∀ᶠ n : ℕ in atTop, (n : ℝ) * D n ≤ C :=
    hsmall.mono (fun _ hn => hn.trans ((le_max_left c 0).trans hC.le))
  obtain ⟨U, hU⟩ := exists_eventually_potential_le_log hK.le hCpos.le hincr hcap
  obtain ⟨L, hL⟩ := hlower C hCpos hcap
  have hdelta : 0 < A - K * C := by
    rw [mul_comm K C]; exact sub_pos.2 ((lt_div_iff₀ hK).1 hCA)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := (tendsto_atTop.1 hlog) ((U + L + 1) / (A - K * C))
  obtain ⟨n, hlarge, hU, hL⟩ := (hlarge.and (hU.and hL)).exists
  have hlarge := (div_le_iff₀ hdelta).1 hlarge
  linarith

/-- The same comparison stated with a limsup in the extended reals, so no boundedness
assumption on `n D n` is needed. -/
theorem le_limsup_mul_of_log_potential {D P : ℕ → ℝ} {K A : ℝ}
    (hK : 0 < K) (hA : 0 < A)
    (hincr : ∀ᶠ n in atTop, P (n + 1) - P n ≤ K * D n)
    (hlower : ∀ C : ℝ, 0 < C → (∀ᶠ n : ℕ in atTop, (n : ℝ) * D n ≤ C) →
      ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, A * Real.log (n : ℝ) - L ≤ P n) :
    ((A / K : ℝ) : EReal) ≤ limsup (fun n : ℕ => (((n : ℝ) * D n : ℝ) : EReal)) atTop := by
  by_contra! h
  obtain ⟨c, hleft, hright⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hf := frequently_le_mul_of_log_potential hK hA hincr hlower
    (EReal.coe_lt_coe_iff.1 hright)
  exact hleft.not_ge (le_limsup_of_frequently_le (hf.mono fun _ hn => EReal.coe_le_coe_iff.2 hn))

/-- The length of the `j` consecutive gaps starting at `i`, wrapping around the list. -/
def cyclicSpan {n : ℕ} (j : ℕ) (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.range j, g (((finRotate n) ^ k) i)

@[simp] theorem cyclicSpan_one {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    cyclicSpan 1 g i = g i := by simp [cyclicSpan]

@[simp] theorem cyclicSpan_two {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    cyclicSpan 2 g i = g i + g (finRotate n i) := by
  simp [cyclicSpan, Finset.sum_range_succ]

theorem cyclicSpan_nonneg {n j : ℕ} {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) (i : Fin n) :
    0 ≤ cyclicSpan j g i := Finset.sum_nonneg fun _ _ => hg _

theorem sum_cyclicSpan {n : ℕ} (j : ℕ) (g : Fin n → ℝ) :
    (∑ i, cyclicSpan j g i) = (j : ℝ) * ∑ i, g i := by
  unfold cyclicSpan
  rw [Finset.sum_comm]
  calc
    _ = ∑ _k ∈ Finset.range j, ∑ i, g i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Fintype.sum_equiv ((finRotate n) ^ k) _ g (fun _ => rfl)
    _ = _ := by simp

noncomputable def entropy {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (x i)

noncomputable def spanEntropy {n : ℕ} (j : ℕ) (g : Fin n → ℝ) : ℝ :=
  entropy (cyclicSpan j g)

/-- Uniform weights in Jensen's inequality bound the entropy of a finite family with mass `m`. -/
theorem entropy_le_of_sum {n : ℕ} {x : Fin n → ℝ} {m : ℝ} (hn : 0 < n)
    (hx : ∀ i, 0 ≤ x i) (hm : ∑ i, x i = m) :
    entropy x ≤ -m * Real.log (m / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by simp [hn'.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (p := x)
    (fun _ _ => inv_nonneg.mpr hn'.le) hw (fun i _ => hx i)
  simp only [smul_eq_mul, ← Finset.mul_sum, hm] at hj
  rw [Real.negMulLog, mul_comm ((n : ℝ)⁻¹) m, ← div_eq_mul_inv] at hj
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hn')
  calc
    (n : ℝ)⁻¹ * entropy x ≤ -(m / (n : ℝ)) * Real.log (m / (n : ℝ)) := by
      simpa only [entropy] using hj
    _ = (n : ℝ)⁻¹ * (-m * Real.log (m / (n : ℝ))) := by rw [div_eq_mul_inv]; ring

/-- All nonnegative terms at most `U` contribute at least `-log U` per unit mass. -/
theorem neg_log_mul_sum_le_entropy {n : ℕ} {x : Fin n → ℝ} {U : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hcap : ∀ i, x i ≤ U) :
    -Real.log U * (∑ i, x i) ≤ entropy x := by
  unfold entropy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (hx i).eq_or_lt with hi | hi
  · simp [← hi]
  · have hlog := Real.log_le_log hi (hcap i)
    simp only [Real.negMulLog]
    nlinarith [mul_le_mul_of_nonneg_left hlog hi.le]

theorem spanEntropy_one_le_log {n : ℕ} {g : Fin n → ℝ} (hn : 0 < n)
    (hg : ∀ i, 0 ≤ g i) (hm : ∑ i, g i = 1) : spanEntropy 1 g ≤ Real.log (n : ℝ) := by
  have heq : cyclicSpan 1 g = g := funext (cyclicSpan_one g)
  unfold spanEntropy
  rw [heq]
  simpa [one_div, Real.log_inv] using entropy_le_of_sum hn hg hm

theorem spanEntropy_ge_of_cap {n j : ℕ} {g : Fin n → ℝ} {U : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hm : ∑ i, g i = 1) (hcap : ∀ i, cyclicSpan j g i ≤ U) :
    -(j : ℝ) * Real.log U ≤ spanEntropy j g := by
  have h := neg_log_mul_sum_le_entropy (cyclicSpan_nonneg hg) hcap
  rw [sum_cyclicSpan, hm, mul_one, mul_comm, mul_neg, ← neg_mul] at h
  exact h

/-- Two-span entropy minus tilted one-span entropy and a correction for the refinement history. -/
noncomputable def pairPotential (g : (n : ℕ) → Fin n → ℝ) (T : ℝ) (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  spanEntropy 2 (g n) - T * spanEntropy 1 (g n) - B n

theorem eventually_log_le_pairPotential_of_cap
    {g : (n : ℕ) → Fin n → ℝ} {D B : ℕ → ℝ} {T C M : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C)
    (hg : ∀ᶠ n in atTop, (∀ i, 0 ≤ g n i) ∧ (∑ i, g n i) = 1)
    (hspan : ∀ᶠ n in atTop, ∀ i, cyclicSpan 2 (g n) i ≤ D n)
    (hB : ∀ᶠ n in atTop, B n ≤ M)
    (hcap : ∀ᶠ n : ℕ in atTop, (n : ℝ) * D n ≤ C) :
    ∀ᶠ n : ℕ in atTop, (2 - T) * Real.log (n : ℝ) - (2 * Real.log C + M) ≤
      pairPotential g T B n := by
  filter_upwards [hg, hspan, hB, hcap, eventually_ge_atTop (1 : ℕ)] with n hgn hs hb hd hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : D n ≤ C / (n : ℝ) := (le_div_iff₀ hn').2 (by simpa only [mul_comm] using hd)
  have h₂ := spanEntropy_ge_of_cap hgn.1 hgn.2 fun i => (hs i).trans hD
  have h₁ := spanEntropy_one_le_log hn hgn.1 hgn.2
  rw [Real.log_div hC.ne' hn'.ne'] at h₂
  norm_num at h₂
  unfold pairPotential
  linarith only [h₂, hb, mul_le_mul_of_nonneg_left h₁ hT]

/-- The limsup bound for cyclic unit gap lists. The only insertion-specific input is the eventual
one-step bound for the tilted and corrected potential. -/
theorem le_limsup_mul_of_pairPotential
    {g : (n : ℕ) → Fin n → ℝ} {D B : ℕ → ℝ} {T K M : ℝ}
    (hT : 0 ≤ T) (hT' : T < 2) (hK : 0 < K)
    (hg : ∀ᶠ n in atTop, (∀ i, 0 ≤ g n i) ∧ (∑ i, g n i) = 1)
    (hspan : ∀ᶠ n in atTop, ∀ i, cyclicSpan 2 (g n) i ≤ D n)
    (hB : ∀ᶠ n in atTop, B n ≤ M)
    (hincr : ∀ᶠ n in atTop, pairPotential g T B (n + 1) - pairPotential g T B n ≤ K * D n) :
    (((2 - T) / K : ℝ) : EReal) ≤ limsup (fun n : ℕ => (((n : ℝ) * D n : ℝ) : EReal)) atTop :=
  le_limsup_mul_of_log_potential hK (sub_pos.mpr hT') hincr fun C hC hcap =>
    ⟨2 * Real.log C + M, eventually_log_le_pairPotential_of_cap hT hC hg hspan hB hcap⟩

/-- The rational marked-sibling specialization, conditional on the insertion inequality. `B` is
unscaled mark mass. `D n` need only dominate all two-gap spans. -/
theorem sibling_le_limsup_mul
    {g : (n : ℕ) → Fin n → ℝ} {D B : ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, (∀ i, 0 ≤ g n i) ∧ (∑ i, g n i) = 1)
    (hspan : ∀ᶠ n in atTop, ∀ i, cyclicSpan 2 (g n) i ≤ D n)
    (hB : ∀ᶠ n in atTop, B n ≤ 1 / 2)
    (hincr : ∀ᶠ n in atTop,
      pairPotential g (5411 / 20000) (fun k => (1 / 2000) * B k) (n + 1) -
        pairPotential g (5411 / 20000) (fun k => (1 / 2000) * B k) n ≤ (34589 / 49878) * D n) :
    ((24939 / 10000 : ℝ) : EReal) ≤ limsup (fun n : ℕ => (((n : ℝ) * D n : ℝ) : EReal)) atTop := by
  have hB' : ∀ᶠ n in atTop, (1 / 2000 : ℝ) * B n ≤ 1 / 4000 :=
    hB.mono fun _ hn => by linarith
  have h := le_limsup_mul_of_pairPotential (by norm_num) (by norm_num) (by norm_num)
    hg hspan hB' hincr
  convert h using 2; norm_num

end ErasedKnot.Asymptotic
