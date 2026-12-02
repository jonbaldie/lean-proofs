import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace NestedQuantization
open Real Set
noncomputable section

def entropy (x : ℝ) := -x * log x
def gain (a b : ℝ) := entropy a + entropy b - entropy (a+b)
def C : ℝ := 1 / (2 * log 2 ^ 2)
private theorem Lpos : 0 < log (2 : ℝ) := log_pos (by norm_num)
private theorem Cpos : 0 < C := by unfold C; positivity [Lpos]

private def profile (x : ℝ) := (x + 1/x)*log (1+x^2) - 2*x*log x
private theorem profile_mono : MonotoneOn profile (Ioc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc ..)
  · intro x hx
    unfold profile
    fun_prop (disch := first | positivity | exact hx.1.ne')
  · intro x hx
    have hx := interior_subset hx
    apply DifferentiableAt.differentiableWithinAt
    unfold profile
    fun_prop (disch := first | positivity | exact hx.1.ne')
  · intro x hx
    obtain ⟨hx,hx1⟩ := interior_subset hx
    have hp : 0 < 1+x^2 := by positivity
    have hd : HasDerivAt profile ((1-1/x^2)*log (1+x^2) - log (x^2)) x := by
      unfold profile
      convert (((hasDerivAt_id x).add ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) hx.ne')).mul
        (((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)).log hp.ne')).sub
        (((hasDerivAt_const x (2:ℝ)).mul (hasDerivAt_id x)).mul (Real.hasDerivAt_log hx.ne')) using 1
      · rfl
      · simp [Real.log_pow]; field_simp; ring
    rw [hd.deriv]
    have h₁ := Real.log_le_sub_one_of_pos hp
    have h₂ := Real.log_le_sub_one_of_pos (sq_pos_of_pos hx)
    have h₃ : 0 ≤ 1/x^2-1 := by rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hx)]; nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
    have hm := mul_le_mul_of_nonneg_left h₁ h₃
    have he : (1/x^2-1)*(1+x^2-1) = 1-x^2 := by field_simp; ring
    linarith

private theorem entropy_scaled (r x : ℝ) (hr : 0 < r) (hx : 0 < x) :
    entropy (r*x) = r*entropy x - r*x*log r := by
  unfold entropy; rw [Real.log_mul hr.ne' hx.ne']; ring

private theorem gain_le_aux {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    gain a b ≤ 2 * log 2 * sqrt (a*b) := by
  have hb := ha.trans_le hab
  let x := sqrt (a/b)
  have hx : 0 < x := Real.sqrt_pos.2 (div_pos ha hb)
  have hx2 : x^2 = a/b := Real.sq_sqrt (div_pos ha hb).le
  have hax : a = b*x^2 := by rw [hx2]; field_simp
  have hx1 : x ≤ 1 := by nlinarith [(div_le_one hb).2 hab]
  have h := profile_mono (show x ∈ Ioc 0 1 from ⟨hx,hx1⟩) (show (1:ℝ) ∈ Ioc 0 1 by constructor <;> norm_num) hx1
  simp [profile] at h
  have hs : sqrt (a*b) = b*x := by rw [← Real.sqrt_sq (mul_nonneg hb.le hx.le)]; congr 1; nlinarith [congrArg (· * b) hax]
  rw [hs, hax]; unfold gain
  rw [show b*x^2+b=b*(1+x^2) by ring, entropy_scaled _ _ hb (sq_pos_of_pos hx), entropy_scaled _ _ hb (by positivity)]
  unfold entropy
  rw [Real.log_pow]
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hx.le) hb.le
  field_simp at hm ⊢; norm_num at hm ⊢; linarith only [hm]

theorem gain_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : gain a b ≤ 2*log 2*sqrt (a*b) := by
  rcases le_total a b with h|h
  · exact gain_le_aux ha h
  · simpa [gain, add_comm, mul_comm] using gain_le_aux hb h

def moment (s : Multiset ℝ) := (s.map (· ^ 2)).sum
def H (s : Multiset ℝ) := (s.map entropy).sum

def defect (k a b : ℝ) := (k * sqrt (2*a*b) - 1/(sqrt 2*log 2))^2 / k

private theorem local_defect {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    defect k a b + 2*C*gain a b ≤ k*(2*a*b) + C/k := by
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hq := Real.sq_sqrt (mul_pos ha hb).le
  have h := mul_le_mul_of_nonneg_left (gain_le ha hb) (show 0 ≤ 2*C by positivity [Cpos])
  calc
    _ ≤ defect k a b + 2*C*(2*log 2*sqrt (a*b)) := by linarith only [h]
    _ = _ := by
      unfold defect C
      rw [show 2*a*b=2*(a*b) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      field_simp [Lpos.ne']; ring_nf; simp [hsq,hq,show sqrt (2:ℝ)^4 = 4 by nlinarith [sq_nonneg (sqrt (2:ℝ)^2-2),congrArg (·^2) hsq]]; ring

/-- Gap multiset at budget `n+1`; every positive split is allowed, in every position. -/
structure Design where
  gaps : ℕ → Multiset ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ
  init : gaps 0 = {1}
  posA : ∀ i, 0 < a i
  posB : ∀ i, 0 < b i
  split : ∀ i, ∃ r, gaps i = (a i+b i) ::ₘ r ∧ gaps (i+1) = a i ::ₘ b i ::ₘ r

theorem unit_mass (d : Design) (n : ℕ) : (d.gaps n).sum = 1 ∧ ∀ x ∈ d.gaps n, 0 < x := by
  induction n with
  | zero => simp [d.init]
  | succ n ih =>
    obtain ⟨r,h,t⟩ := d.split n
    rw [h] at ih
    rw [t]; simp only [Multiset.sum_cons, Multiset.mem_cons] at *
    refine ⟨by linarith [ih.1], ?_⟩
    rintro x (rfl|rfl|hx)
    · exact d.posA n
    · exact d.posB n
    · exact ih.2 _ (Or.inr hx)

private theorem endpoint {s : Multiset ℝ} (hm : s.sum = 1) (hp : ∀ x ∈ s, 0 < x)
    {T : ℝ} (hT : 0 < T) : log T + 1 - T*moment s ≤ H s := by
  have aux (u : Multiset ℝ) (hu : ∀ x ∈ u, 0 < x) :
      (log T + 1)*u.sum - T*moment u ≤ H u := by
    induction u using Multiset.induction with
    | empty => simp [moment,H]
    | cons x u ih =>
      have hx := hu x (by simp)
      have h := Real.log_le_sub_one_of_pos (mul_pos hT hx)
      rw [Real.log_mul hT.ne' hx.ne'] at h
      specialize ih (fun y hy => hu _ (by simp [hy]))
      simp [moment,H,entropy] at ih ⊢
      nlinarith only [ih, mul_le_mul_of_nonneg_left h hx.le]
  simpa [hm] using aux s hp

def harmonic (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, 1/((i:ℝ)+1)
theorem harmonic_bound {N : ℕ} (hn : 0 < N) : harmonic N ≤ 1+log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [harmonic]
    | succ m =>
      specialize ih (by omega)
      have h := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/(m+2) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have e : ((m:ℝ)+1)/(m+2)-1 = -(1/(m+2)) := by field_simp; ring
      rw [e] at h
      unfold harmonic at *; rw [Finset.sum_range_succ]; push_cast at *; rw [show (m:ℝ)+1+1=m+2 by ring]; linarith

private theorem ledger (d : Design) (N : ℕ) :
    (∑ i ∈ Finset.range N, defect (i+1) (d.a i) (d.b i)) + 2*C*H (d.gaps N) + N*moment (d.gaps N) ≤
    (∑ i ∈ Finset.range N, moment (d.gaps i)) + C*harmonic N := by
  induction N with
  | zero => simp [d.init,H,entropy,harmonic]
  | succ n ih =>
    obtain ⟨r,h,t⟩ := d.split n
    have he : H (d.gaps (n+1)) - H (d.gaps n) = gain (d.a n) (d.b n) := by simp [h,t,H,gain]; ring
    have hq : moment (d.gaps n)-moment (d.gaps (n+1))=2*d.a n*d.b n := by simp [h,t,moment]; ring
    have hl := local_defect (show (0:ℝ) < n+1 by positivity) (d.posA n) (d.posB n)
    rw [← he, ← hq] at hl
    simp only [harmonic,Finset.sum_range_succ,Nat.cast_succ] at *
    simp only [div_eq_mul_inv,one_mul] at *; linarith only [ih,hl]

/-- A universal, finite-horizon price of nested approximation, including a nonnegative
    penalty for splitting at the wrong geometric scale. No asymptotic regularity assumed. -/
theorem finite_regret (d : Design) {N : ℕ} (hn : 0 < N) :
    C*harmonic N - 2*C*log (2*C) + (∑ i ∈ Finset.range N, defect (i+1) (d.a i) (d.b i)) ≤
    ∑ i ∈ Finset.range N, moment (d.gaps i) := by
  have hc : 0 < 2*C := by positivity [Cpos]
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨hm,hp⟩ := unit_mass d N
  have h := mul_le_mul_of_nonneg_left (endpoint hm hp (div_pos hn' hc)) hc.le
  rw [Real.log_div hn'.ne' hc.ne'] at h
  have e : 2*C*((N:ℝ)/(2*C)) = N := by field_simp [Cpos.ne']
  have q := mul_le_mul_of_nonneg_left (harmonic_bound hn) hc.le
  linarith only [ledger d N, h, q, congrArg (· * moment (d.gaps N)) e]

private def width (k : ℕ) : ℝ := log (((k:ℝ)+1)/k) / log 2
private theorem width_pos {k : ℕ} (hk : 0 < k) : 0 < width k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  exact div_pos (log_pos ((one_lt_div hk').2 (by linarith))) Lpos
private theorem width_children {k : ℕ} (hk : 0 < k) : width (2*k) + width (2*k+1) = width k := by
  unfold width; rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]; congr 2; push_cast; field_simp; ring
private def widths (k m : ℕ) : Multiset ℝ := ↑((List.range' k m).map width)
private theorem widths_front (k m : ℕ) : widths k (m+1) = width k ::ₘ widths (k+1) m := by
  simp [widths, List.range'_succ]
private theorem widths_back (k m : ℕ) : widths k (m+1) = width (k+m) ::ₘ widths k m := by
  simp [widths, List.range'_concat]

def logDesign : Design where
  gaps i := widths (i+1) (i+1)
  a i := width (2*(i+1))
  b i := width (2*(i+1)+1)
  init := by norm_num [widths,width,List.range'_succ,Lpos.ne']
  posA i := width_pos (by omega)
  posB i := width_pos (by omega)
  split i := by
    refine ⟨widths (i+2) i, ?_, ?_⟩
    · rw [width_children (by omega), widths_front]
    · rw [widths_back, widths_back]
      simp only [show i+1+1+(i+1) = 2*(i+1)+1 by omega, show i+1+1+i = 2*(i+1) by omega, Multiset.cons_swap (width (2*(i+1)+1))]

private theorem log_sqrt_bound {x : ℝ} (hx : 1 ≤ x) : log x ≤ (x-1)/sqrt x := by
  let f := fun t : ℝ => t - 1/t - 2*log t
  have mono : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici ..)
    · intro t ht; have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht; unfold f; fun_prop (disch := positivity)
    · intro t ht; have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht); apply DifferentiableAt.differentiableWithinAt; unfold f; fun_prop (disch := positivity)
    · intro t ht; have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
      have hd : HasDerivAt f ((t-1)^2/t^2) t := by
        convert ((hasDerivAt_id t).sub ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht'.ne')).sub (((hasDerivAt_const t (2:ℝ)).mul (Real.hasDerivAt_log ht'.ne'))) using 1
        · rfl
        · simp; field_simp; ring
      rw [hd.deriv]; positivity
  have hs := Real.sq_sqrt (zero_le_one.trans hx)
  have hp : 0 < sqrt x := Real.sqrt_pos.2 (zero_lt_one.trans_le hx)
  have h := mono (show (1:ℝ) ∈ Ici 1 by simp) (show sqrt x ∈ Ici 1 from Real.one_le_sqrt.mpr hx) (Real.one_le_sqrt.mpr hx)
  simp [f,Real.log_sqrt (zero_le_one.trans hx)] at h
  field_simp at h ⊢; nlinarith only [h,hs]

private theorem width_energy {k : ℕ} (hk : 0 < k) : width k ^ 2 ≤ (1/(k:ℝ)-1/(k+1)) / log 2^2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let x := ((k:ℝ)+1)/k
  have hx : 1 ≤ x := (le_div_iff₀ hk').2 (by linarith)
  have hs := Real.sq_sqrt (zero_le_one.trans hx)
  have hp : 0 < sqrt x := Real.sqrt_pos.2 (zero_lt_one.trans_le hx)
  have hb := (le_div_iff₀ hp).mp (log_sqrt_bound hx)
  have h := pow_le_pow_left₀ (mul_nonneg (Real.log_nonneg hx) hp.le) hb 2
  rw [mul_pow,hs] at h
  unfold width; rw [div_pow]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change log x^2 ≤ _
  have he : (x-1)^2 = (1/(k:ℝ)-1/(k+1))*x := by dsimp [x]; field_simp; ring
  exact le_of_mul_le_mul_right (h.trans_eq he) (zero_lt_one.trans_le hx)

private theorem widths_budget {k : ℕ} (hk : 0 < k) (m : ℕ) : moment (widths k m) ≤
    (1/(k:ℝ)-1/(k+m))/log 2^2 := by
  induction m with
  | zero => simp [widths,moment]
  | succ m ih =>
    rw [widths_back]; simp only [moment,Multiset.map_cons,Multiset.sum_cons] at *
    have h := width_energy (show 0 < k+m by omega)
    push_cast at *; rw [show (k:ℝ)+(m+1)=k+m+1 by ring]; simp only [sub_div] at *; linarith only [ih,h]

/-- One infinite design meets the sharp leading budget at every prefix. -/
theorem all_budget_upper (n : ℕ) : moment (logDesign.gaps n) ≤ C / (n+1) := by
  have h := widths_budget (show 0 < n+1 by omega) (n+1)
  apply h.trans; unfold C; push_cast; field_simp [Lpos.ne']; nlinarith

private theorem defect_nonneg (i : ℕ) (a b : ℝ) : 0 ≤ defect (i+1) a b := by unfold defect; positivity

def recurrentRegret (d : Design) : Prop := ∃ B : ℝ, ∀ M : ℕ, ∃ N ≥ M,
    (∑ i ∈ Finset.range N, moment (d.gaps i)) ≤ C*harmonic N+B

theorem summable_defect {d : Design} (hd : recurrentRegret d) :
    Summable (fun i : ℕ => defect (i+1) (d.a i) (d.b i)) := by
  obtain ⟨B,hB⟩ := hd
  apply summable_of_sum_range_le (fun i => defect_nonneg i _ _) (c := max 0 (B+2*C*log (2*C)))
  intro N
  cases N with
  | zero => simp
  | succ N =>
    obtain ⟨m,hm,hcost⟩ := hB (N+1)
    apply le_trans _ (le_max_right ..)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun i _ _ => defect_nonneg i (d.a i) (d.b i))
    linarith only [hsum,hcost, finite_regret d (by omega : 0 < m)]

private theorem log_le_harmonic (N : ℕ) : log ((N:ℝ)+1) ≤ harmonic N := by
  induction N with
  | zero => simp [harmonic]
  | succ n ih =>
    have h := log_le_sub_one_of_pos (show (0:ℝ) < ((n:ℝ)+2)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity),show ((n:ℝ)+2)/(n+1)-1 = 1/(n+1) by field_simp; ring] at h
    simp only [harmonic, Finset.sum_range_succ, Nat.cast_succ] at *
    rw [show (n:ℝ)+1+1=n+2 by ring]; linarith

/-- The matching lower bound is attained arbitrarily far out, not just at a small budget. -/
theorem sharp_obstruction (d : Design) {K : ℝ} (hK : K < C) (start : ℕ) :
    ∃ n ≥ start, K < (n+1)*moment (d.gaps n) := by
  by_contra! h
  let B := (∑ i ∈ Finset.range start, moment (d.gaps i)) - K*harmonic start
  have upper {n : ℕ} (hn : start ≤ n) : (∑ i ∈ Finset.range n, moment (d.gaps i)) ≤ K*harmonic n+B := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [B]; linarith
    | succ n hn ih =>
      have hi : moment (d.gaps n) ≤ K / ((n:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h n hn)
      simp only [harmonic, Finset.sum_range_succ,div_eq_mul_inv,one_mul] at *; linarith only [ih,hi]
  let T := (B + 2*C*log (2*C))/(C-K)
  obtain ⟨n,hn⟩ := exists_nat_gt (exp T + start + 1)
  have he := Real.exp_pos T
  have hn' : start ≤ n := by exact_mod_cast (show (start:ℝ) ≤ n by linarith)
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith [Nat.cast_nonneg (α := ℝ) start])
  have hlo : T < harmonic n := lt_of_lt_of_le ((Real.lt_log_iff_exp_lt (by positivity)).2 (by linarith : exp T < (n:ℝ)+1)) (log_le_harmonic n)
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hK)).mp hlo
  have hs := Finset.sum_nonneg (s := Finset.range n) (fun i _ => defect_nonneg i (d.a i) (d.b i))
  linarith only [hs, finite_regret d hn0, upper hn',hlarge]

end
end NestedQuantization
