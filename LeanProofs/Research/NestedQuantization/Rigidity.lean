import NestedQuantization

namespace NestedQuantization
open Real Filter Topology
noncomputable section

private def Q (d : Design) (n : ℕ) := moment (d.gaps n)
private def P (d : Design) (N : ℕ) := ∑ i ∈ Finset.range N, defect (i+1) (d.a i) (d.b i)
private theorem Qdiff (d : Design) (n : ℕ) : Q d n-Q d (n+1)=2*d.a n*d.b n := by
  obtain ⟨r,h,t⟩ := d.split n
  simp [Q,moment,h,t]; ring
private theorem Qpos (d : Design) (n : ℕ) : 0 ≤ Q d n := by
  apply Multiset.sum_nonneg; simp [Multiset.mem_map]; intros; positivity
private theorem eps_step (d : Design) {n i : ℕ} (hn : 0 < n) (hi : n ≤ i) {e : ℝ} (he : 0 < e) (he' : e < 1) :
    (1-e)*C*(1/((i:ℝ)+1)-1/(i+2)) - defect (i+1) (d.a i) (d.b i)/(e*(n+1)) ≤ Q d i-Q d (i+1) ∧
    Q d i-Q d (i+1) ≤ (1+e)*C*(1/(i:ℝ)-1/(i+1)) + (1+1/e)*defect (i+1) (d.a i) (d.b i)/(n+1) := by
  let k : ℝ := i+1
  let u := sqrt (2*d.a i*d.b i)
  let v := 1/(sqrt 2*log 2*k)
  have hi' : (0:ℝ) < i := by exact_mod_cast (lt_of_lt_of_le hn hi)
  have hk : 0 < k := by dsimp [k]; positivity
  have hl := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hc : 0 < C := by unfold C; positivity
  have hq : u^2 = Q d i-Q d (i+1) := by rw [Qdiff]; exact Real.sq_sqrt (by positivity [d.posA i,d.posB i])
  have hv : v^2 = C/k^2 := by unfold v C; field_simp; ring_nf; norm_num
  have hd : (u-v)^2 = defect k (d.a i) (d.b i)/k := by unfold defect v u; field_simp
  have hd' : (u-v)^2 ≤ defect k (d.a i) (d.b i)/(n+1) := by
    rw [hd]; apply div_le_div_of_nonneg_left (by unfold defect; positivity) (by positivity); dsimp [k]; gcongr
  have vlow : C*(1/((i:ℝ)+1)-1/(i+2)) ≤ v^2 := by
    rw [hv]; dsimp [k]; field_simp; nlinarith
  have vhi : v^2 ≤ C*(1/(i:ℝ)-1/(i+1)) := by
    rw [hv]; dsimp [k]; field_simp; nlinarith
  have hlow : (1-e)*v^2 - (u-v)^2/e ≤ u^2 := by
    field_simp; nlinarith only [sq_nonneg (e*v+(u-v)),mul_nonneg he.le (sq_nonneg (u-v))]
  have hhi : u^2 ≤ (1+e)*v^2+(1+1/e)*(u-v)^2 := by
    field_simp; nlinarith only [sq_nonneg (e*v-(u-v))]
  rw [← hq]; constructor
  · have hd'' := div_le_div_of_nonneg_right hd' he.le
    rw [div_div, mul_comm _ e] at hd''
    linarith only [hlow,hd'',mul_le_mul_of_nonneg_left vlow (sub_nonneg.mpr he'.le)]
  · have hd'' := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 1+1/e by positivity)
    dsimp [k] at hd''; rw [← mul_div_assoc] at hd''
    linarith only [hhi,hd'',mul_le_mul_of_nonneg_left vhi (show 0 ≤ 1+e by positivity)]

private theorem window (d : Design) {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) {e : ℝ} (he : 0 < e) (he' : e < 1) :
    (1-e)*C*(1/((n:ℝ)+1)-1/(m+1)) - (P d m-P d n)/(e*(n+1)) ≤ Q d n-Q d m ∧
    Q d n-Q d m ≤ (1+e)*C*(1/(n:ℝ)-1/m) + (1+1/e)*(P d m-P d n)/(n+1) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨hl,hh⟩ := eps_step d hn hm he he'
    simp only [P,Finset.sum_range_succ,Nat.cast_succ] at *
    rw [show (m:ℝ)+1+1=m+2 by ring]
    simp only [div_eq_mul_inv,one_mul] at *
    constructor
    · linarith only [ih.1,hl]
    · linarith only [ih.2,hh]

private theorem Qzero (d : Design) (hd : recurrentRegret d) : Tendsto (Q d) atTop (𝓝 0) := by
  obtain ⟨B,h⟩ := hd
  have mono : Antitone (Q d) := antitone_nat_of_succ_le (fun n => by linarith [Qdiff d n,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (d.posA n).le) (d.posB n).le])
  have hc : 0 < C := by unfold C; positivity [log_pos (by norm_num : (1:ℝ)<2)]
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := by simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hu := ((hi.const_mul (C+B)).add (hl.const_mul C))
  apply tendsto_order.mpr; constructor
  · intro b hb; exact Filter.Eventually.of_forall (fun n => hb.trans_le (Qpos d n))
  intro b hb
  have hb' : (C+B)*0+C*0 < b := by simpa using hb
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds hb'))
  obtain ⟨n,hn,hh⟩ := h (M+1)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : (n:ℝ)*Q d n ≤ ∑ i ∈ Finset.range n, moment (d.gaps i) := by
    calc
      _ = ∑ _i ∈ Finset.range n, Q d n := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => mono (Finset.mem_range.mp hi).le
  have hharm : harmonic n ≤ 1+log n := harmonic_bound (by omega)
  have hs := mul_le_mul_of_nonneg_left hharm hc.le
  have bound : Q d n ≤ (C+B)*(1/(n:ℝ))+C*(log n/n) := by field_simp; linarith only [ha,hh,hs]
  filter_upwards [eventually_ge_atTop n] with m hm using (mono hm).trans_lt (bound.trans_lt (hM n (by omega)))

/-- A cumulative excess bounded above even just along some unbounded sequence of
    horizons forces pointwise convergence of the normalized cost at every budget. -/
theorem recurrent_regret_rigidity (d : Design) (hd : recurrentRegret d) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*moment (d.gaps n)) atTop (𝓝 C) := by
  let L := ∑' i : ℕ, defect (i+1) (d.a i) (d.b i)
  have hP : Tendsto (P d) atTop (𝓝 L) := (summable_defect hd).hasSum.tendsto_sum_nat
  have hQ := Qzero d hd
  have hinv : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := by simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hi := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc : 0 < C := by unfold C; positivity [log_pos (by norm_num : (1:ℝ)<2)]
  have bounds {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0<e) (he' : e<1) :
      (1-e)*C - (L-P d n)/e ≤ (n+1)*Q d n ∧
      (n+1)*Q d n ≤ (1+e)*C*(1+1/(n:ℝ))+(1+1/e)*(L-P d n) := by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have low := ((hi.const_sub (1/((n:ℝ)+1))).const_mul ((1-e)*C)).sub ((hP.sub_const (P d n)).div_const (e*(n+1)))
    have l := le_of_tendsto_of_tendsto low (hQ.const_sub (Q d n)) (by filter_upwards [eventually_ge_atTop n] with m hm using (window d hn hm he he').1)
    have top := ((hinv.const_sub (1/(n:ℝ))).const_mul ((1+e)*C)).add (((hP.sub_const (P d n)).const_mul (1+1/e)).div_const (n+1))
    have u := le_of_tendsto_of_tendsto (hQ.const_sub (Q d n)) top (by filter_upwards [eventually_ge_atTop n] with m hm using (window d hn hm he he').2)
    simp only [sub_zero] at l u
    constructor
    · convert mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ n+1 by positivity) using 1; field_simp
    · convert mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ n+1 by positivity) using 1; field_simp
  apply tendsto_order.mpr; constructor
  · intro b hb
    let e := min (1/2:ℝ) ((C-b)/(2*C))
    have he : 0 < e := lt_min (by norm_num) (div_pos (sub_pos.mpr hb) (by positivity))
    have he' : e < 1 := (min_le_left ..).trans_lt (by norm_num)
    have hes := (le_div_iff₀ (by positivity : 0<2*C)).mp (min_le_right (1/2:ℝ) ((C-b)/(2*C)))
    have ht := (((hP.const_sub L).div_const e).const_sub ((1-e)*C))
    have hgt : b < (1-e)*C-(L-L)/e := by simp only [sub_self,zero_div,sub_zero]; change e*(2*C) ≤ C-b at hes; linarith only [hb,hes]
    filter_upwards [ht.eventually (lt_mem_nhds hgt),eventually_ge_atTop 1] with n hn hn' using hn.trans_le (bounds (by omega : 0<n) he he').1
  · intro b hb
    let e := min (1/2:ℝ) ((b-C)/(2*C))
    have he : 0 < e := lt_min (by norm_num) (div_pos (sub_pos.mpr hb) (by positivity))
    have he' : e < 1 := (min_le_left ..).trans_lt (by norm_num)
    have hes := (le_div_iff₀ (by positivity : 0<2*C)).mp (min_le_right (1/2:ℝ) ((b-C)/(2*C)))
    have ht := ((hinv.const_add 1).const_mul ((1+e)*C)).add ((hP.const_sub L).const_mul (1+1/e))
    have hlt : (1+e)*C*(1+0)+(1+1/e)*(L-L) < b := by simp only [add_zero,mul_one,sub_self,mul_zero]; change e*(2*C) ≤ b-C at hes; linarith only [hb,hes]
    filter_upwards [ht.eventually (gt_mem_nhds hlt),eventually_ge_atTop 1] with n hn hn' using ((bounds (by omega : 0<n) he he').2).trans_lt hn

end
end NestedQuantization
