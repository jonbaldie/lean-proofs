import LeanProofs.Research.LaminatedGauge.Audit

namespace LeanProofs.LaminatedGauge

open scoped Rat

/-- The union, inside `[0, 1]`, of the rational grids for the product denominators. -/
def Spectrum (n L : Nat) (x : Rat) : Prop :=
  (0 ≤ x ∧ x ≤ 1) ∧ ∃ d, ProductDenominator n L d ∧ On d x

private theorem prod_le_pow {n : Nat} (factors : List Nat)
    (hf : ∀ a ∈ factors, a ≤ n) : factors.prod ≤ n ^ factors.length := by
  induction factors with
  | nil => simp
  | cons a factors ih =>
    simp only [List.prod_cons, List.length_cons, Nat.pow_add_one']
    exact Nat.mul_le_mul (hf a (by simp)) (ih fun b hb => hf b (by simp [hb]))

/-- Separate the occurrences of `n` from the factors that are at most `n - 1`. -/
private theorem split_top_factors (n : Nat) (factors : List Nat)
    (hf : ∀ a ∈ factors, 0 < a ∧ a ≤ n) :
    ∃ k j r : Nat, k + j = factors.length ∧ factors.prod = n ^ k * r ∧
      0 < r ∧ r ≤ (n - 1) ^ j := by
  induction factors with
  | nil => exact ⟨0, 0, 1, by simp, by simp, by decide, by simp⟩
  | cons a factors ih =>
    have ha := hf a (by simp)
    obtain ⟨k, j, r, hlen, hprod, hr, hbound⟩ := ih fun b hb => hf b (by simp [hb])
    by_cases h : a = n
    · subst a
      refine ⟨k + 1, j, r, ?_, ?_, hr, hbound⟩
      · simp only [List.length_cons]; omega
      · simp [List.prod_cons, hprod, Nat.pow_add_one', Nat.mul_assoc]
    · have ha' : a ≤ n - 1 := by omega
      refine ⟨k, j + 1, a * r, ?_, ?_, Nat.mul_pos ha.1 hr, ?_⟩
      · simp only [List.length_cons]; omega
      · simp [List.prod_cons, hprod, Nat.mul_left_comm]
      · rw [Nat.pow_add_one']
        exact Nat.mul_le_mul ha' hbound

private theorem lcm_le_of_top_count_le {n L d e k l r s : Nat}
    (hd : d = n ^ k * r) (he : e = n ^ l * s) (hkl : k ≤ l)
    (he_pos : 0 < e) (hr_pos : 0 < r) (he_bound : e ≤ n ^ L)
    (hr_bound : r ≤ (n - 1) ^ L) :
    d.lcm e ≤ (n * (n - 1)) ^ L := by
  have hdiv : d ∣ e * r := by
    rw [hd, he, Nat.mul_right_comm (n ^ l) s r]
    exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul (Nat.pow_dvd_pow n hkl) (Nat.dvd_refl r)) s
  calc
    d.lcm e ≤ e * r := Nat.le_of_dvd (Nat.mul_pos he_pos hr_pos)
      (Nat.lcm_dvd hdiv (Nat.dvd_mul_right e r))
    _ ≤ n ^ L * (n - 1) ^ L := Nat.mul_le_mul he_bound hr_bound
    _ = (n * (n - 1)) ^ L := (Nat.mul_pow _ _ _).symm

/-- The least common multiple of two product denominators is at most the product of the
two largest consecutive denominator powers. -/
theorem ProductDenominator.lcm_le {n L d e : Nat} (hn : 2 ≤ n)
    (hd : ProductDenominator n L d) (he : ProductDenominator n L e) :
    d.lcm e ≤ (n * (n - 1)) ^ L := by
  have hd_pos := hd.pos
  have he_pos := he.pos
  obtain ⟨factors, hlen, hf, rfl⟩ := hd
  obtain ⟨other, holen, ho, rfl⟩ := he
  obtain ⟨k, j, r, hkj, hd, hr, hr_bound⟩ := split_top_factors n factors hf
  obtain ⟨l, i, s, hli, he, hs, hs_bound⟩ := split_top_factors n other ho
  have hn' : 0 < n - 1 := by omega
  have hd_bound := hlen ▸ prod_le_pow factors (fun a ha => (hf a ha).2)
  have he_bound := holen ▸ prod_le_pow other (fun a ha => (ho a ha).2)
  have hr' := Nat.le_trans hr_bound (Nat.pow_le_pow_right hn' (show j ≤ L by omega))
  have hs' := Nat.le_trans hs_bound (Nat.pow_le_pow_right hn' (show i ≤ L by omega))
  rcases Nat.le_total k l with h | h
  · exact lcm_le_of_top_count_le hd he h he_pos hr he_bound hr'
  · rw [Nat.lcm_comm]
    exact lcm_le_of_top_count_le he hd h hd_pos hs hd_bound hs'

private theorem grid_numerator_of_dvd {d m : Nat} {x : Rat} {k : Int}
    (h : d ∣ m) (hx : (d : Rat) * x = (k : Rat)) :
    ∃ z : Int, (m : Rat) * x = (z : Rat) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨(c : Int) * k, by
    rw [Rat.natCast_mul, Rat.mul_comm (d : Rat), Rat.mul_assoc, hx,
      Rat.intCast_mul, Rat.intCast_natCast]⟩

/-- Distinct ordered spectrum points are separated by at least the reciprocal of
`(n * (n - 1)) ^ L`. -/
theorem spectrum_gap_lower_bound {n L : Nat} (hn : 2 ≤ n) {x y : Rat}
    (hx : Spectrum n L x) (hy : Spectrum n L y) (hxy : x < y) :
    (1 : Rat) / (((n * (n - 1)) ^ L : Nat) : Rat) ≤ y - x := by
  obtain ⟨_, d, hd, p, hp⟩ := hx
  obtain ⟨_, e, he, q, hq⟩ := hy
  let m := d.lcm e
  let bound := (n * (n - 1)) ^ L
  have hm : (0 : Rat) < (m : Rat) := Rat.natCast_pos.mpr (Nat.lcm_pos_iff.mpr ⟨hd.pos, he.pos⟩)
  have hbound : (m : Rat) ≤ (bound : Rat) := Rat.natCast_le_natCast.mpr (hd.lcm_le hn he)
  have hbound_pos : (0 : Rat) < (bound : Rat) := by grind
  obtain ⟨u, hu⟩ := grid_numerator_of_dvd (Nat.dvd_lcm_left d e) hp
  obtain ⟨v, hv⟩ := grid_numerator_of_dvd (Nat.dvd_lcm_right d e) hq
  have hscaled : (m : Rat) * (y - x) = ((v - u : Int) : Rat) := by
    change (m : Rat) * x = (u : Rat) at hu
    change (m : Rat) * y = (v : Rat) at hv
    rw [Rat.intCast_sub, ← hu, ← hv]
    grind
  have hgap := (Rat.lt_iff_sub_pos x y).mp hxy
  have hnum : 0 < v - u := Rat.intCast_pos.mp (hscaled ▸ Rat.mul_pos hm hgap)
  have hone : (1 : Rat) ≤ (m : Rat) * (y - x) := by
    rw [hscaled, ← Rat.intCast_one, Rat.intCast_le_intCast]
    omega
  change (1 : Rat) / (bound : Rat) ≤ y - x
  apply Rat.le_of_mul_le_mul_right _ hbound_pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hbound_pos), Rat.mul_comm (y - x)]
  exact Rat.le_trans hone (Rat.mul_le_mul_of_nonneg_right hbound (Rat.le_of_lt hgap))

private theorem productDenominator_pow {n L a : Nat} (ha : 0 < a) (han : a ≤ n) :
    ProductDenominator n L (a ^ L) := by
  refine ⟨List.replicate L a, List.length_replicate, ?_, List.prod_replicate_nat⟩
  intro b hb
  obtain rfl := List.eq_of_mem_replicate hb
  exact ⟨ha, han⟩

-- Lift each step of the Euclidean algorithm to an integer linear combination.
private theorem gcd_bezout (d e : Nat) :
    ∃ a b : Int, (d : Int) * a + (e : Int) * b = (d.gcd e : Int) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, 1, by simp⟩
  · obtain ⟨a, b, hab⟩ := gcd_bezout (e % d) d
    have hmod : ((e % d : Nat) : Int) + (d : Int) * ((e / d : Nat) : Int) = (e : Int) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using
        congrArg (fun k : Nat => (k : Int)) (Nat.mod_add_div e d)
    refine ⟨b - ((e / d : Nat) : Int) * a, a, ?_⟩
    rw [Nat.gcd_rec d e]
    grind
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hd)

-- Shift a Bézout solution by whole denominator periods to put both numerators in range.
private theorem normalized_bezout {d e : Nat} (hd : 0 < d) (he : 0 < e)
    (hcop : d.Coprime e) :
    ∃ p q : Int, 0 ≤ p ∧ p < (d : Int) ∧ 0 ≤ q ∧ q ≤ (e : Int) ∧
      q * (d : Int) - p * (e : Int) = 1 := by
  obtain ⟨a, b, hab⟩ := gcd_bezout d e
  rw [hcop.gcd_eq_one] at hab
  let t := -b / (d : Int)
  let p := -b % (d : Int)
  let q := a - (e : Int) * t
  have hd' : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have he' : (0 : Int) < (e : Int) := Int.natCast_pos.mpr he
  have hp₀ : 0 ≤ p := Int.emod_nonneg _ (Int.ne_of_gt hd')
  have hp₁ : p < (d : Int) := Int.emod_lt_of_pos _ hd'
  have hmod : p + t * (d : Int) = -b := Int.emod_add_ediv_mul _ _
  have hdet : q * (d : Int) - p * (e : Int) = 1 := by
    dsimp only [q]
    grind
  have hq₀ : 0 ≤ q := by
    apply Int.le_of_mul_le_mul_right _ hd'
    have hnonneg := Int.mul_nonneg hp₀ (Int.le_of_lt he')
    simp only [Int.zero_mul]
    omega
  have hq₁ : q ≤ (e : Int) := by
    apply Int.le_of_mul_le_mul_right _ hd'
    have hp' : p ≤ (d : Int) - 1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hp' (Int.le_of_lt he')
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm (d : Int)] at hmul
    omega
  exact ⟨p, q, hp₀, hp₁, hq₀, hq₁, hdet⟩

private theorem spectrum_of_fraction {n L d : Nat} (hd : ProductDenominator n L d)
    {p : Int} (hp₀ : 0 ≤ p) (hp₁ : p ≤ (d : Int)) :
    Spectrum n L (p /. (d : Int)) := by
  have hd' : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd.pos
  have hscaled : (d : Rat) * (p /. (d : Int)) = (p : Rat) := by
    rw [Rat.divInt_eq_div, Rat.intCast_natCast, Rat.mul_comm,
      Rat.div_mul_cancel (Rat.ne_of_gt hd')]
  refine ⟨⟨Rat.divInt_nonneg hp₀ (Int.le_of_lt (Int.natCast_pos.mpr hd.pos)), ?_⟩,
    d, hd, p, hscaled⟩
  apply Rat.le_of_mul_le_mul_left _ hd'
  rw [hscaled, Rat.mul_one, ← Rat.intCast_natCast d]
  exact Rat.intCast_le_intCast.mpr hp₁

/-- The grids with denominators `n ^ L` and `(n - 1) ^ L` attain the spacing bound. -/
theorem spectrum_gap_attained {n L : Nat} (hn : 2 ≤ n) :
    ∃ x y : Rat, Spectrum n L x ∧ Spectrum n L y ∧ x < y ∧
      y - x = (1 : Rat) / (((n * (n - 1)) ^ L : Nat) : Rat) := by
  have hn₀ : 0 < n := by omega
  have hn₁ : 0 < n - 1 := by omega
  let d := n ^ L
  let e := (n - 1) ^ L
  have hd : ProductDenominator n L d := productDenominator_pow hn₀ (Nat.le_refl n)
  have he : ProductDenominator n L e := productDenominator_pow hn₁ (Nat.sub_le n 1)
  have hbase : n.Coprime (n - 1) := by
    show n.gcd (n - 1) = 1
    have h : 1 + (n - 1) = n := by omega
    conv => lhs; arg 1; rw [← h]
    rw [Nat.gcd_add_self_left, Nat.gcd_one_left]
  have hcop : d.Coprime e := hbase.pow L L
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁, hdet⟩ := normalized_bezout hd.pos he.pos hcop
  let x := p /. (d : Int)
  let y := q /. (e : Int)
  have hd' := Int.natCast_pos.mpr hd.pos
  have he' := Int.natCast_pos.mpr he.pos
  have hgap : y - x = (1 : Rat) / (((n * (n - 1)) ^ L : Nat) : Rat) := by
    dsimp only [x, y]
    rw [Rat.divInt_sub_divInt _ _ (Int.ne_of_gt he') (Int.ne_of_gt hd'), hdet,
      Rat.divInt_eq_div, Rat.intCast_one, Rat.intCast_mul, Rat.intCast_natCast,
      Rat.intCast_natCast, Rat.mul_comm (e : Rat), ← Rat.natCast_mul]
    change (1 : Rat) / ((n ^ L * (n - 1) ^ L : Nat) : Rat) = _
    rw [Nat.mul_pow]
  have hden : (0 : Rat) < (((n * (n - 1)) ^ L : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.pow_pos_iff.mpr (.inl (Nat.mul_pos hn₀ hn₁)))
  have hxy : x < y := by
    rw [Rat.lt_iff_sub_pos, hgap, Rat.lt_div_iff hden, Rat.zero_mul]
    decide
  exact ⟨x, y, spectrum_of_fraction hd hp₀ (Int.le_of_lt hp₁),
    spectrum_of_fraction he hq₀ hq₁, hxy, hgap⟩

/-- The spectrum has minimum positive spacing exactly `1 / (n * (n - 1)) ^ L`. -/
theorem spectrum_exact_gap {n L : Nat} (hn : 2 ≤ n) :
    (∀ x y : Rat, Spectrum n L x → Spectrum n L y → x < y →
      (1 : Rat) / (((n * (n - 1)) ^ L : Nat) : Rat) ≤ y - x) ∧
    (∃ x y : Rat, Spectrum n L x ∧ Spectrum n L y ∧ x < y ∧
      y - x = (1 : Rat) / (((n * (n - 1)) ^ L : Nat) : Rat)) :=
  ⟨fun _ _ => spectrum_gap_lower_bound hn, spectrum_gap_attained hn⟩

/-- A report with error at most `ε` identifies at most one spectrum point when twice
the error is strictly smaller than the minimum spacing. -/
theorem spectrum_eq_of_common_report {n L : Nat} (hn : 2 ≤ n) {x y report ε : Rat}
    (hx : Spectrum n L x) (hy : Spectrum n L y)
    (hε : 2 * ε < (1 : Rat) / (((n * (n - 1)) ^ L : Nat) : Rat))
    (hxr : report - ε ≤ x ∧ x ≤ report + ε)
    (hyr : report - ε ≤ y ∧ y ≤ report + ε) : x = y := by
  by_cases hxy : x < y
  · have := spectrum_gap_lower_bound hn hx hy hxy
    grind
  · by_cases hyx : y < x
    · have := spectrum_gap_lower_bound hn hy hx hyx
      grind
    · grind

end LeanProofs.LaminatedGauge
