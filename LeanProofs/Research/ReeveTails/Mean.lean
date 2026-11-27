import LeanProofs.Research.ReeveTails.Caratheodory

namespace ReeveTails.Planar

def sumX (xs : List (Int × Int)) : Int := (xs.map Prod.fst).sum

def sumY (xs : List (Int × Int)) : Int := (xs.map Prod.snd).sum

def totalEnergy (E : Int × Int → Nat) (xs : List (Int × Int)) : Nat := (xs.map E).sum

private theorem moment_uniform (f : Int × Int → Rat) (w : Rat) (xs : List (Int × Int)) :
    moment f (xs.map fun p => (w, p)) = w * (xs.map f).sum := by
  induction xs with
  | nil => simp [Rat.mul_zero]
  | cons p xs ih =>
    simp only [List.map_cons, moment_cons, List.sum_cons, ih]
    grind (splits := 0) only

private theorem sum_const_one (xs : List (Int × Int)) :
    (xs.map fun _ => (1 : Rat)).sum = (xs.length : Rat) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, ih]
    grind (splits := 0) only

private theorem sum_int_cast (f : Int × Int → Int) (xs : List (Int × Int)) :
    (xs.map fun p => (f p : Rat)).sum = ((xs.map f).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.map_cons, List.sum_cons, Rat.intCast_add, ih]

private theorem sum_nat_cast (f : Int × Int → Nat) (xs : List (Int × Int)) :
    (xs.map fun p => (f p : Rat)).sum = ((xs.map f).sum : Nat) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.map_cons, List.sum_cons, Rat.natCast_add, ih]

/-- The cost of the reduced representation is bounded by the average input cost.
The two moment equalities give the coordinates of the mean (h/m) after multiplication by (m). -/
theorem mean_caratheodory (E : Int × Int → Nat) {m : Nat} (hm : 0 < m)
    (xs : List (Int × Int)) (h : Int × Int)
    (hlen : xs.length = 2 * m) (hx : sumX xs = 2 * h.1) (hy : sumY xs = 2 * h.2) :
    ∃ ys, IndependentSupport ys ∧
      (∀ q ∈ ys, 0 ≤ (q : Rat × (Int × Int)).1) ∧
      (∀ q ∈ ys, q.2 ∈ xs) ∧
      moment (fun _ => 1) ys = 1 ∧
      (m : Rat) * moment (fun p => p.1) ys = h.1 ∧
      (m : Rat) * moment (fun p => p.2) ys = h.2 ∧
      (2 * (m : Rat)) * moment (fun p => E p) ys ≤ totalEnergy E xs := by
  have hmp := Rat.natCast_pos.mpr hm
  have hden : 0 < 2 * (m : Rat) := Rat.mul_pos (by decide) hmp
  let w : Rat := 1 / (2 * (m : Rat))
  have hw : 0 ≤ w := by
    rw [show w = (2 * (m : Rat))⁻¹ by simp [w, Rat.div_def, Rat.one_mul]]
    exact Rat.le_of_lt (Rat.inv_pos.mpr hden)
  have hscale := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hden)
  change w * (2 * (m : Rat)) = 1 at hscale
  let input := xs.map fun p => (w, p)
  obtain ⟨ys, hind, hyn, hsub, hmass, hmx, hmy, hcost⟩ :=
    caratheodory E input (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact hw)
  refine ⟨ys, hind, hyn, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simpa [input, List.map_map, Function.comp_def] using hsub q hq
  · rw [hmass, moment_uniform, sum_const_one, hlen, Rat.natCast_mul]
    exact hscale
  · rw [hmx, moment_uniform, sum_int_cast]
    change (m : Rat) * (w * (sumX xs : Rat)) = h.1
    rw [hx, Rat.intCast_mul]
    grind (splits := 0) only
  · rw [hmy, moment_uniform, sum_int_cast]
    change (m : Rat) * (w * (sumY xs : Rat)) = h.2
    rw [hy, Rat.intCast_mul]
    grind (splits := 0) only
  · rw [moment_uniform, sum_nat_cast] at hcost
    have hc := Rat.mul_le_mul_of_nonneg_left hcost (Rat.le_of_lt hden)
    calc
      _ ≤ 2 * (m : Rat) * (w * ((xs.map E).sum : Rat)) := hc
      _ = _ := by
        change _ = ((xs.map E).sum : Rat)
        have hh : 2 * (m : Rat) * (w * ((xs.map E).sum : Rat)) =
            (w * (2 * (m : Rat))) * ((xs.map E).sum : Rat) := by grind (splits := 0) only
        rw [hh, hscale, Rat.one_mul]

private theorem weightedNumerator (q : Rat) (hq : 0 ≤ q) :
    (q.den : Rat) * q = (q.num.toNat : Rat) := by
  have hden : (q.den : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz))
  have heq := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at heq
  have hmul := Rat.div_mul_cancel (a := (q.num : Rat)) hden
  rw [heq] at hmul
  have hnat := congrArg (fun x : Int => (x : Rat)) (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq))
  rw [Rat.intCast_natCast] at hnat
  grind (splits := 0) only

private theorem common_denominator (r s t : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ D a b c : Nat, 0 < D ∧
      (D : Rat) * r = a ∧ (D : Rat) * s = b ∧ (D : Rat) * t = c := by
  refine ⟨r.den * s.den * t.den, r.num.toNat * s.den * t.den,
    r.den * s.num.toNat * t.den, r.den * s.den * t.num.toNat, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero r.den_nz) (Nat.pos_of_ne_zero s.den_nz))
      (Nat.pos_of_ne_zero t.den_nz)
  · simp only [Rat.natCast_mul]
    calc
      _ = ((r.den : Rat) * r) * s.den * t.den := by grind (splits := 0) only
      _ = _ := by rw [weightedNumerator r hr]
  · simp only [Rat.natCast_mul]
    calc
      _ = (r.den : Rat) * ((s.den : Rat) * s) * t.den := by grind (splits := 0) only
      _ = _ := by rw [weightedNumerator s hs]
  · simp only [Rat.natCast_mul]
    calc
      _ = (r.den : Rat) * s.den * ((t.den : Rat) * t) := by grind (splits := 0) only
      _ = _ := by rw [weightedNumerator t ht]

private theorem pad_support (E : Int × Int → Nat) {ys : List (Rat × (Int × Int))}
    (hi : IndependentSupport ys) (hn : ∀ q ∈ ys, 0 ≤ q.1)
    (hmass : moment (fun _ => 1) ys = 1) :
    ∃ (u v w : Int × Int) (r s t : Rat), 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r + s + t = 1 ∧
      r * u.1 + s * v.1 + t * w.1 = moment (fun p => p.1) ys ∧
      r * u.2 + s * v.2 + t * w.2 = moment (fun p => p.2) ys ∧
      r * (E u : Rat) + s * (E v : Rat) + t * (E w : Rat) = moment (fun p => E p) ys := by
  cases hi with
  | empty => simp at hmass
  | point a =>
    rcases a with ⟨r, u⟩
    refine ⟨u, u, u, r, 0, 0, hn (r, u) (by simp), Rat.le_refl, Rat.le_refl, ?_, ?_, ?_, ?_⟩
    all_goals simp only [moment_cons, moment_nil, Rat.mul_one] at *; grind (splits := 0) only
  | segment a b _ =>
    rcases a with ⟨r, u⟩
    rcases b with ⟨s, v⟩
    refine ⟨u, v, u, r, s, 0, hn (r, u) (by simp), hn (s, v) (by simp), Rat.le_refl, ?_, ?_, ?_, ?_⟩
    all_goals simp only [moment_cons, moment_nil, Rat.mul_one] at *; grind (splits := 0) only
  | triangle a b c _ =>
    rcases a with ⟨r, u⟩
    rcases b with ⟨s, v⟩
    rcases c with ⟨t, w⟩
    refine ⟨u, v, w, r, s, t, hn (r, u) (by simp), hn (s, v) (by simp), hn (t, w) (by simp), ?_, ?_, ?_, ?_⟩
    all_goals simp only [moment_cons, moment_nil, Rat.mul_one] at *; grind (splits := 0) only

/-- The same mean certificate in the common natural denominator form used for lattice rounding.
Point and segment supports occupy the unused slots with zero weights. -/
theorem mean_triangle (E : Int × Int → Nat) {m : Nat} (hm : 0 < m)
    (xs : List (Int × Int)) (h : Int × Int)
    (hlen : xs.length = 2 * m) (hx : sumX xs = 2 * h.1) (hy : sumY xs = 2 * h.2) :
    ∃ (u v w : Int × Int) (D a b c : Nat), 0 < D ∧ a + b + c = D ∧
      (m : Int) * ((a : Int) * u.1 + (b : Int) * v.1 + (c : Int) * w.1) = (D : Int) * h.1 ∧
      (m : Int) * ((a : Int) * u.2 + (b : Int) * v.2 + (c : Int) * w.2) = (D : Int) * h.2 ∧
      (2 * m) * (a * E u + b * E v + c * E w) ≤ D * totalEnergy E xs := by
  obtain ⟨ys, hi, hn, _, hm', hmx, hmy, he⟩ := mean_caratheodory E hm xs h hlen hx hy
  obtain ⟨u, v, w, r, s, t, hr, hs, ht, hsum, hcx, hcy, hce⟩ := pad_support E hi hn hm'
  obtain ⟨D, a, b, c, hD, ha, hb, hc⟩ := common_denominator r s t hr hs ht
  refine ⟨u, v, w, D, a, b, c, hD, ?_, ?_, ?_, ?_⟩
  · apply Rat.natCast_inj.mp
    simp only [Rat.natCast_add]
    rw [← ha, ← hb, ← hc]
    calc
      _ = (D : Rat) * (r + s + t) := by grind (splits := 0) only
      _ = _ := by rw [hsum, Rat.mul_one]
  · apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast]
    rw [← ha, ← hb, ← hc, ← hmx, ← hcx]
    grind (splits := 0) only
  · apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast]
    rw [← ha, ← hb, ← hc, ← hmy, ← hcy]
    grind (splits := 0) only
  · have hmul := Rat.mul_le_mul_of_nonneg_left he (Rat.natCast_nonneg (a := D))
    rw [← hce] at hmul
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_mul, Rat.natCast_add]
    rw [← ha, ← hb, ← hc]
    change (2 * (m : Rat)) * _ ≤ _
    calc
      _ = (D : Rat) * (2 * (m : Rat) * (r * (E u : Rat) + s * (E v : Rat) + t * (E w : Rat))) := by
        grind (splits := 0) only
      _ ≤ _ := hmul

def MeanFiber (m : Nat) (h : Int × Int) (xs : List (Int × Int)) : Prop :=
  xs.length = m ∧ sumX xs = h.1 ∧ sumY xs = h.2

theorem exists_minimizing_row (E : Int × Int → Nat) {m : Nat} (hm : 0 < m) (h : Int × Int) :
    ∃ xs, MeanFiber m h xs ∧ ∀ ys, MeanFiber m h ys → totalEnergy E xs ≤ totalEnergy E ys := by
  have hnonempty : ∃ xs, MeanFiber m h xs := by
    refine ⟨h :: List.replicate (m - 1) (0, 0), ?_⟩
    have hl : m - 1 + 1 = m := by omega
    simp [MeanFiber, sumX, sumY, hl, List.sum_replicate_int]
  obtain ⟨xs, hxs⟩ := hnonempty
  induction n : totalEnergy E xs using Nat.strongRecOn generalizing xs with
  | ind k ih =>
    by_cases hlt : ∃ ys, MeanFiber m h ys ∧ totalEnergy E ys < k
    · obtain ⟨ys, hys, hlt⟩ := hlt
      exact ih _ hlt ys hys rfl
    · refine ⟨xs, hxs, fun ys hys => ?_⟩
      exact Nat.le_of_not_lt fun hbad => hlt ⟨ys, hys, by rwa [← n]⟩

/-- The attained minimum energy over ordered rows of positive length (m) with sum (h). -/
noncomputable def infimalConvolution (E : Int × Int → Nat) {m : Nat} (hm : 0 < m)
    (h : Int × Int) : Nat :=
  totalEnergy E (Classical.choose (exists_minimizing_row E hm h))

theorem infimalConvolution_spec (E : Int × Int → Nat) {m : Nat} (hm : 0 < m) (h : Int × Int) :
    ∃ xs, MeanFiber m h xs ∧ totalEnergy E xs = infimalConvolution E hm h ∧
      ∀ ys, MeanFiber m h ys → infimalConvolution E hm h ≤ totalEnergy E ys := by
  let H := exists_minimizing_row E hm h
  exact ⟨Classical.choose H, (Classical.choose_spec H).1, rfl, (Classical.choose_spec H).2⟩

end ReeveTails.Planar
