import Lean

namespace ReeveTails.Planar

def moment (f : Int × Int → Rat) (xs : List (Rat × (Int × Int))) : Rat :=
  (xs.map fun q => q.1 * f q.2).sum

@[simp] theorem moment_nil (f : Int × Int → Rat) : moment f [] = 0 := rfl

@[simp] theorem moment_cons (f : Int × Int → Rat) (w : Rat) (p : Int × Int)
    (xs : List (Rat × (Int × Int))) :
    moment f ((w, p) :: xs) = w * f p + moment f xs := rfl

def affineDet (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

inductive IndependentSupport : List (Rat × (Int × Int)) → Prop
  | empty : IndependentSupport []
  | point (a : Rat × (Int × Int)) : IndependentSupport [a]
  | segment (a b : Rat × (Int × Int)) (distinct : a.2 ≠ b.2) :
      IndependentSupport [a, b]
  | triangle (a b c : Rat × (Int × Int)) (noncollinear : affineDet a.2 b.2 c.2 ≠ 0) :
      IndependentSupport [a, b, c]

private abbrev Perturbation := (Rat × Rat) × (Int × Int)

private def current (xs : List Perturbation) : List (Rat × (Int × Int)) :=
  xs.map fun q => (q.1.1, q.2)

private def direction (xs : List Perturbation) : List (Rat × (Int × Int)) :=
  xs.map fun q => (q.1.2, q.2)

private def shifted (t : Rat) (xs : List Perturbation) : List (Rat × (Int × Int)) :=
  xs.map fun q => (q.1.1 + t * q.1.2, q.2)

private theorem moment_shifted (f : Int × Int → Rat) (t : Rat) (xs : List Perturbation) :
    moment f (shifted t xs) = moment f (current xs) + t * moment f (direction xs) := by
  induction xs with
  | nil => simp [shifted, current, direction, Rat.add_zero]
  | cons q xs ih =>
    rcases q with ⟨⟨w, d⟩, p⟩
    simp only [shifted, current, direction, List.map_cons, moment_cons] at *
    grind

private theorem moment_dropZero (f : Int × Int → Rat) (xs : List (Rat × (Int × Int))) :
    moment f (xs.filter fun q => q.1 != 0) = moment f xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rcases q with ⟨w, p⟩
    by_cases hw : w = 0
    · simp [hw, ih, Rat.zero_mul, Rat.zero_add]
    · simp [hw, ih]

private theorem direction_nonneg (xs : List Perturbation)
    (hw : ∀ q ∈ xs, 0 ≤ (q : Perturbation).1.2) :
    0 ≤ moment (fun _ => 1) (direction xs) := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons q xs ih =>
    rcases q with ⟨⟨w, d⟩, p⟩
    simp only [direction, List.map_cons, moment_cons, Rat.mul_one] at *
    exact Rat.add_nonneg (hw ((w, d), p) (by simp))
      (ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)))

private theorem negative_of_zero_mass (xs : List Perturbation)
    (hm : moment (fun _ => 1) (direction xs) = 0)
    (hnz : ∃ q ∈ xs, q.1.2 ≠ 0) :
    ∃ q ∈ xs, q.1.2 < 0 := by
  apply Classical.byContradiction
  intro hn
  have hnonneg : ∀ q ∈ xs, 0 ≤ (q : Perturbation).1.2 := by
    intro q hq
    apply Classical.byContradiction
    intro h
    exact hn ⟨q, hq, Rat.not_le.mp h⟩
  clear hn
  induction xs with
  | nil => simp at hnz
  | cons q xs ih =>
    rcases q with ⟨⟨w, d⟩, p⟩
    have hd := hnonneg ((w, d), p) (by simp)
    have ht : ∀ q ∈ xs, 0 ≤ (q : Perturbation).1.2 :=
      fun q hq => hnonneg q (List.mem_cons_of_mem _ hq)
    have hsum := direction_nonneg xs ht
    change d * 1 + moment (fun _ => 1) (direction xs) = 0 at hm
    have hdz : d = 0 := by grind
    obtain ⟨q, hq, hqz⟩ := hnz
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hqz hdz
    · exact ih (by grind) ⟨q, hq, hqz⟩ ht

private def negateDirection (xs : List Perturbation) : List Perturbation :=
  xs.map fun q => ((q.1.1, -q.1.2), q.2)

private theorem current_negateDirection (xs : List Perturbation) :
    current (negateDirection xs) = current xs := by
  simp [current, negateDirection, List.map_map, Function.comp_def]

private theorem moment_negateDirection (f : Int × Int → Rat) (xs : List Perturbation) :
    moment f (direction (negateDirection xs)) = -moment f (direction xs) := by
  induction xs with
  | nil => simp [negateDirection, direction]
  | cons q xs ih =>
    rcases q with ⟨⟨w, d⟩, p⟩
    simp only [negateDirection, direction, List.map_cons, moment_cons] at *
    grind

private theorem endpoint (xs : List Perturbation)
    (hw : ∀ q ∈ xs, 0 ≤ (q : Perturbation).1.1)
    (hn : ∃ q ∈ xs, q.1.2 < 0) :
    ∃ t : Rat, 0 ≤ t ∧
      (∀ q ∈ xs, 0 ≤ (q : Perturbation).1.1 + t * q.1.2) ∧
      (∃ q ∈ xs, (q : Perturbation).1.1 + t * q.1.2 = 0) := by
  let ratios := (xs.filter fun q => decide (q.1.2 < 0)).map fun q => q.1.1 / -q.1.2
  have mem_ratios (r : Rat) : r ∈ ratios ↔
      ∃ q ∈ xs, (q : Perturbation).1.2 < 0 ∧ q.1.1 / -q.1.2 = r := by
    simp [ratios, List.mem_map, List.mem_filter, and_assoc]
  cases hmin : ratios.min? with
  | none =>
    obtain ⟨q, hq, hd⟩ := hn
    have hmem := (mem_ratios _).mpr ⟨q, hq, hd, rfl⟩
    simp [List.min?_eq_none_iff.mp hmin] at hmem
  | some t =>
    obtain ⟨ht, hmin⟩ := List.min?_eq_some_iff.mp hmin
    obtain ⟨q, hq, hd, hratio⟩ := (mem_ratios _).mp ht
    have hdp : 0 < -q.1.2 := by grind
    have hzero : q.1.1 + t * q.1.2 = 0 := by
      have he := Rat.div_mul_cancel (a := q.1.1) (Rat.ne_of_gt hdp)
      rw [hratio] at he
      grind
    have htn : 0 ≤ t := by
      rw [← hratio, Rat.div_def]
      exact Rat.mul_nonneg (hw q hq) (Rat.le_of_lt (Rat.inv_pos.mpr hdp))
    refine ⟨t, htn, ?_, q, hq, hzero⟩
    intro u hu
    by_cases hdu : u.1.2 < 0
    · have hdup : 0 < -u.1.2 := by grind
      have ht' := hmin _ ((mem_ratios _).mpr ⟨u, hu, hdu, rfl⟩)
      have hmul := Rat.mul_le_mul_of_nonneg_right ht' (Rat.le_of_lt hdup)
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hdup)] at hmul
      grind
    · exact Rat.add_nonneg (hw u hu) (Rat.mul_nonneg htn (Rat.not_lt.mp hdu))

private theorem eliminateInDirection (E : Int × Int → Nat) (xs : List Perturbation)
    (hw : ∀ q ∈ current xs, 0 ≤ (q : Rat × (Int × Int)).1)
    (hd : ∃ q ∈ xs, q.1.2 ≠ 0)
    (hm : moment (fun _ => 1) (direction xs) = 0)
    (hx : moment (fun p => p.1) (direction xs) = 0)
    (hy : moment (fun p => p.2) (direction xs) = 0)
    (he : moment (fun p => E p) (direction xs) ≤ 0) :
    ∃ ys, ys.length < (current xs).length ∧
      (∀ q ∈ ys, 0 ≤ (q : Rat × (Int × Int)).1) ∧
      (∀ q ∈ ys, q.2 ∈ (current xs).map Prod.snd) ∧
      moment (fun _ => 1) ys = moment (fun _ => 1) (current xs) ∧
      moment (fun p => p.1) ys = moment (fun p => p.1) (current xs) ∧
      moment (fun p => p.2) ys = moment (fun p => p.2) (current xs) ∧
      moment (fun p => E p) ys ≤ moment (fun p => E p) (current xs) := by
  obtain ⟨t, ht, hnonneg, q, hq, hzero⟩ :=
    endpoint xs (fun q hq => hw _ (List.mem_map_of_mem hq)) (negative_of_zero_mass xs hm hd)
  refine ⟨(shifted t xs).filter (fun q => q.1 != 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmem : (q.1.1 + t * q.1.2, q.2) ∈ shifted t xs :=
      List.mem_map_of_mem hq
    have hlt := (List.length_filter_lt_length_iff_exists
      (l := shifted t xs) (p := fun q => q.1 != 0)).mpr ⟨_, hmem, by simp [hzero]⟩
    simpa [shifted, current] using hlt
  · intro u hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
    exact hnonneg q hq
  · intro u hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
    have hmem : (q.1.1, q.2) ∈ current xs := List.mem_map_of_mem hq
    exact List.mem_map.mpr ⟨(q.1.1, q.2), hmem, rfl⟩
  · simp [moment_dropZero, moment_shifted, hm, Rat.mul_zero, Rat.add_zero]
  · simp [moment_dropZero, moment_shifted, hx, Rat.mul_zero, Rat.add_zero]
  · simp [moment_dropZero, moment_shifted, hy, Rat.mul_zero, Rat.add_zero]
  · rw [moment_dropZero, moment_shifted]
    have h := Rat.mul_le_mul_of_nonneg_left he ht
    grind

private theorem eliminate (E : Int × Int → Nat) (xs : List Perturbation)
    (hw : ∀ q ∈ current xs, 0 ≤ (q : Rat × (Int × Int)).1)
    (hd : ∃ q ∈ xs, q.1.2 ≠ 0)
    (hm : moment (fun _ => 1) (direction xs) = 0)
    (hx : moment (fun p => p.1) (direction xs) = 0)
    (hy : moment (fun p => p.2) (direction xs) = 0) :
    ∃ ys, ys.length < (current xs).length ∧
      (∀ q ∈ ys, 0 ≤ (q : Rat × (Int × Int)).1) ∧
      (∀ q ∈ ys, q.2 ∈ (current xs).map Prod.snd) ∧
      moment (fun _ => 1) ys = moment (fun _ => 1) (current xs) ∧
      moment (fun p => p.1) ys = moment (fun p => p.1) (current xs) ∧
      moment (fun p => p.2) ys = moment (fun p => p.2) (current xs) ∧
      moment (fun p => E p) ys ≤ moment (fun p => E p) (current xs) := by
  by_cases he : moment (fun p => E p) (direction xs) ≤ 0
  · exact eliminateInDirection E xs hw hd hm hx hy he
  have hd' : ∃ q ∈ negateDirection xs, q.1.2 ≠ 0 := by
    obtain ⟨q, hq, hn⟩ := hd
    refine ⟨((q.1.1, -q.1.2), q.2), List.mem_map_of_mem hq, ?_⟩
    simp only
    grind
  have he' : moment (fun p => E p) (direction (negateDirection xs)) ≤ 0 := by
    rw [moment_negateDirection]
    grind
  simpa only [current_negateDirection] using
    eliminateInDirection E (negateDirection xs)
      (by simpa only [current_negateDirection] using hw) hd'
      (by simp [moment_negateDirection, hm, Rat.neg_zero])
      (by simp [moment_negateDirection, hx, Rat.neg_zero])
      (by simp [moment_negateDirection, hy, Rat.neg_zero]) he'

private theorem three_direction (a b c : Int × Int) (h : affineDet a b c = 0) :
    ∃ r s t : Rat, (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) ∧
      r + s + t = 0 ∧
      r * a.1 + s * b.1 + t * c.1 = 0 ∧
      r * a.2 + s * b.2 + t * c.2 = 0 := by
  have hcross :
      ((b.1 : Rat) - a.1) * ((c.2 : Rat) - a.2) =
      ((b.2 : Rat) - a.2) * ((c.1 : Rat) - a.1) := by
    have hc := congrArg (fun x : Int => (x : Rat)) h
    simp only [affineDet, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_zero] at hc
    grind
  by_cases hbx : (b.1 : Rat) = a.1
  · by_cases hby : (b.2 : Rat) = a.2
    · refine ⟨1, -1, 0, Or.inl (by decide), ?_, ?_, ?_⟩ <;> grind
    · let r : Rat := (c.2 : Rat) - a.2
      let s : Rat := (b.2 : Rat) - a.2
      refine ⟨r - s, -r, s, Or.inr (Or.inr (by dsimp [s]; grind)), ?_, ?_, ?_⟩ <;>
        dsimp [r, s] <;> grind
  · let r : Rat := (c.1 : Rat) - a.1
    let s : Rat := (b.1 : Rat) - a.1
    refine ⟨r - s, -r, s, Or.inr (Or.inr (by dsimp [s]; grind)), ?_, ?_, ?_⟩ <;>
      dsimp [r, s] <;> grind

private theorem four_direction (a b c d : Int × Int) :
    ∃ r s t u : Rat, (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) ∧
      r + s + t + u = 0 ∧
      r * a.1 + s * b.1 + t * c.1 + u * d.1 = 0 ∧
      r * a.2 + s * b.2 + t * c.2 + u * d.2 = 0 := by
  by_cases h : affineDet a b c = 0
  · obtain ⟨r, s, t, hn, hl, hx, hy⟩ := three_direction a b c h
    refine ⟨r, s, t, 0, ?_, ?_, ?_, ?_⟩
    · rcases hn with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · simpa only [Rat.add_zero] using hl
    · simpa only [Rat.zero_mul, Rat.add_zero] using hx
    · simpa only [Rat.zero_mul, Rat.add_zero] using hy
  · let s := (affineDet a d c : Rat)
    let t := (affineDet a b d : Rat)
    let u := (affineDet a b c : Rat)
    have hu : u ≠ 0 := fun he => h (Rat.intCast_inj.mp he)
    refine ⟨s + t - u, -s, -t, u, Or.inr (Or.inr (Or.inr hu)), ?_, ?_, ?_⟩ <;>
      simp only [s, t, u, affineDet, Rat.intCast_sub, Rat.intCast_mul] <;> grind

private theorem zero_moment (f : Int × Int → Rat) (ps : List (Rat × (Int × Int))) :
    moment f (ps.map fun p => (0, p.2)) = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih, Rat.zero_mul, Rat.zero_add]

private theorem exists_direction (xs : List (Rat × (Int × Int)))
    (hi : ¬IndependentSupport xs) :
    ∃ ds : List (Rat × (Int × Int)),
      ds.map Prod.snd = xs.map Prod.snd ∧ (∃ q ∈ ds, q.1 ≠ 0) ∧
      moment (fun _ => 1) ds = 0 ∧
      moment (fun p => p.1) ds = 0 ∧ moment (fun p => p.2) ds = 0 := by
  match xs with
  | [] => exact False.elim (hi .empty)
  | [a] => exact False.elim (hi (.point a))
  | [a, b] =>
    have hab : a.2 = b.2 :=
      Classical.byContradiction fun h => hi (.segment a b h)
    refine ⟨[(1, a.2), (-1, b.2)], rfl, ⟨(1, a.2), by simp, show (1 : Rat) ≠ 0 by decide⟩, ?_, ?_, ?_⟩
    all_goals simp only [moment_cons, moment_nil, hab]; grind
  | [a, b, c] =>
    have h : affineDet a.2 b.2 c.2 = 0 :=
      Classical.byContradiction fun h => hi (.triangle a b c h)
    obtain ⟨r, s, t, hn, hl, hx, hy⟩ := three_direction a.2 b.2 c.2 h
    refine ⟨[(r, a.2), (s, b.2), (t, c.2)], rfl, ?_, ?_, ?_, ?_⟩
    · rcases hn with h | h | h
      · exact ⟨(r, a.2), by simp, h⟩
      · exact ⟨(s, b.2), by simp, h⟩
      · exact ⟨(t, c.2), by simp, h⟩
    all_goals simp only [moment_cons, moment_nil]; grind
  | a :: b :: c :: d :: rest =>
    obtain ⟨r, s, t, u, hn, hl, hx, hy⟩ := four_direction a.2 b.2 c.2 d.2
    refine ⟨(r, a.2) :: (s, b.2) :: (t, c.2) :: (u, d.2) ::
      (rest.map fun q => (0, q.2)), ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.map_map, Function.comp_def]
    · rcases hn with h | h | h | h
      · exact ⟨(r, a.2), by simp, h⟩
      · exact ⟨(s, b.2), by simp, h⟩
      · exact ⟨(t, c.2), by simp, h⟩
      · exact ⟨(u, d.2), by simp, h⟩
    all_goals
      simp only [moment_cons, zero_moment]
      grind

private theorem pair_perturbation (xs ds : List (Rat × (Int × Int)))
    (h : ds.map Prod.snd = xs.map Prod.snd) :
    ∃ ps : List Perturbation, current ps = xs ∧ direction ps = ds := by
  induction xs generalizing ds with
  | nil =>
    have he : ds = [] := by simpa using h
    subst ds
    exact ⟨[], rfl, rfl⟩
  | cons q xs ih =>
    cases ds with
    | nil => simp at h
    | cons r ds =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨p, hp, hd⟩ := ih ds h.2
      rcases q with ⟨w, a⟩
      rcases r with ⟨d, b⟩
      have hb : b = a := h.1
      subst b
      exact ⟨((w, d), a) :: p, by simp [current, ← hp], by simp [direction, ← hd]⟩

/-- Weighted planar support reduction preserves the three affine moments. For an arbitrary
cost on the lattice, one of the two signs of every dependence has nonpositive cost slope. -/
theorem caratheodory (E : Int × Int → Nat) (xs : List (Rat × (Int × Int)))
    (hw : ∀ q ∈ xs, 0 ≤ q.1) :
    ∃ ys, IndependentSupport ys ∧
      (∀ q ∈ ys, 0 ≤ (q : Rat × (Int × Int)).1) ∧
      (∀ q ∈ ys, q.2 ∈ xs.map Prod.snd) ∧
      moment (fun _ => 1) ys = moment (fun _ => 1) xs ∧
      moment (fun p => p.1) ys = moment (fun p => p.1) xs ∧
      moment (fun p => p.2) ys = moment (fun p => p.2) xs ∧
      moment (fun p => E p) ys ≤ moment (fun p => E p) xs := by
  classical
  induction n : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases hi : IndependentSupport xs
    · exact ⟨xs, hi, hw, fun _ hq => List.mem_map_of_mem hq, rfl, rfl, rfl, Rat.le_refl⟩
    obtain ⟨ds, he, hn, hm, hx, hy⟩ := exists_direction xs hi
    obtain ⟨ps, hp, hd⟩ := pair_perturbation xs ds he
    have hn' : ∃ q ∈ ps, q.1.2 ≠ 0 := by
      obtain ⟨q, hq, hqz⟩ := hn
      rw [← hd] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨p, hp, hqz⟩
    obtain ⟨ys, hlen, hyn, hsub, hmass, hmx, hmy, hcost⟩ :=
      eliminate E ps (by rwa [hp]) hn' (by rwa [hd]) (by rwa [hd]) (by rwa [hd])
    rw [hp, n] at hlen
    obtain ⟨zs, hzs, hzn, hzsub, hzm, hzx, hzy, hzc⟩ := ih ys.length hlen ys hyn rfl
    refine ⟨zs, hzs, hzn, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hmem
      obtain ⟨q, hq, he⟩ := List.mem_map.mp (hzsub p hmem)
      rw [← he, ← hp]
      exact hsub q hq
    · rw [hzm, hmass, hp]
    · rw [hzx, hmx, hp]
    · rw [hzy, hmy, hp]
    · rw [← hp]
      exact Rat.le_trans hzc hcost

end ReeveTails.Planar
