import LeanProofs.Research.GaugePhase.Graph

namespace LeanProofs.GaugePhase

private theorem sum_add (xs : List ι) (f g : ι → Rat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => simp [sum, Rat.add_zero]
  | cons i xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at ih ⊢
    grind

private theorem sum_sub (xs : List ι) (f g : ι → Rat) :
    sum xs (fun i => f i - g i) = sum xs f - sum xs g := by
  induction xs with
  | nil => simp [sum, Rat.sub_self]
  | cons i xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at ih ⊢
    grind

private theorem sum_mono (xs : List ι) (f g : ι → Rat) (h : ∀ i, f i ≤ g i) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => simp [sum]
  | cons i xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at ih ⊢
    specialize h i
    grind

private theorem total_zero : total (fun _ : Cells n => 0) = 0 := by
  unfold total
  induction List.finRange n with
  | nil => rfl
  | cons i is ih => simpa [sum, Rat.zero_add] using ih

private def point (a : Cells n) (x : Rat) (i : Cells n) : Rat :=
  if i = a then x else 0

private def subtractAt (w : Cells n → Rat) (a : Cells n) (x : Rat) : Cells n → Rat :=
  fun i => w i - point a x i

private theorem total_point (a : Cells n) (x : Rat) : total (point a x) = x := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rw [total, List.finRange_succ]
    simp only [sum, List.map_cons, List.sum_cons, List.map_map]
    refine Fin.cases ?_ (fun b => ?_) a
    · simp only [point, ite_true, Fin.succ_ne_zero, ite_false, Function.comp_def]
      rw [show ((List.finRange n).map fun _ => (0 : Rat)).sum = 0 from total_zero]
      exact Rat.add_zero x
    · have hb : (0 : Fin (n + 1)) ≠ b.succ := Ne.symm (Fin.succ_ne_zero b)
      have hbTotal := ih b
      change (List.map (fun i => if i = b then x else 0) (List.finRange n)).sum = x at hbTotal
      simpa [point, hb, Rat.zero_add, Function.comp_def] using hbTotal

private def mask (w : Cells n → Rat) (s : Pattern n) (i : Cells n) : Rat :=
  if s i then w i else 0

private theorem weight_mask (w : Cells n → Rat) (s : Pattern n) :
    weight w s = total (mask w s) := by
  unfold weight
  congr 1
  funext i
  cases h : s i <;> simp [Pattern.loss, mask, h]

private theorem weight_mono {w : Cells n → Rat} {s t : Pattern n}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, s i = true → t i = true) :
    weight w s ≤ weight w t := by
  rw [weight_mask, weight_mask]
  apply sum_mono
  intro i
  cases hs : s i
  · cases ht : t i <;> simp [mask, hs, ht, hw i]
  · simp [mask, hs, h i hs]

private def union (s t : Pattern n) : Pattern n := fun i => s i || t i

private def inter (s t : Pattern n) : Pattern n := fun i => s i && t i

private def erase (s : Pattern n) (a : Cells n) : Pattern n :=
  fun i => if i = a then false else s i

private theorem weight_union_inter (w : Cells n → Rat) (s t : Pattern n) :
    weight w s + weight w t = weight w (union s t) + weight w (inter s t) := by
  simp only [weight_mask, total, ← sum_add]
  congr 1
  funext i
  cases hs : s i <;> cases ht : t i <;> simp [mask, union, inter, hs, ht, Rat.zero_add, Rat.add_zero]

private theorem weight_erase (w : Cells n → Rat) (s : Pattern n) (a : Cells n) :
    weight w s = weight w (erase s a) + (if s a then w a else 0) := by
  rw [weight_mask, weight_mask, ← total_point a (if s a then w a else 0)]
  unfold total
  rw [← sum_add]
  congr 1
  funext i
  by_cases hi : i = a
  · subst i
    simp [mask, erase, point, Rat.zero_add]
  · simp [mask, erase, point, hi, Rat.add_zero]

private theorem weight_sub_point (w : Cells n → Rat) (s : Pattern n) (a : Cells n)
    (x : Rat) :
    weight (subtractAt w a x) s = weight w s - (if s a then x else 0) := by
  rw [weight_mask, weight_mask, ← total_point a (if s a then x else 0)]
  unfold total
  rw [← sum_sub]
  congr 1
  funext i
  by_cases hi : i = a
  · subst i
    cases hs : s a <;> simp [subtractAt, mask, point, hs, Rat.sub_self]
  · cases hs : s i <;> simp [subtractAt, mask, point, hi, hs, Rat.sub_self]

private theorem weight_single (w : Cells n → Rat) (a : Cells n) :
    weight w (fun i => decide (i = a)) = w a := by
  rw [weight_mask, ← total_point a (w a)]
  congr 1
  funext i
  by_cases hi : i = a <;> simp [mask, point, hi]

private theorem weight_false (w : Cells n → Rat) :
    weight w (fun _ => false) = 0 := by
  rw [weight_mask]
  exact total_zero

private theorem weight_le_total (w : Cells n → Rat) (hw : ∀ i, 0 ≤ w i) (s : Pattern n) :
    weight w s ≤ total w := by
  rw [weight_mask]
  apply sum_mono
  intro i
  cases hs : s i <;> simp [mask, hs, hw]

private abbrev Edges (n : Nat) := List (Cells n × Cells n)

private def adjacent (es : Edges n) (i j : Cells n) : Bool := decide ((i, j) ∈ es)

private def neighbors (A : Cells n → Cells n → Bool) (s : Pattern n) (j : Cells n) : Bool :=
  decide (∃ i, s i = true ∧ A i j = true)

private theorem neighbors_cons (es : Edges n) (a b : Cells n) (s : Pattern n) :
    neighbors (adjacent ((a, b) :: es)) s =
      fun j => neighbors (adjacent es) s j || (s a && decide (j = b)) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [neighbors, adjacent, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
    List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, ⟨h, rfl⟩ | h⟩
    · exact Or.inr ⟨h ▸ hi, rfl⟩
    · exact Or.inl ⟨i, hi, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨ha, rfl⟩)
    · exact ⟨i, hi, Or.inr h⟩
    · exact ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩

private theorem neighbors_mono {A : Cells n → Cells n → Bool} {s t : Pattern n}
    (h : ∀ i, s i = true → t i = true) :
    ∀ j, neighbors A s j = true → neighbors A t j = true := by
  intro j
  simp only [neighbors, decide_eq_true_eq]
  rintro ⟨i, hi, ha⟩
  exact ⟨i, h i hi, ha⟩

private theorem neighbors_union (A : Cells n → Cells n → Bool) (s t : Pattern n) :
    neighbors A (union s t) = union (neighbors A s) (neighbors A t) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [neighbors, union, decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hs | ht, hij⟩
    · exact Or.inl ⟨i, hs, hij⟩
    · exact Or.inr ⟨i, ht, hij⟩
  · rintro (⟨i, hs, hij⟩ | ⟨i, ht, hij⟩)
    · exact ⟨i, Or.inl hs, hij⟩
    · exact ⟨i, Or.inr ht, hij⟩

private theorem neighbors_inter_subset (A : Cells n → Cells n → Bool) (s t : Pattern n) :
    ∀ j, neighbors A (inter s t) j = true →
      inter (neighbors A s) (neighbors A t) j = true := by
  intro j
  simp only [neighbors, inter, decide_eq_true_eq, Bool.and_eq_true]
  rintro ⟨i, ⟨hs, ht⟩, hij⟩
  exact ⟨⟨i, hs, hij⟩, ⟨i, ht, hij⟩⟩

private def deficit (es : Edges n) (r c : Cells n → Rat) (s : Pattern n) : Rat :=
  weight r s - weight c (neighbors (adjacent es) s)

private theorem deficit_supermodular (es : Edges n) (r c : Cells n → Rat)
    (hc : ∀ j, 0 ≤ c j) (s t : Pattern n) :
    deficit es r c s + deficit es r c t ≤
      deficit es r c (union s t) + deficit es r c (inter s t) := by
  have h := weight_mono hc (neighbors_inter_subset (adjacent es) s t)
  have hr := weight_union_inter r s t
  have hc' := weight_union_inter c (neighbors (adjacent es) s) (neighbors (adjacent es) t)
  rw [← neighbors_union] at hc'
  unfold deficit
  grind

private def patterns : (n : Nat) → List (Pattern n)
  | 0 => [fun _ => false]
  | n + 1 => (patterns n).flatMap fun t => [Fin.cases false t, Fin.cases true t]

private theorem mem_patterns (s : Pattern n) : s ∈ patterns n := by
  induction n with
  | zero =>
    have h : s = fun _ => false := funext fun i => Fin.elim0 i
    simp [patterns, h]
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨fun i => s i.succ, ih _, ?_⟩
    have h : s = Fin.cases (s 0) (fun i => s i.succ) := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    cases h0 : s 0
    · exact List.mem_cons.mpr (Or.inl (h0 ▸ h))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (h0 ▸ h))))

private def maximum (xs : List Rat) : Rat := xs.foldr max 0

private theorem maximum_le (xs : List Rat) {b : Rat} (hb : 0 ≤ b)
    (h : ∀ x ∈ xs, x ≤ b) : maximum xs ≤ b := by
  induction xs with
  | nil => exact hb
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    change max x (maximum xs) ≤ b
    rw [Rat.max_def]
    split <;> assumption

private theorem le_maximum (xs : List Rat) {x : Rat} (hx : x = 0 ∨ x ∈ xs) :
    x ≤ maximum xs := by
  induction xs with
  | nil =>
    rcases hx with rfl | hx
    · exact Rat.le_refl
    · cases hx
  | cons y ys ih =>
    change x ≤ max y (maximum ys)
    rw [Rat.max_def]
    rcases hx with rfl | hx
    · have h := ih (Or.inl rfl)
      split <;> grind
    · rcases List.mem_cons.mp hx with rfl | hx
      · split <;> grind
      · have h := ih (Or.inr hx)
        split <;> grind

private def demand (es : Edges n) (r c : Cells n → Rat) (a b : Cells n)
    (s : Pattern n) : Rat :=
  if s a && !neighbors (adjacent es) s b then deficit es r c s else 0

private def allocation (es : Edges n) (r c : Cells n → Rat) (a b : Cells n) : Rat :=
  maximum ((patterns n).map (demand es r c a b))

private theorem allocation_nonneg (es : Edges n) (r c : Cells n → Rat) (a b : Cells n) :
    0 ≤ allocation es r c a b :=
  le_maximum _ (Or.inl rfl)

private theorem demand_le_allocation (es : Edges n) (r c : Cells n → Rat)
    (a b : Cells n) (s : Pattern n) : demand es r c a b s ≤ allocation es r c a b :=
  le_maximum _ (Or.inr (List.mem_map.mpr ⟨s, mem_patterns s, rfl⟩))

private theorem allocation_le (es : Edges n) (r c : Cells n → Rat) (a b : Cells n)
    {y : Rat} (hy : 0 ≤ y)
    (h : ∀ s, s a = true → neighbors (adjacent es) s b = false → deficit es r c s ≤ y) :
    allocation es r c a b ≤ y := by
  apply maximum_le _ hy
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  by_cases hs : s a = true
  · cases hb : neighbors (adjacent es) s b
    · simpa [demand, hs, hb] using h s hs hb
    · simpa [demand, hb] using hy
  · simpa [demand, hs] using hy

private abbrev HasHall (es : Edges n) (r c : Cells n → Rat) : Prop :=
  ∀ s : Pattern n, weight r s ≤ weight c (neighbors (adjacent es) s)

private theorem neighbors_cons_unchanged (es : Edges n) (a b : Cells n) (s : Pattern n)
    (h : s a = false ∨ neighbors (adjacent es) s b = true) :
    neighbors (adjacent ((a, b) :: es)) s = neighbors (adjacent es) s := by
  rw [neighbors_cons]
  funext j
  rcases h with h | h
  · simp [h]
  · by_cases hj : j = b <;> simp_all

private theorem deficit_nonpos (es : Edges n) (r c : Cells n → Rat) (a b : Cells n)
    (hall : HasHall ((a, b) :: es) r c) (s : Pattern n)
    (h : s a = false ∨ neighbors (adjacent es) s b = true) :
    deficit es r c s ≤ 0 := by
  have hs := hall s
  rw [neighbors_cons_unchanged es a b s h] at hs
  unfold deficit
  grind

private theorem allocation_bounds (es : Edges n) (r c : Cells n → Rat) (a b : Cells n)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hall : HasHall ((a, b) :: es) r c) :
    allocation es r c a b ≤ r a ∧ allocation es r c a b ≤ c b := by
  constructor
  · apply allocation_le es r c a b (hr a)
    intro s hs _
    have hHall := hall (erase s a)
    rw [neighbors_cons_unchanged es a b (erase s a) (Or.inl (by simp [erase]))] at hHall
    have hSubset : ∀ i, erase s a i = true → s i = true := by
      intro i
      by_cases hi : i = a <;> simp [erase, hi]
    have hMono := weight_mono hc (neighbors_mono (A := adjacent es) hSubset)
    have hWeight := weight_erase r s a
    simp only [hs, ite_true] at hWeight
    unfold deficit
    grind
  · apply allocation_le es r c a b (hc b)
    intro s hs hb
    have hWeight := weight_erase c (neighbors (adjacent ((a, b) :: es)) s) b
    have hErase : erase (neighbors (adjacent ((a, b) :: es)) s) b =
        neighbors (adjacent es) s := by
      rw [neighbors_cons]
      funext j
      by_cases hj : j = b <;> simp [erase, hj, hb]
    have hMem : neighbors (adjacent ((a, b) :: es)) s b = true := by
      simp [neighbors_cons, hs]
    rw [hErase, hMem] at hWeight
    simp only [ite_true] at hWeight
    have hHall := hall s
    unfold deficit
    grind

-- Uncrossing pairs a cut requiring the deleted edge with a cut that loses column capacity.
private theorem allocation_le_slack (es : Edges n) (r c : Cells n → Rat) (a b : Cells n)
    (hc : ∀ j, 0 ≤ c j) (hall : HasHall ((a, b) :: es) r c) (t : Pattern n)
    (ht : t a = false) (hbt : neighbors (adjacent es) t b = true) :
    allocation es r c a b ≤ -deficit es r c t := by
  have htDef := deficit_nonpos es r c a b hall t (Or.inl ht)
  apply allocation_le es r c a b (by grind)
  intro s _ _
  have hUnion : neighbors (adjacent es) (union s t) b = true := by
    simp [neighbors_union, union, hbt]
  have hInter : inter s t a = false := by
    simp [inter, ht]
  have hu := deficit_nonpos es r c a b hall (union s t) (Or.inr hUnion)
  have hi := deficit_nonpos es r c a b hall (inter s t) (Or.inl hInter)
  have h := deficit_supermodular es r c hc s t
  grind

private theorem hall_subtractAt (es : Edges n) (r c : Cells n → Rat) (a b : Cells n)
    (hc : ∀ j, 0 ≤ c j) (hall : HasHall ((a, b) :: es) r c) :
    HasHall es (subtractAt r a (allocation es r c a b))
      (subtractAt c b (allocation es r c a b)) := by
  intro s
  rw [weight_sub_point, weight_sub_point]
  cases ha : s a <;> cases hb : neighbors (adjacent es) s b
  · have h := deficit_nonpos es r c a b hall s (Or.inl ha)
    simp only [Bool.false_eq_true, ite_false]
    unfold deficit at h
    grind
  · have h := allocation_le_slack es r c a b hc hall s ha hb
    simp only [Bool.false_eq_true, ite_false, ite_true]
    unfold deficit at h
    grind
  · have h := demand_le_allocation es r c a b s
    simp only [demand, ha, hb, Bool.not_false, Bool.true_and, ite_true] at h
    simp only [Bool.false_eq_true, ite_false, ite_true]
    unfold deficit at h
    grind
  · have h := deficit_nonpos es r c a b hall s (Or.inr hb)
    simp only [ite_true]
    unfold deficit at h
    grind

private theorem subtractAt_nonneg (w : Cells n → Rat) (a : Cells n) (x : Rat)
    (hw : ∀ i, 0 ≤ w i) (hx : x ≤ w a) (i : Cells n) : 0 ≤ subtractAt w a x i := by
  by_cases hi : i = a
  · subst i
    simpa [subtractAt, point] using (Rat.le_iff_sub_nonneg x (w a)).mp hx
  · simp [subtractAt, point, hi]
    exact (Rat.le_iff_sub_nonneg 0 (w i)).mp (hw i)

private theorem total_subtractAt (w : Cells n → Rat) (a : Cells n) (x : Rat) :
    total (subtractAt w a x) = total w - x := by
  unfold subtractAt total
  rw [sum_sub]
  change total w - total (point a x) = total w - x
  rw [total_point]

private theorem point_swap (a b i j : Cells n) (x : Rat) :
    point b (point a x i) j = point a (point b x j) i := by
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [point, hi, hj]

private theorem point_nonneg (a i : Cells n) {x : Rat} (hx : 0 ≤ x) :
    0 ≤ point a x i := by
  by_cases hi : i = a <;> simp [point, hi, hx]

private def solve : Edges n → (Cells n → Rat) → (Cells n → Rat) → Cells n → Cells n → Rat
  | [], _, _, _, _ => 0
  | (a, b) :: es, r, c, i, j =>
    let x := allocation es r c a b
    solve es (subtractAt r a x) (subtractAt c b x) i j + point b (point a x i) j

private theorem solve_spec (es : Edges n) (r c : Cells n → Rat)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hMass : total r = total c)
    (hall : HasHall es r c) :
    (∀ i j, 0 ≤ solve es r c i j) ∧
    (∀ i j, adjacent es i j = false → solve es r c i j = 0) ∧
    (∀ i, total (solve es r c i) = r i) ∧
    (∀ j, total (fun i => solve es r c i j) = c j) := by
  induction es generalizing r c with
  | nil =>
    have hNeighbor (s : Pattern n) : neighbors (adjacent []) s = fun _ => false := by
      funext j
      simp [neighbors, adjacent]
    have hrZero (i : Cells n) : r i = 0 := by
      have h := hall (fun k => decide (k = i))
      rw [weight_single, hNeighbor, weight_false] at h
      exact Rat.le_antisymm h (hr i)
    have hTotal : total r = 0 :=
      (congrArg total (funext hrZero)).trans total_zero
    have hcZero (j : Cells n) : c j = 0 := by
      have h := weight_le_total c hc (fun k => decide (k = j))
      rw [weight_single, ← hMass, hTotal] at h
      exact Rat.le_antisymm h (hc j)
    refine ⟨fun _ _ => Rat.le_refl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro i
      exact total_zero.trans (hrZero i).symm
    · intro j
      exact total_zero.trans (hcZero j).symm
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    let x := allocation es r c a b
    have hx : 0 ≤ x := allocation_nonneg es r c a b
    obtain ⟨hra, hcb⟩ := allocation_bounds es r c a b hr hc hall
    have hMass' : total (subtractAt r a x) = total (subtractAt c b x) := by
      rw [total_subtractAt, total_subtractAt, hMass]
    obtain ⟨hNonneg, hSupport, hRows, hCols⟩ :=
      ih (subtractAt r a x) (subtractAt c b x)
        (subtractAt_nonneg r a x hr hra) (subtractAt_nonneg c b x hc hcb)
        hMass' (hall_subtractAt es r c a b hc hall)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      exact Rat.add_nonneg (hNonneg i j) (point_nonneg b j (point_nonneg a i hx))
    · intro i j hij
      have h := decide_eq_false_iff_not.mp hij
      have hTail : adjacent es i j = false :=
        decide_eq_false_iff_not.mpr fun ht => h (List.mem_cons_of_mem _ ht)
      have hEdge : ¬ (i = a ∧ j = b) := by
        rintro ⟨rfl, rfl⟩
        exact h (List.mem_cons_self ..)
      simp only [solve]
      rw [hSupport i j hTail, Rat.zero_add]
      by_cases hia : i = a <;> by_cases hjb : j = b <;>
        simp_all [point, x]
    · intro i
      change total (fun j => solve es (subtractAt r a x) (subtractAt c b x) i j +
        point b (point a x i) j) = r i
      rw [total, sum_add]
      change total (solve es (subtractAt r a x) (subtractAt c b x) i) +
        total (point b (point a x i)) = r i
      rw [hRows i, total_point]
      exact Rat.sub_add_cancel
    · intro j
      change total (fun i => solve es (subtractAt r a x) (subtractAt c b x) i j +
        point b (point a x i) j) = c j
      simp only [point_swap a b _ j x]
      rw [total, sum_add]
      change total (fun i => solve es (subtractAt r a x) (subtractAt c b x) i j) +
        total (point a (point b x j)) = c j
      rw [hCols j, total_point]
      exact Rat.sub_add_cancel

private def edgesOf (A : Cells n → Cells n → Bool) : Edges n :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (A i)).map fun j => (i, j)

private theorem adjacent_edgesOf (A : Cells n → Cells n → Bool) :
    adjacent (edgesOf A) = A := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent, edgesOf, decide_eq_true_eq, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨i, j, h, rfl, rfl⟩

/-- Weighted Hall sufficiency for a finite Boolean adjacency matrix and equal rational marginals. -/
theorem transport_of_hall (A : Cells n → Cells n → Bool) (w : Cells n → Rat)
    (hw : ∀ i, 0 ≤ w i)
    (hall : ∀ s : Pattern n, weight w s ≤
      weight w (fun j => decide (∃ i, s i = true ∧ A i j = true))) :
    ∃ f : Cells n → Cells n → Rat, (∀ i j, 0 ≤ f i j) ∧
      (∀ i j, A i j = false → f i j = 0) ∧
      (∀ i, total (f i) = w i) ∧ (∀ j, total (fun i => f i j) = w j) := by
  have h : HasHall (edgesOf A) w w := by
    intro s
    rw [adjacent_edgesOf]
    exact hall s
  have spec := solve_spec (edgesOf A) w w hw hw rfl h
  rw [adjacent_edgesOf] at spec
  exact ⟨solve (edgesOf A) w w, spec⟩

end LeanProofs.GaugePhase
