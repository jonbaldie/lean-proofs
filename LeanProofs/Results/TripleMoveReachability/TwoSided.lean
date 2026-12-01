import LeanProofs.Results.TripleMoveReachability.OrderedSchedule
import LeanProofs.Results.TripleMoveReachability.ListUnitPath

namespace LeanProofs.TripleMoves

open BufferSafety

private def VisitLE (c : Nat → Int) (i j : Nat) : Prop :=
  (c i < 0 ∧ 0 ≤ c j) ∨
    ((c i < 0 ↔ c j < 0) ∧
      (c j < c i ∨ c i = c j ∧ ((c i < 0 ∧ j ≤ i) ∨ (0 ≤ c i ∧ i ≤ j))))

private instance (c : Nat → Int) (i j : Nat) : Decidable (VisitLE c i j) := by
  unfold VisitLE
  infer_instance

private theorem visit_trans (h : VisitLE c i j) (h' : VisitLE c j k) : VisitLE c i k := by
  unfold VisitLE at *
  omega

private theorem visit_total (c : Nat → Int) (i j : Nat) : VisitLE c i j ∨ VisitLE c j i := by
  unfold VisitLE
  omega

private theorem visit_antisymm (h : VisitLE c i j) (h' : VisitLE c j i) : i = j := by
  unfold VisitLE at *
  omega

private def visitOrder (c : Nat → Int) (n : Nat) : List Nat :=
  (List.range n).mergeSort fun i j => decide (VisitLE c i j)

private theorem visit_mem (c : Nat → Int) (n i : Nat) : i ∈ visitOrder c n ↔ i < n := by
  simp [visitOrder]

private theorem visit_rank (hi : i < n) (hj : j < n) (hne : i ≠ j) (h : VisitLE c i j) :
    (visitOrder c n).idxOf i < (visitOrder c n).idxOf j := by
  let order := visitOrder c n
  have hii : order.idxOf i < order.length := List.idxOf_lt_length_of_mem ((visit_mem c n i).mpr hi)
  have hjj : order.idxOf j < order.length := List.idxOf_lt_length_of_mem ((visit_mem c n j).mpr hj)
  have ei := List.getElem_idxOf hii
  have ej := List.getElem_idxOf hjj
  have hp : order.Pairwise (fun i j => decide (VisitLE c i j)) :=
    List.pairwise_mergeSort (fun _ _ _ a b => by simpa using visit_trans (of_decide_eq_true a) (of_decide_eq_true b))
      (fun i j => by simpa using visit_total c i j) _
  change order.idxOf i < order.idxOf j
  apply Classical.byContradiction
  intro hrank
  have hneq : order.idxOf i ≠ order.idxOf j := by
    intro he
    have ei' : order[order.idxOf i]? = some i := by rw [List.getElem?_eq_getElem hii, ei]
    have ej' : order[order.idxOf j]? = some j := by rw [List.getElem?_eq_getElem hjj, ej]
    rw [he, ej'] at ei'
    exact hne (Option.some.inj ei'.symm)
  have hv := (List.pairwise_iff_getElem.mp hp) _ _ hjj hii (by omega)
  rw [ei, ej] at hv
  exact hne (visit_antisymm h (of_decide_eq_true hv))

private def High (c : Nat → Int) (n cut i : Nat) : Prop :=
  if 0 < c i then (visitOrder c n).idxOf i < cut else ¬ (visitOrder c n).idxOf i < cut

private theorem flat_ties (c : Nat → Int) (n cut j : Nat)
    (ha : c j ≠ 0) (hb : c (j+1) ≠ 0) (hc : c (j+2) ≠ 0) (hn : j+2 < n)
    (hmean : curvature c j = 0) :
    (High c n cut (j+1) → High c n cut j ∨ High c n cut (j+2)) ∧
    (¬ High c n cut (j+1) → ¬ High c n cut j ∨ ¬ High c n cut (j+2)) := by
  let b := j+1
  have rank (i k : Nat) (hi : i < n) (hk : k < n) (hne : i ≠ k) (h : VisitLE c i k) :=
    visit_rank hi hk hne h
  have loHigh (i : Nat) (hi : i < n) (hne : i ≠ b) (h : c i < c b) (hz : c i ≠ 0)
      (hs : c b < 0) (hh : High c n cut b) : High c n cut i := by
    have hr := rank b i (by omega) hi hne.symm (by unfold VisitLE; omega)
    simp [High, show ¬ 0 < c b by omega, show ¬ 0 < c i by omega] at hh ⊢
    omega
  have hiHigh (i : Nat) (hi : i < n) (hne : i ≠ b) (h : c b < c i)
      (hs : 0 < c b) (hh : High c n cut b) : High c n cut i := by
    have hr := rank i b hi (by omega) hne (by unfold VisitLE; omega)
    simp [High, hs, show 0 < c i by omega] at hh ⊢
    omega
  have someLow (i k : Nat) (hi : i < n) (hk : k < n) (hne : i ≠ b) (hne' : k ≠ b)
      (hl : c i < c b) (hr : c b < c k) (hzi : c i ≠ 0) (hzk : c k ≠ 0)
      (hh : ¬ High c n cut b) : ¬ High c n cut i ∨ ¬ High c n cut k := by
    by_cases hp : 0 < c b
    · have hkp : 0 < c k := by omega
      by_cases hip : 0 < c i
      · have hbi := rank b i (by omega) hi hne.symm (by unfold VisitLE; omega)
        simp [High, hp, hip, hkp] at hh ⊢
        omega
      · have hik := rank i k hi hk (by intro h; subst k; omega) (by unfold VisitLE; omega)
        simp [High, hp, hip, hkp] at hh ⊢
        omega
    · have hip : ¬ 0 < c i := by omega
      by_cases hkp : 0 < c k
      · have hik := rank i k hi hk (by intro h; subst k; omega) (by unfold VisitLE; omega)
        simp [High, hp, hip, hkp] at hh ⊢
        omega
      · have hkb := rank k b hk (by omega) hne' (by unfold VisitLE; omega)
        simp [High, hp, hip, hkp] at hh ⊢
        omega
  change c j - 2 * c b + c (j+2) = 0 at hmean
  change c b ≠ 0 at hb
  change (High c n cut b → _) ∧ (¬ High c n cut b → _)
  rcases (show c j < c b ∨ c b < c j ∨ c j = c b by omega) with hl | hl | hl
  · have hr : c b < c (j+2) := by omega
    refine ⟨?_, someLow _ _ (by omega) hn (by dsimp [b]; omega) (by dsimp [b]; omega) hl hr ha hc⟩
    intro h
    by_cases hs : 0 < c b
    · exact .inr (hiHigh _ hn (by dsimp [b]; omega) hr hs h)
    · exact .inl (loHigh _ (by omega) (by dsimp [b]; omega) hl ha (by omega) h)
  · have hr : c (j+2) < c b := by omega
    refine ⟨?_, fun h => (someLow _ _ hn (by omega) (by dsimp [b]; omega)
      (by dsimp [b]; omega) hr hl hc ha h).symm⟩
    intro h
    by_cases hs : 0 < c b
    · exact .inl (hiHigh _ (by omega) (by dsimp [b]; omega) hl hs h)
    · exact .inr (loHigh _ hn (by dsimp [b]; omega) hr hc (by omega) h)
  · have hr : c (j+2) = c b := by omega
    have hjb : j < b := by dsimp [b]; omega
    have hbj : b < j+2 := by dsimp [b]; omega
    by_cases hs : 0 < c b
    · have hL := rank j b (by omega) (by omega) (by omega) (by unfold VisitLE; omega)
      have hR := rank b (j+2) (by omega) hn (by omega) (by unfold VisitLE; omega)
      simp only [High, hl, hr, hs, ite_true]
      exact ⟨fun h => .inl (by omega), fun h => .inr (by omega)⟩
    · have hL := rank b j (by omega) (by omega) (by omega) (by unfold VisitLE; omega)
      have hR := rank (j+2) b hn (by omega) (by omega) (by unfold VisitLE; omega)
      simp only [High, hl, hr, hs, ite_false]
      exact ⟨fun h => .inl (by omega), fun h => .inr (by omega)⟩

private theorem integer_margin {D base z u v w : Int}
    (hD : 0 < D) (hbase : 0 ≤ base)
    (hu : -D ≤ u ∧ u ≤ D) (hv : -D ≤ v ∧ v ≤ D) (hw : -D ≤ w ∧ w ≤ D)
    (hrow : 2 * (D * z) = base + u - 2*v + w)
    (hflat : base = 0 → u = -D → v = D → w = -D → False) : -1 ≤ z := by
  apply Classical.byContradiction
  intro h
  have hm := Int.mul_le_mul_of_nonneg_left (show z ≤ -2 by omega) (show 0 ≤ D by omega)
  rw [Int.mul_comm D (-2)] at hm
  exact hflat (by omega) (by omega) (by omega) (by omega)

private theorem integer_no_margin {D base z err : Int}
    (hD : 0 < D) (hbase : 0 ≤ base) (herr : -D ≤ err)
    (hrow : 2 * (D * z) = base + err) : 0 ≤ z := by
  apply Classical.byContradiction
  intro h
  have hm := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ D by omega)
  rw [Int.mul_comm D (-1)] at hm
  omega

/-- Only entries at which a move can be centered need a unit of padding. -/
def twoSidedMargin (n j : Nat) : Int := if 0 < j ∧ j+1 < n then 1 else 0

private theorem ordered_safe_low (g : Grid c) (hc : Padded n c) (t cut : Nat) (ht : t ≤ g.last)
    (j : Nat) (hj : j < n) (x lo : Int) (s : Int) (hs : s = 1 ∨ s = -1)
    (hends : 0 ≤ s * (x-lo) ∧ 0 ≤ s * (x + curvature c j-lo)) :
    -twoSidedMargin n j ≤ s * (x + curvature (g.orderedState (visitOrder c n) t cut) j-lo) := by
  have hm : -twoSidedMargin n j ≤ 0 := by unfold twoSidedMargin; split <;> omega
  by_cases h₀ : t = 0
  · subst t
    rw [g.ordered_zero, curvature_zero, Int.add_zero]
    exact Int.le_trans hm hends.1
  by_cases h₁ : t = g.last
  · subst t
    rw [g.ordered_last]
    exact Int.le_trans hm hends.2
  let q := g.orderedState (visitOrder c n) t cut
  change -twoSidedMargin n j ≤ s * (x + curvature q j-lo)
  let D : Int := g.last
  let T : Int := t
  let base := 2 * ((D-T) * (s * (x-lo)) + T * (s * (x + curvature c j-lo)))
  let e := fun i => 2 * (D * q i - T * c i)
  have hT : 0 < T := by dsimp [T]; omega
  have hDT : 0 < D-T := by dsimp [D, T]; omega
  have hD : 0 < D := by omega
  have A := Int.mul_nonneg (Int.le_of_lt hDT) hends.1
  have B := Int.mul_nonneg (Int.le_of_lt hT) hends.2
  have hbase : 0 ≤ base := by dsimp only [base]; omega
  have hflat (hz : base = 0) : curvature c j = 0 := by
    have ha : (D-T) * (s * (x-lo)) = 0 := by dsimp only [base] at hz; omega
    have hb : T * (s * (x + curvature c j-lo)) = 0 := by dsimp only [base] at hz; omega
    have ha' := (Int.mul_eq_zero.mp ha).resolve_left (by omega)
    have hb' := (Int.mul_eq_zero.mp hb).resolve_left (by omega)
    rcases hs with rfl | rfl <;> simp at ha' hb' <;> omega
  have hbnd (i : Nat) : (-D ≤ e i ∧ e i ≤ D) ∧
      (e i = -D → ¬ High c n cut i) ∧ (e i = D → High c n cut i) :=
    signedRound_bounds D (g.period i) T (c i) _ hD (g.period_pos i) (g.scale i)
  have ez (i : Nat) (hz : c i = 0) : e i = 0 := by
    simp [e, q, hz, g.orderedState_zero_at _ _ _ _ hz]
  have hh (hz : base = 0) (a : e j = -D) (b : e (j+1) = D) (d : e (j+2) = -D) : False := by
    have nz₁ : c j ≠ 0 := fun h => by have := ez j h; omega
    have nz₂ : c (j+1) ≠ 0 := fun h => by have := ez (j+1) h; omega
    have nz₃ : c (j+2) ≠ 0 := fun h => by have := ez (j+2) h; omega
    have hidx : j+2 < n := by
      apply Classical.byContradiction
      intro h
      exact nz₃ (hc _ (.inr (by omega)))
    exact ((flat_ties c n cut j nz₁ nz₂ nz₃ hidx (hflat hz)).1 ((hbnd _).2.2 b)).elim
      ((hbnd _).2.1 a) ((hbnd _).2.1 d)
  have hl (hz : base = 0) (a : e j = D) (b : e (j+1) = -D) (d : e (j+2) = D) : False := by
    have nz₁ : c j ≠ 0 := fun h => by have := ez j h; omega
    have nz₂ : c (j+1) ≠ 0 := fun h => by have := ez (j+1) h; omega
    have nz₃ : c (j+2) ≠ 0 := fun h => by have := ez (j+2) h; omega
    have hidx : j+2 < n := by
      apply Classical.byContradiction
      intro h
      exact nz₃ (hc _ (.inr (by omega)))
    exact ((flat_ties c n cut j nz₁ nz₂ nz₃ hidx (hflat hz)).2 ((hbnd _).2.1 b)).elim
      (fun h => h ((hbnd _).2.2 a)) (fun h => h ((hbnd _).2.2 d))
  have hrow : 2 * (D * (s * (x + curvature q j-lo))) =
      base + s * (e j - 2 * e (j+1) + e (j+2)) := by
    rcases hs with rfl | rfl <;> dsimp only [base, e, curvature] <;> grind
  by_cases hj' : 0 < j ∧ j+1 < n
  · rw [twoSidedMargin, ite_eq_left hj']
    rcases hs with rfl | rfl
    · apply integer_margin hD hbase (hbnd j).1 (hbnd (j+1)).1 (hbnd (j+2)).1 _ hh
      omega
    · have h₁ := (hbnd j).1
      have h₂ := (hbnd (j+1)).1
      have h₃ := (hbnd (j+2)).1
      refine integer_margin hD hbase (u := -e j) (v := -e (j+1)) (w := -e (j+2))
        (by omega) (by omega) (by omega) (by omega) ?_
      intro hz a b d
      exact hl hz (by omega) (by omega) (by omega)
  · rw [twoSidedMargin, ite_eq_right hj', Int.neg_zero]
    have herr : -D ≤ s * (e j - 2 * e (j+1) + e (j+2)) := by
      have hmid := ez (j+1) (hc _ (by omega))
      have hout : e j = 0 ∨ e (j+2) = 0 := by
        rcases (show j = 0 ∨ n ≤ j+1 by omega) with h | h
        · exact .inl (ez j (hc _ (.inl (by omega))))
        · exact .inr (ez (j+2) (hc _ (.inr (by omega))))
      have hL := (hbnd j).1
      have hR := (hbnd (j+2)).1
      rcases hs with rfl | rfl <;> omega
    exact integer_no_margin hD hbase herr hrow

/-- The two-sided endpoint hull: each entry may range between its two endpoint
values, with one unit on either side at interior entries only. -/
def InPaddedHull (xs ys zs : List Int) : Prop :=
  zs.length = xs.length ∧ ∀ j, j < xs.length →
    min (xs[j]?.getD 0) (ys[j]?.getD 0) - twoSidedMargin xs.length j ≤ zs[j]?.getD 0 ∧
    zs[j]?.getD 0 ≤ max (xs[j]?.getD 0) (ys[j]?.getD 0) + twoSidedMargin xs.length j

/-- Arbitrary signed rows in the same fiber admit an unrestricted-length-minimal
path in their two-sided padded hull. The two end entries never overshoot. -/
theorem two_sided_shortest_path {xs ys : List Int}
    (hlen : xs.length = ys.length) (hsum : xs.sum = ys.sum) (hmom : moment xs = moment ys) :
    ∃ c : Nat → Int, Padded xs.length c ∧ ys = displace xs c ∧
      ListUnitPath (InPaddedHull xs ys) (mass c xs.length) xs ys ∧
      ∀ k, ListUnitPath (fun _ => True) k xs ys → mass c xs.length ≤ k := by
  obtain ⟨c, ⟨hc, hys⟩, _⟩ := exists_unique_padded_of_invariants hlen hsum hmom
  obtain ⟨g⟩ := grid_exists hc
  let order := visitOrder c xs.length
  have hnodup : order.Nodup := (List.mergeSort_perm _ _).symm.nodup List.nodup_range
  let allowed := fun q => InPaddedHull xs ys (displace xs q)
  have hp := g.ordered_schedule hc order hnodup (visit_mem c xs.length) allowed (by
    intro t ht cut
    refine ⟨displace_length _ _, ?_⟩
    intro j hj
    have hjq : j < (displace xs (g.orderedState order t cut)).length := by simpa using hj
    have hy : ys[j]?.getD 0 = xs[j] + curvature c j := by
      rw [hys]
      simp [List.getElem?_eq_getElem (show j < (displace xs c).length by simpa using hj)]
    simp only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjq, Option.getD_some,
      getElem_displace, hy]
    let x := xs[j]
    let y := x + curvature c j
    have hL := ordered_safe_low g hc t cut ht j hj x (min x y) 1 (.inl rfl) (by
      have ha : min x y ≤ x := Int.min_le_left ..
      have hb : min x y ≤ y := Int.min_le_right ..
      change 0 ≤ 1 * (x - min x y) ∧ 0 ≤ 1 * (y - min x y)
      omega)
    have hU := ordered_safe_low g hc t cut ht j hj x (max x y) (-1) (.inr rfl)
      (by
        have ha : x ≤ max x y := Int.le_max_left ..
        have hb : y ≤ max x y := Int.le_max_right ..
        change 0 ≤ -1 * (x - max x y) ∧ 0 ≤ -1 * (y - max x y)
        omega)
    simp only [Int.one_mul, Int.neg_mul] at hL hU
    change min x y - _ ≤ x + curvature (g.orderedState (visitOrder c xs.length) t cut) j ∧
      x + curvature (g.orderedState (visitOrder c xs.length) t cut) j ≤ max x y + _
    exact ⟨by omega, by omega⟩)
  exact ⟨c, hc, hys, hp.toListUnitPath_of_zero xs ys hys (fun _ h => h),
    fun _ h => h.lowerBound hc hys⟩

end LeanProofs.TripleMoves
