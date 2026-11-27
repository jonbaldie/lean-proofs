import LeanProofs.Research.FourIntervals.Length

namespace FourIntervals

open Lean.Grind Std

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [DecidableLE K]

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] in
private theorem insert_perm (x : K) (xs : List K) :
    (scalarOps.insert x xs).Perm (x :: xs) := by
  induction xs generalizing x with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [LengthOps.insert, scalarOps]
    split
    · exact (ih y).cons x
    · exact ((ih x).cons y).trans (.swap _ _ _)

private theorem insert_ordered (x : K) (xs : List K) (h : xs.Pairwise (· ≤ ·)) :
    (scalarOps.insert x xs).Pairwise (· ≤ ·) := by
  induction xs generalizing x with
  | nil => simp [LengthOps.insert]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    simp only [LengthOps.insert, scalarOps, List.pairwise_cons]
    split <;> rename_i hxy
    · refine ⟨?_, ih _ hys⟩
      intro v hv
      rcases List.mem_cons.mp ((insert_perm y ys).mem_iff.mp hv) with rfl | h
      · exact hxy
      · exact Std.le_trans hxy (hy v h)
    · refine ⟨?_, ih _ hys⟩
      intro v hv
      rcases List.mem_cons.mp ((insert_perm x ys).mem_iff.mp hv) with rfl | h
      · exact Std.le_of_lt (LinearOrder.lt_of_not_le hxy)
      · exact hy v h

private theorem sort_spec (xs : List K) :
    (scalarOps.sort xs).Perm xs ∧ (scalarOps.sort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact ⟨.nil, .nil⟩
  | cons x xs ih => exact ⟨(insert_perm x _).trans (ih.1.cons _), insert_ordered x _ ih.2⟩

omit [Field K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [DecidableLE K] in
private theorem sorted_cut (p : K → Bool) (down : ∀ {x y : K}, x ≤ y → p y → p x)
    {xs : List K} (h : xs.Pairwise (· ≤ ·)) (i : Nat) (hi : i < xs.length) :
    p xs[i] ↔ i < xs.countP p := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp h
    by_cases hp : p x = true
    · rw [List.countP_cons_of_pos hp]
      cases i with
      | zero => simp [hp]
      | succ i => simpa using ih hs i (by simpa using hi)
    · have rest : ∀ y ∈ xs, ¬ p y := fun y hy py => hp (down (hx y hy) py)
      rw [List.countP_cons_of_neg hp, List.countP_eq_zero.mpr rest]
      cases i with
      | zero => simp [hp]
      | succ i =>
        have hi' : i < xs.length := by simpa using hi
        simp [rest _ (List.getElem_mem hi')]

omit [Field K] in
private theorem endpoints_count (xs : List (K × K)) (t : K)
    (hv : ∀ i ∈ xs, i.1 ≤ i.2) [DecidableLT K] :
    (xs.map Prod.snd).countP (· < t) + xs.countP (fun i => decide (i.1 ≤ t ∧ t ≤ i.2)) =
      (xs.map Prod.fst).countP (· ≤ t) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi := hv i (by simp)
    have h := ih (fun j hj => hv j (by simp [hj]))
    simp only [List.map_cons, List.countP_cons]
    by_cases hl : i.1 ≤ t <;> by_cases hr : i.2 < t <;> by_cases hu : t ≤ i.2 <;>
      simp [hl, hr, hu] at h ⊢ <;> grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] in
private theorem scan_eq_widths (ls rs : List K) (prev : K) (hlen : ls.length = rs.length) :
    scalarOps.scan prev ls rs =
      (List.zipWith (fun p l => scalarOps.high 0 (l-p)) (prev :: rs) ls).sum := by
  induction ls generalizing rs prev with
  | nil => cases rs <;> simp_all [LengthOps.scan, scalarOps]
  | cons l ls ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      change scalarOps.high 0 (l-prev) + scalarOps.scan r ls rs =
        scalarOps.high 0 (l-prev) + (List.zipWith _ (r :: rs) ls).sum
      rw [ih _ _ (by simpa using hlen)]

/-- The length scan adds the widths of the open gaps, counting every empty gap as zero. -/
theorem holes_eq_sum_gap_widths (xs : List (K × K)) :
    scalarOps.holes xs =
      (List.zipWith (fun p l => scalarOps.high 0 (l-p))
        (0 :: scalarOps.sort (xs.map Prod.snd)) (scalarOps.sort (xs.map Prod.fst))).sum :=
  scan_eq_widths _ _ _ (by
    rw [(sort_spec _).1.length_eq, (sort_spec _).1.length_eq]
    simp)

/-- The ith open gap compared by the length scan. For i=0 the previous end is zero. -/
def InGap (xs : List (K × K)) (t : K) (i : Nat) : Prop :=
  let ls := scalarOps.sort (xs.map Prod.fst)
  let rs := scalarOps.sort (xs.map Prod.snd)
  i < xs.length ∧ (0 :: rs).getD i 0 < t ∧ t < ls.getD i 0

/-- Inside the span, every point outside all the closed intervals lies in one
and only one of the scan's open gaps. Ties and zero widths are allowed. -/
theorem outside_iff_unique_gap (xs : List (K × K)) (t : K) (ht : 0 < t)
    (hv : ∀ i ∈ xs, i.1 ≤ i.2) (hspan : ∃ i ∈ xs, t ≤ i.2) :
    (∀ i ∈ xs, ¬(i.1 ≤ t ∧ t ≤ i.2)) ↔
      ∃ k, InGap xs t k ∧ ∀ j, InGap xs t j → j = k := by
  classical
  let left := xs.map Prod.fst
  let right := xs.map Prod.snd
  let starts := left.countP (· ≤ t)
  let ends := right.countP (· < t)
  let covers := xs.countP (fun i => decide (i.1 ≤ t ∧ t ≤ i.2))
  have hcount : ends + covers = starts := endpoints_count xs t hv
  obtain ⟨pl, sl⟩ := sort_spec left
  obtain ⟨pr, sr⟩ := sort_spec right
  have lenL : (scalarOps.sort left).length = xs.length := by simp [pl.length_eq, left]
  have lenR : (scalarOps.sort right).length = xs.length := by simp [pr.length_eq, right]
  have atL (k : Nat) (hk : k < xs.length) :
      (scalarOps.sort left).getD k 0 ≤ t ↔ k < starts := by
    have bound : k < (scalarOps.sort left).length := by simpa [lenL] using hk
    have H := sorted_cut (K := K) (fun u => decide (u ≤ t))
      (fun h hy => decide_eq_true (Std.le_trans h (of_decide_eq_true hy))) sl k bound
    simpa [List.getD_eq_getElem?_getD, bound, pl.countP_eq, starts] using H
  have atR (k : Nat) (hk : k < xs.length) :
      (0 :: scalarOps.sort right).getD k 0 < t ↔ k ≤ ends := by
    cases k with
    | zero => simp [ht]
    | succ k =>
      have bound : k < (scalarOps.sort right).length := by simp [lenR]; omega
      have H := sorted_cut (K := K) (fun u => decide (u < t))
        (fun h hy => decide_eq_true (Std.lt_of_le_of_lt h (of_decide_eq_true hy))) sr k bound
      simpa [List.getD_cons_succ, List.getD_eq_getElem?_getD, bound, pr.countP_eq, ends,
        Nat.succ_le_iff] using H
  have gap (k : Nat) : InGap xs t k ↔ k < xs.length ∧ k ≤ ends ∧ starts ≤ k := by
    change (_ ∧ (0 :: scalarOps.sort right).getD k 0 < t ∧ t < (scalarOps.sort left).getD k 0) ↔ _
    by_cases hk : k < xs.length
    · have hL := atL k hk
      have hR := atR k hk
      constructor
      · rintro ⟨_,h₁,h₂⟩; exact ⟨hk,hR.mp h₁, by grind⟩
      · rintro ⟨_,h₁,h₂⟩; exact ⟨hk,hR.mpr h₁, LinearOrder.lt_of_not_le (fun hle => (Nat.not_lt_of_ge h₂) (hL.mp hle))⟩
    · simp [hk]
  have ends_lt : ends < xs.length := by
    obtain ⟨v, hv', hm⟩ := hspan
    have hhi : ends ≤ right.length := List.countP_le_length
    have hne : ends ≠ right.length := by
      intro he
      have hit := List.countP_eq_length.mp he v.2 (List.mem_map.mpr ⟨v,hv',rfl⟩)
      have : v.2 < t := of_decide_eq_true hit
      grind
    simp [right] at hhi hne
    omega
  have disjoint : (∀ i ∈ xs, ¬(i.1 ≤ t ∧ t ≤ i.2)) ↔ covers = 0 := by
    simp [covers, List.countP_eq_zero]
  rw [disjoint]
  constructor
  · intro hc
    refine ⟨ends, (gap _).mpr ⟨ends_lt, Nat.le_refl _, by omega⟩, ?_⟩
    intro j hj
    obtain ⟨_, _, _⟩ := (gap j).mp hj
    omega
  · rintro ⟨k, hk, _⟩
    obtain ⟨_, _, _⟩ := (gap k).mp hk
    omega

variable [OrderedRing K]

/-- Closed intervals add by adding their endpoints, including when an interval has zero width. -/
theorem interval_sum_iff (l r s u t : K) (hlr : l ≤ r) (hsu : s ≤ u) :
    l + s ≤ t ∧ t ≤ r + u ↔
      ∃ a b, l ≤ a ∧ a ≤ r ∧ s ≤ b ∧ b ≤ u ∧ a + b = t := by
  constructor
  · intro h
    by_cases hleft : t - u ≤ l
    · exact ⟨l, t-l, Std.le_refl _, hlr, by grind, by grind, by grind⟩
    · exact ⟨t-u, u, by grind, by grind, hsu, Std.le_refl _, by grind⟩
  · rintro ⟨a,b,ha,ha',hb,hb',rfl⟩
    exact ⟨OrderedAdd.add_le_add ha hb, OrderedAdd.add_le_add ha' hb'⟩

/-- The nonnegative part of the interval of differences has lower end max(0,s−r). -/
theorem interval_nonnegative_difference_iff (l r s u t : K) (hlr : l ≤ r) (hsu : s ≤ u) :
    scalarOps.high 0 (s-r) ≤ t ∧ t ≤ u-l ↔
      0 ≤ t ∧ ∃ a b, s ≤ a ∧ a ≤ u ∧ l ≤ b ∧ b ≤ r ∧ a - b = t := by
  have negOrder : -r ≤ -l := by grind
  have hsum := interval_sum_iff s u (-r) (-l) t hsu negOrder
  constructor
  · rintro ⟨hlo,hhi⟩
    have lower : 0 ≤ t ∧ s-r ≤ t := by
      simp only [scalarOps] at hlo
      split at hlo <;> grind
    obtain ⟨a,b,ha,ha',hb,hb',hab⟩ := hsum.mp ⟨by grind, by grind⟩
    exact ⟨lower.1, a, -b, ha, ha', by grind, by grind, by grind⟩
  · rintro ⟨ht,a,b,ha,ha',hb,hb',hab⟩
    simp only [scalarOps]
    split <;> grind

end FourIntervals
