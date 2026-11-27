import LeanProofs.Research.FourIntervals.EndpointGaps

namespace FourIntervals.IntervalSets

open Lean.Grind Std

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [DecidableLE K] [OrderedRing K]

def Contains (xs : List (K × K)) (t : K) : Prop :=
  ∃ i ∈ xs, i.1 ≤ t ∧ t ≤ i.2

def intervals (w a x b y c z : K) : List (K × K) :=
  let l := w + a
  let m := l + x + b
  let n := m + y + c
  [(0,w), (l,l+x), (m,m+y), (n,n+z)]

/-- All index pairs in their original order, including the diagonal. -/
def pairs (xs : List α) : List (α × α) :=
  match xs with
  | [] => []
  | i :: rest => (i :: rest).map (fun j => (i,j)) ++ pairs rest

private theorem pair_mem {i j : α} {xs : List α} (h : (i,j) ∈ pairs xs) : i ∈ xs ∧ j ∈ xs := by
  induction xs with
  | nil => simp [pairs] at h
  | cons a xs ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨by simp, hv⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

private theorem pair_either {i j : α} {xs : List α} (hi : i ∈ xs) (hj : j ∈ xs) :
    (i,j) ∈ pairs xs ∨ (j,i) ∈ pairs xs := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨_,hj,rfl⟩))
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
    rcases ih hi' hj' with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (List.mem_append_right _ h)

omit [Field K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [DecidableLE K] [OrderedRing K] in
private theorem pair_order {i j : K × K} {xs : List (K × K)}
    (hxs : xs.Pairwise fun a b => a.2 ≤ b.1) (h : (i,j) ∈ pairs xs) : i = j ∨ i.2 ≤ j.1 := by
  induction xs with
  | nil => simp [pairs] at h
  | cons a xs ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
      cases eq
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl rfl
      · exact Or.inr ((List.pairwise_cons.mp hxs).1 _ hv)
    · exact ih (List.pairwise_cons.mp hxs).2 h

def sums (xs : List (K × K)) : List (K × K) :=
  (pairs xs).map fun (i,j) => (i.1 + j.1, i.2 + j.2)

def differences (xs : List (K × K)) : List (K × K) :=
  (pairs xs).map fun (i,j) => (scalarOps.high 0 (j.1 - i.2), j.2 - i.1)

theorem sum_iff {xs : List (K × K)} (valid : ∀ i ∈ xs, i.1 ≤ i.2) (t : K) :
    Contains (sums xs) t ↔ ∃ u v, Contains xs u ∧ Contains xs v ∧ u + v = t := by
  constructor
  · rintro ⟨_, hi, h⟩
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hi,hj⟩ := pair_mem hij
    obtain ⟨u,v,hu,hu',hv,hv',eq⟩ := (interval_sum_iff _ _ _ _ t (valid _ hi) (valid _ hj)).mp h
    exact ⟨u,v,⟨i,hi,hu,hu'⟩,⟨j,hj,hv,hv'⟩,eq⟩
  · rintro ⟨u,v,⟨i,hi,hu,hu'⟩,⟨j,hj,hv,hv'⟩,rfl⟩
    rcases pair_either hi hj with h | h
    · exact ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,by dsimp; grind⟩
    · exact ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,by dsimp; grind⟩

theorem difference_iff {xs : List (K × K)} (valid : ∀ i ∈ xs, i.1 ≤ i.2)
    (ordered : xs.Pairwise fun a b => a.2 ≤ b.1) (t : K) :
    Contains (differences xs) t ↔ 0 ≤ t ∧ ∃ u v, Contains xs u ∧ Contains xs v ∧ u - v = t := by
  constructor
  · rintro ⟨_, hi, h⟩
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hi,hj⟩ := pair_mem hij
    obtain ⟨ht,u,v,hu,hu',hv,hv',eq⟩ :=
      (interval_nonnegative_difference_iff _ _ _ _ t (valid _ hi) (valid _ hj)).mp h
    exact ⟨ht,u,v,⟨j,hj,hu,hu'⟩,⟨i,hi,hv,hv'⟩,eq⟩
  · rintro ⟨ht,u,v,⟨j,hj,hu,hu'⟩,⟨i,hi,hv,hv'⟩,eq⟩
    have member (a b : K × K) (hab : (a,b) ∈ pairs xs)
        (bounds : scalarOps.high 0 (b.1 - a.2) ≤ t ∧ t ≤ b.2 - a.1) :
        Contains (differences xs) t := ⟨_, List.mem_map.mpr ⟨_,hab,rfl⟩,bounds⟩
    rcases pair_either hi hj with h | h
    · exact member i j h ((interval_nonnegative_difference_iff _ _ _ _ t (valid _ hi) (valid _ hj)).mpr
        ⟨ht,u,v,hu,hu',hv,hv',eq⟩)
    · rcases pair_order ordered h with rfl | hle
      · exact member j j h ((interval_nonnegative_difference_iff _ _ _ _ t (valid _ hj) (valid _ hj)).mpr
          ⟨ht,u,v,hu,hu',hv,hv',eq⟩)
      · have hz : t = 0 := by grind
        rcases pair_either hi hi with hh | hh <;>
          exact member i i hh ((interval_nonnegative_difference_iff _ _ _ _ t (valid _ hi) (valid _ hi)).mpr
            ⟨ht,v,v,hv,hv',hv,hv',by grind⟩)

omit [DecidableLE K] in
theorem intervals_valid (w a x b y c z : K) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∀ i ∈ intervals w a x b y c z, i.1 ≤ i.2 := by
  intro i h
  simp [intervals] at h
  rcases h with rfl | rfl | rfl | rfl <;> dsimp <;> grind

omit [DecidableLE K] in
theorem intervals_ordered (w a x b y c z : K) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    (intervals w a x b y c z).Pairwise fun i j => i.2 ≤ j.1 := by
  simp [intervals, List.pairwise_cons]
  grind

def Spans (xs : List (K × K)) (T : K) : Prop :=
  Contains xs 0 ∧ Contains xs T ∧ ∀ t, Contains xs t → 0 ≤ t ∧ t ≤ T

omit [DecidableLE K] in
theorem intervals_span (w a x b y c z : K) (hw : 0 ≤ w) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    Spans (intervals w a x b y c z) (w + a + x + b + y + c + z) := by
  constructor
  · exact ⟨(0,w),by simp [intervals],Std.le_refl _,hw⟩
  constructor
  · exact ⟨(w + a + x + b + y + c,w + a + x + b + y + c + z),by simp [intervals],by dsimp; grind,Std.le_refl _⟩
  · rintro t ⟨i,h,hl,hr⟩
    simp [intervals] at h
    rcases h with rfl | rfl | rfl | rfl <;> dsimp at hl hr <;> grind

theorem sums_span {xs : List (K × K)} (valid : ∀ i ∈ xs, i.1 ≤ i.2)
    {T : K} (h : Spans xs T) : Spans (sums xs) (T+T) := by
  refine ⟨(sum_iff valid _).mpr ⟨0,0,h.1,h.1,by grind⟩,
    (sum_iff valid _).mpr ⟨T,T,h.2.1,h.2.1,rfl⟩, ?_⟩
  intro t ht
  obtain ⟨u,v,hu,hv,rfl⟩ := (sum_iff valid _).mp ht
  have := h.2.2 u hu
  have := h.2.2 v hv
  grind

theorem differences_span {xs : List (K × K)} (valid : ∀ i ∈ xs, i.1 ≤ i.2)
    (ordered : xs.Pairwise fun a b => a.2 ≤ b.1) {T : K} (h : Spans xs T) :
    Spans (differences xs) T := by
  refine ⟨(difference_iff valid ordered _).mpr ⟨Std.le_refl _,0,0,h.1,h.1,by grind⟩,
    (difference_iff valid ordered _).mpr ⟨(h.2.2 T h.2.1).1,T,0,h.2.1,h.1,by grind⟩, ?_⟩
  intro t ht
  obtain ⟨hn,u,v,hu,hv,rfl⟩ := (difference_iff valid ordered _).mp ht
  have := h.2.2 u hu
  have := h.2.2 v hv
  grind

/-- In a span starting at zero, subtract the widths of all complementary gaps. -/
def lengthInSpan (span : K) (xs : List (K × K)) : K := span - scalarOps.holes xs

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem excess_eq_length_difference (w a x b y c z : K) :
    let xs := intervals w a x b y c z
    let span := w + a + x + b + y + c + z
    excess w a x b y c z = lengthInSpan (span+span) (sums xs) -
      (lengthInSpan span (differences xs) + lengthInSpan span (differences xs)) := by
  dsimp only
  let xs := intervals w a x b y c z
  change (scalarOps.holes (differences xs) + scalarOps.holes (differences xs)) -
    scalarOps.holes (sums xs) = _
  unfold lengthInSpan
  dsimp only [xs]
  grind

end FourIntervals.IntervalSets
