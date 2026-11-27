import LeanProofs.Research.RestrictedOverlap.Basic

namespace RestrictedOverlap

/-- A receiver at slot L sees y when a codeword starts at slot i.
The two windows belong to one stream. Each candidate may have its own stream. -/
def Possible (L n i : Nat) (C : Word q → Bool) (y : Word q) : Prop :=
  ∃ s : Word q, L+n ≤ s.length ∧ i+n ≤ s.length ∧
    (s.drop L).take n = y ∧ C ((s.drop i).take n) = true

/-- Source slots 0 through B give signed right shifts L-B through L. -/
def Identifies (B L n : Nat) (C : Word q → Bool) : Prop :=
  ∀ (y : Word q) (i j : Nat), i < j → j ≤ B →
    Possible L n i C y → Possible L n j C y → False

def padded (L k : Nat) (C : Word q → Bool) (w : Word q) : Bool :=
  C ((w.drop L).take k)

private theorem mem_shifts {d B : Nat} :
    d ∈ List.range' 1 B ↔ 0 < d ∧ d ≤ B := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨d-1, by omega, by omega⟩

theorem safe_of_identifies (hq : 0 < q) {C : Word q → Bool}
    (h : Identifies B L n C) : Safe (List.range' 1 B) n C := by
  intro s d hd hlen h₁ h₂
  obtain ⟨hd₀, hdB⟩ := mem_shifts.mp hd
  let ext := s ++ List.replicate L (⟨0,hq⟩ : Fin q)
  have he : ext.length = s.length + L := by simp [ext]
  apply h ((ext.drop L).take n) 0 d hd₀ hdB
  · refine ⟨ext, by omega, by omega, rfl, ?_⟩
    simpa [ext, List.take_append_of_le_length (show n ≤ s.length by omega)] using h₁
  · refine ⟨ext, by omega, by omega, rfl, ?_⟩
    have hlen' : n ≤ (s.drop d).length := by simp; omega
    simpa [ext, List.drop_append_of_le_length (show d ≤ s.length by omega),
      List.take_append_of_le_length hlen'] using h₂

private theorem inner_window (s : List α) (x W i k : Nat) (h : i+k ≤ W) :
    ((((s.drop x).take W).drop i).take k) = (s.drop (x+i)).take k := by
  simp [List.drop_take, List.take_take, Nat.min_eq_left (show k ≤ W-i by omega)]

theorem identifies_padded {C : Word q → Bool} (hL : L ≤ B)
    (hc : Safe (List.range' 1 B) k C) : Identifies B L (k+B) (padded L k C) := by
  intro y i j hij hj hi hz
  obtain ⟨s, hLs, _, sy, hsc⟩ := hi
  obtain ⟨t, _, _, ty, htc⟩ := hz
  have hy : y.length = k+B := by
    rw [← sy]
    simp [Nat.min_eq_left (show k+B ≤ s.length-L by omega)]
  have core (z : Word q) (x : Nat) (hx : x ≤ B)
      (hyz : (z.drop L).take (k+B) = y)
      (ha : padded L k C ((z.drop x).take (k+B)) = true) :
      C ((y.drop x).take k) = true := by
    unfold padded at ha
    rw [inner_window _ _ _ _ _ (by omega)] at ha
    rw [← hyz, inner_window _ _ _ _ _ (by omega), Nat.add_comm L x]
    exact ha
  apply hc (y.drop i) (j-i) (mem_shifts.mpr (by omega)) (by simp; omega)
    (core s i (by omega) sy hsc)
  simpa [show i+(j-i) = j by omega] using core t j hj ty htc

private theorem count_succ (q n : Nat) (C : Word q → Bool) :
    size q (n+1) C = ((List.finRange q).map fun a =>
      size q n (fun w => C (a :: w))).sum := by
  simp [size, words, ← List.countP_eq_length_filter, List.countP_flatMap,
    List.countP_map, Function.comp_def]

private theorem sum_map_scale (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem count_take (q k r : Nat) (C : Word q → Bool) :
    size q (k+r) (fun w => C (w.take k)) = q^r * size q k C := by
  induction k generalizing C with
  | zero =>
    simp only [Nat.zero_add, List.take_zero]
    cases h : C [] <;> simp [size, words, h, List.filter_eq_self.mpr]
  | succ k ih =>
    rw [Nat.succ_add, count_succ, count_succ q k C]
    simp only [List.take_succ_cons]
    calc
      _ = ((List.finRange q).map fun a => q^r * size q k (fun w => C (a :: w))).sum := by
        congr 1
        exact List.map_congr_left fun a _ => ih (fun w => C (a :: w))
      _ = _ := sum_map_scale _ _ _

private theorem count_drop (q L K : Nat) (F : Word q → Bool) :
    size q (L+K) (fun w => F (w.drop L)) = q^L * size q K F := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_add, count_succ]
    simp only [List.drop_succ_cons, ih]
    rw [List.map_const', List.length_finRange, List.sum_replicate_nat, Nat.pow_succ]
    ac_rfl

theorem size_padded (q k B L : Nat) (hL : L ≤ B) (C : Word q → Bool) :
    size q (k+B) (padded L k C) = q^B * size q k C := by
  have h : k+B = L+(k+(B-L)) := by omega
  rw [h]
  unfold padded
  rw [count_drop q L (k+(B-L)) (fun w => C (w.take k)), count_take, ← Nat.mul_assoc,
    ← Nat.pow_add, Nat.add_sub_of_le hL]

/-- The receiving word is a t-right shift in Definition 1 of Ahlswede et al. -/
def RightShift (t : Nat) (source received : Word q) : Prop :=
  received.take (source.length-t) = source.drop t

private theorem rightShift_windows (s : Word q) (h : x+n ≤ s.length) (hd : d ≤ n) :
    RightShift d ((s.drop x).take n) ((s.drop (x+d)).take n) := by
  unfold RightShift
  have hx : n ≤ s.length - x := by omega
  simp [Nat.min_eq_left hx, List.take_take, List.drop_take,
    Nat.min_eq_left (show n-d ≤ n by omega)]

private theorem realize_rightShift (hq : 0 < q) (x : Nat) {a y : Word q}
    (ha : a.length = n) (hy : y.length = n) (hd : d ≤ n) (h : RightShift d a y) :
    ∃ s : Word q, x+d+n ≤ s.length ∧ (s.drop x).take n = a ∧
      (s.drop (x+d)).take n = y := by
  have hcut : a.drop d = y.take (n-d) := by simpa [RightShift, ha] using h.symm
  let stream := a ++ y.drop (n-d)
  have h1 : stream.take n = a := by
    rw [← ha]
    exact List.take_append_length
  have h2 : stream.drop d = y := by
    simp [stream, List.drop_append_of_le_length (show d ≤ a.length by omega), hcut]
  let s := List.replicate x (⟨0,hq⟩ : Fin q) ++ stream
  have hs : s.drop x = stream := by
    simp [s]
  refine ⟨s, ?_, by rw [hs, h1], ?_⟩
  · simp [s, stream, ha, hy]
    omega
  · rw [← List.drop_drop, hs, h2, List.take_of_length_le (by omega)]

/-- Exact prefix/suffix parser with arbitrary edge symbols. Swapping source and received
in the second branch implements the paper's definition of a left shift. -/
theorem possible_iff_shift (hq : 0 < q) (hy : y.length = n)
    (hl : L ≤ i+n) (hi : i ≤ L+n) (C : Word q → Bool) :
    Possible L n i C y ↔ ∃ a : Word q, a.length = n ∧ C a = true ∧
      (if i ≤ L then RightShift (L-i) a y else RightShift (i-L) y a) := by
  constructor
  · rintro ⟨s, hL, his, hy', hC⟩
    refine ⟨(s.drop i).take n, ?_, hC, ?_⟩
    · simp [Nat.min_eq_left (show n ≤ s.length-i by omega)]
    · rw [← hy']
      split <;> rename_i h
      · simpa [show i+(L-i) = L by omega] using
          rightShift_windows s (x := i) (d := L-i) his (by omega)
      · simpa [show L+(i-L) = i by omega] using
          rightShift_windows s (x := L) (d := i-L) hL (by omega)
  · rintro ⟨a, ha, hC, h⟩
    split at h <;> rename_i hpos
    · obtain ⟨s, hs, h1, h2⟩ := realize_rightShift hq i ha hy (by omega) h
      rw [show i+(L-i) = L by omega] at hs h2
      exact ⟨s, hs, by omega, h2, h1 ▸ hC⟩
    · obtain ⟨s, hs, h1, h2⟩ := realize_rightShift hq L hy ha (by omega) h
      rw [show L+(i-L) = i by omega] at hs h2
      exact ⟨s, by omega, hs, h1, h2 ▸ hC⟩

theorem rightShift_lower_transport {C : Word q → Bool}
    (hc : Safe (List.range' 1 T) k C) :
    ∃ F : Word q → Bool, Identifies T T (k+T) F ∧ size q (k+T) F = q^T * size q k C :=
  ⟨_, identifies_padded (Nat.le_refl _) hc, size_padded _ _ _ _ (Nat.le_refl _) _⟩

theorem bidirectional_lower_transport {C : Word q → Bool}
    (hc : Safe (List.range' 1 (2*T)) k C) :
    ∃ F : Word q → Bool, Identifies (2*T) T (k+2*T) F ∧
      size q (k+2*T) F = q^(2*T) * size q k C :=
  ⟨_, identifies_padded (by omega) hc, size_padded _ _ _ _ (by omega) _⟩

private theorem compose_rightShift {a y b : Word q} (ha : a.length = n) (hy : y.length = n)
    (h₁ : RightShift k a y) (h₂ : RightShift r y b) : RightShift (k+r) a b := by
  have hleft : a.drop k = y.take (n-k) := by simpa [RightShift, ha] using h₁.symm
  have hright : y.drop r = b.take (n-r) := by simpa [RightShift, hy] using h₂.symm
  unfold RightShift
  rw [ha, ← List.drop_drop, hleft, List.drop_take, hright, List.take_take,
    Nat.min_eq_left (show n-k-r ≤ n-r by omega)]
  congr 1
  omega

/-- All pairs among the slots for zero, one left, and one right straddle the receiver.
At one step the bidirectional code needs no padding. -/
theorem bidirectional_one_iff (hq : 0 < q) (hn : 2 ≤ n) (C : Word q → Bool) :
    Identifies 2 1 n C ↔ Safe [1,2] n C := by
  constructor
  · exact safe_of_identifies hq
  · intro h y i j hij hj pi' pj'
    have hy : y.length = n := by
      obtain ⟨s, hL, _, rfl, _⟩ := pi'
      simp [Nat.min_eq_left (show n ≤ s.length-1 by omega)]
    obtain ⟨a,ha,hca,hay⟩ := (possible_iff_shift hq hy (by omega) (by omega) C).mp pi'
    obtain ⟨b,hb,hcb,hyb⟩ := (possible_iff_shift hq hy (by omega) (by omega) C).mp pj'
    simp only [show i ≤ 1 by omega, ↓reduceIte] at hay
    have hright : RightShift (j-1) y b := by
      split at hyb <;> rename_i cond
      · have hj' : j = 1 := by omega
        subst j
        simpa [RightShift, hy, hb, List.take_of_length_le (show y.length ≤ n by omega),
          List.take_of_length_le (show b.length ≤ n by omega)] using hyb.symm
      · exact hyb
    have both := compose_rightShift ha hy hay hright
    rw [show 1-i+(j-1) = j-i by omega] at both
    obtain ⟨s,hs,h₁,h₂⟩ := realize_rightShift hq 0 ha hb (by omega) both
    simp only [Nat.zero_add,List.drop_zero] at h₁ h₂ hs
    exact h s (j-i) (by simp; omega) (by omega) (h₁ ▸ hca) (h₂ ▸ hcb)

end RestrictedOverlap
