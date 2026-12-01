import LeanProofs.Research.RobustWindowCapacity.Cyclic

namespace LeanProofs.Research.RobustWindowCapacity.Cyclic

open Transfer

def window (a b : List Bool) (i : Nat) : List Bool := a.drop i ++ b.take i

theorem window_length {a b : List Bool} {w i : Nat} (ha : a.length = w)
    (hb : b.length = w) (hi : i ≤ w) : (window a b i).length = w := by
  simp [window, ha, hb, Nat.min_eq_left hi]
  omega

theorem allowed_robust_iff {a b : List Bool} {w r e : Nat} (he : r+e < w) :
    allowed w r a b = true ↔ a.length = w ∧ b.length = w ∧ ∀ i ≤ w, Robust r e (window a b i) := by
  rw [allowed_iff]
  constructor
  · rintro ⟨ha, hb, h⟩
    refine ⟨ha, hb, fun i hi => (robust_iff r e w _ (window_length ha hb hi) he).mpr ?_⟩
    simpa [window, mixed, flags_append] using h i hi
  · rintro ⟨ha, hb, h⟩
    refine ⟨ha, hb, fun i hi => ?_⟩
    simpa [window, mixed, flags_append] using (robust_iff r e w _ (window_length ha hb hi) he).mp (h i hi)

def potential (w : Nat) (a : List Bool) : Int :=
  sumOver (List.range w) (fun i => (flags (a.take i) : Int))

private theorem constant_range (w : Nat) (c : Int) :
    sumOver (List.range w) (fun _ => c) = (w : Int) * c := by
  induction w with
  | zero => simp [sumOver]
  | succ w ih =>
    rw [List.range_succ]
    simp only [sumOver, List.map_append, List.map_cons, List.map_nil, List.sum_append_int,
      List.sum_cons, List.sum_nil, Int.add_zero] at ih ⊢
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem sum_nat_cast (xs : List α) (f : α → Nat) :
    (((xs.map f).sum : Nat) : Int) = sumOver xs (fun i => (f i : Int)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (((f a + (xs.map f).sum : Nat) : Int)) = (f a : Int) + sumOver xs (fun i => (f i : Int))
    rw [Int.natCast_add, ih]

theorem cost_potential {w r : Nat} {a b : List Bool} (h : allowed w r a b = true) :
    (cost w r a b : Int) = (w : Int) * ((r : Int) - flags a) + potential w a - potential w b := by
  have hm := (allowed_iff.mp h).2.2
  unfold cost potential
  rw [sum_nat_cast, ← constant_range w ((r : Int) - flags a), ← sumOver_add, ← sumOver_sub]
  apply sumOver_congr
  intro i hi
  have hl := hm i (by have := List.mem_range.mp hi; omega)
  have hf := flags_append (a.take i) (a.drop i)
  rw [List.take_append_drop] at hf
  unfold mixed at hl ⊢
  change (((r - (flags (a.drop i) + flags (b.take i))) : Nat) : Int) =
    (r : Int) - flags a + flags (a.take i) - flags (b.take i)
  omega

inductive BoundedWalk (w r : Nat) (target : List Bool) : List Bool → List (List Bool) → Prop
  | end_ : BoundedWalk w r target target []
  | add {a b : List Bool} {bs : List (List Bool)} :
      allowed w r a b = true → BoundedWalk w r target b bs → BoundedWalk w r target a (b :: bs)

def totalCost (w r : Nat) : List Bool → List (List Bool) → Nat
  | _, [] => 0
  | a, b :: bs => cost w r a b + totalCost w r b bs

def rowWeight : List Bool → List (List Bool) → Nat
  | _, [] => 0
  | a, b :: bs => flags a + rowWeight b bs

theorem walk_iff {w r : Nat} {target a : List Bool} {bs : List (List Bool)} {d : Nat} :
    (kernel w r).Walk target a bs d ↔ BoundedWalk w r target a bs ∧ totalCost w r a bs = d := by
  constructor
  · intro h
    induction h with
    | end_ => exact ⟨.end_, rfl⟩
    | add _ ha _ ih =>
      exact ⟨.add ha ih.1, by rw [totalCost, ih.2]; rfl⟩
  · rintro ⟨h, rfl⟩
    induction h with
    | end_ => exact .end_
    | add ha _ ih => exact .add (mem_blocks.mpr (allowed_iff.mp ha).2.1) ha ih

theorem walk_cost {w r : Nat} {target a : List Bool} {bs : List (List Bool)}
    (h : BoundedWalk w r target a bs) :
    (totalCost w r a bs : Int) = (w : Int) * ((r : Int) * (bs.length : Int) - rowWeight a bs) +
      potential w a - potential w target := by
  induction h with
  | end_ => simp [totalCost, rowWeight]
  | @add a b bs ha _ ih =>
    rw [totalCost, Int.natCast_add, cost_potential ha, ih, rowWeight, Int.natCast_add,
      List.length_cons, Int.natCast_succ]
    simp only [Int.mul_sub, Int.mul_add, Int.mul_one]
    omega

def rows (w r D k : Nat) : List (List Bool × List (List Bool)) :=
  (blocks w).flatMap fun a => ((kernel w r).paths a k (w*D) a).map (fun bs => (a, bs))

theorem count_eq_rows (w r D k : Nat) : count w r D k = (rows w r D k).length :=
  (kernel w r).closedCount_eq_length _ _

theorem rows_nodup (w r D k : Nat) : (rows w r D k).Nodup := by
  rw [rows, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro a _
    have h := (kernel w r).paths_nodup (blocks_nodup w) a k (w*D) a
    simpa [List.Nodup, List.pairwise_map] using h
  · apply List.Pairwise.imp _ (blocks_nodup w)
    intro a b hab x hx y hy hxy
    obtain ⟨as, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hy
    exact hab (Prod.mk.inj hxy).1

theorem mem_rows_iff {w r D k : Nat} (hw : 0 < w) (a : List Bool) (bs : List (List Bool)) :
    (a, bs) ∈ rows w r D k ↔ a.length = w ∧ bs.length = k ∧
      BoundedWalk w r a a bs ∧ rowWeight a bs + D = r*k := by
  have he : (a, bs) ∈ rows w r D k ↔
      a ∈ blocks w ∧ bs ∈ (kernel w r).paths a k (w*D) a := by
    simp only [rows, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨b, hb, cs, hc, rfl, rfl⟩
      exact ⟨hb, hc⟩
    · rintro ⟨ha, hs⟩
      exact ⟨a, ha, bs, hs, rfl, rfl⟩
  rw [he, mem_blocks, Kernel.mem_paths, walk_iff]
  refine and_congr_right (fun _ => and_congr_right (fun hl => and_congr_right (fun hb => ?_)))
  have hc := walk_cost hb
  rw [hl] at hc
  have heq : (totalCost w r a bs : Int) = (w : Int) * ((r : Int) * k - rowWeight a bs) := by omega
  constructor
  · intro h
    rw [h, Int.natCast_mul] at heq
    have hv := Int.eq_of_mul_eq_mul_left (by omega : (w : Int) ≠ 0) heq
    rw [← Int.natCast_mul] at hv
    omega
  · intro h
    have hh : ((r*k : Nat) : Int) - (rowWeight a bs : Int) = (D : Int) := by omega
    rw [← Int.natCast_mul, hh, ← Int.natCast_mul] at heq
    omega

end LeanProofs.Research.RobustWindowCapacity.Cyclic
