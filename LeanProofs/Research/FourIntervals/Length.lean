import Lean

namespace FourIntervals

open Std Lean.Grind

/-- The same length calculation can operate on scalars or on certified bounds. -/
structure LengthOps (V : Type u) where
  zero : V
  add : V → V → V
  sub : V → V → V
  low : V → V → V
  high : V → V → V

namespace LengthOps

def insert (o : LengthOps V) (x : V) : List V → List V
  | [] => [x]
  | y :: ys => o.low x y :: insert o (o.high x y) ys

def sort (o : LengthOps V) : List V → List V
  | [] => []
  | x :: xs => insert o x (sort o xs)

def scan (o : LengthOps V) (prev : V) : List V → List V → V
  | l :: ls, r :: rs => o.add (o.high o.zero (o.sub l prev)) (scan o r ls rs)
  | _, _ => o.zero

/-- Every strict gap runs from the previous sorted end to the next sorted start. -/
def holes (o : LengthOps V) (intervals : List (V × V)) : V :=
  o.scan o.zero (o.sort (intervals.map Prod.fst)) (o.sort (intervals.map Prod.snd))

private def pairs (f : V × V → V × V → V × V) : List (V × V) → List (V × V)
  | [] => []
  | t :: ts => (t :: ts).map (f t) ++ pairs f ts

def excess (o : LengthOps V) (w a x b y c z : V) : V :=
  let l₁ := o.add w a
  let r₁ := o.add l₁ x
  let l₂ := o.add r₁ b
  let r₂ := o.add l₂ y
  let l₃ := o.add r₂ c
  let r₃ := o.add l₃ z
  let intervals := [(o.zero,w), (l₁,r₁), (l₂,r₂), (l₃,r₃)]
  let sums := pairs (fun (l,r) (s,t) => (o.add l s, o.add r t)) intervals
  let diffs := pairs (fun (l,r) (s,t) => (o.high o.zero (o.sub s r), o.sub t l)) intervals
  let half := o.holes diffs
  o.sub (o.add half half) (o.holes sums)

end LengthOps

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

attribute [local instance] Ring.intCast

def scalarOps : LengthOps K :=
  ⟨0, (· + ·), (· - ·), fun x y => if x ≤ y then x else y,
    fun x y => if x ≤ y then y else x⟩

def excess (w a x b y c z : K) : K := scalarOps.excess w a x b y c z

/-- Missing coefficients are zero. -/
def dot [Field R] (row : List Int) : List R → R
  | [] => 0
  | t :: ts => (row.headD 0 : R) * t + dot row.tail ts

abbrev Row := List Int

namespace Row

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K]

def combine (f : Int → Int → Int) : Row → Row → Row
  | [], ys => ys.map (f 0)
  | x :: xs, [] => (x :: xs).map (fun a => f a 0)
  | x :: xs, y :: ys => f x y :: combine f xs ys

private theorem head_combine (f : Int → Int → Int) (hf : f 0 0 = 0) (x y : Row) :
    (combine f x y).headD 0 = f (x.headD 0) (y.headD 0) := by
  cases x <;> cases y <;> simp [combine, hf]

private theorem tail_combine (f : Int → Int → Int) (x y : Row) :
    (combine f x y).tail = combine f x.tail y.tail := by
  cases x <;> cases y <;> simp [combine]; rename_i xs; cases xs <;> rfl

@[simp] theorem dot_nil (ts : List K) : dot [] ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [dot, ih, Ring.intCast_zero, Semiring.zero_mul, Semiring.add_zero]

@[simp] theorem dot_add (x y : Row) (ts : List K) :
    dot (combine (· + ·) x y) ts = dot x ts + dot y ts := by
  induction ts generalizing x y with
  | nil => simp [dot, Semiring.add_zero]
  | cons t ts ih =>
    simp only [dot, head_combine (· + ·) (by decide), tail_combine, ih, Ring.intCast_add]
    grind

@[simp] theorem dot_sub (x y : Row) (ts : List K) :
    dot (combine (· - ·) x y) ts = dot x ts - dot y ts := by
  induction ts generalizing x y with
  | nil => simp [dot, AddCommGroup.sub_self]
  | cons t ts ih =>
    simp only [dot, head_combine (· - ·) (by decide), tail_combine, ih, Ring.intCast_sub]
    grind

end Row

structure Bounds where
  lower : Row
  upper : Row
deriving Repr

def exactRow (r : Row) : Bounds := ⟨r, r⟩

def boundOps : LengthOps Bounds where
  zero := exactRow []
  add x y := ⟨Row.combine (· + ·) x.lower y.lower, Row.combine (· + ·) x.upper y.upper⟩
  sub x y := ⟨Row.combine (· - ·) x.lower y.upper, Row.combine (· - ·) x.upper y.lower⟩
  low x y := ⟨Row.combine min x.lower y.lower,
    if x.upper.sum ≤ y.upper.sum then x.upper else y.upper⟩
  high x y := ⟨if y.lower.sum ≤ x.lower.sum then x.lower else y.lower,
    Row.combine max x.upper y.upper⟩

def excessBounds (w a x b y c z : Row) : Bounds :=
  boundOps.excess (exactRow w) (exactRow a) (exactRow x) (exactRow b) (exactRow y)
    (exactRow c) (exactRow z)

def nonposLeaf (w a x b y c z : Row) : Bool :=
  (excessBounds w a x b y c z).upper.all (· ≤ 0)

omit [DecidableLE K] in
private theorem cast_le {a b : Int} (hab : a ≤ b) : (a : K) ≤ (b : K) := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.lt_of_intCast_lt_intCast b a (LinearOrder.lt_of_not_le h : (b : K) < a)
  omega

namespace Row

omit [DecidableLE K] in
private theorem dot_order {f g : Int → Int → Int} (hf : f 0 0 = 0) (hg : g 0 0 = 0)
    (h : ∀ x y, f x y ≤ g x y) (x y : Row) (ts : List K) (ht : ∀ t ∈ ts, 0 ≤ t) :
    dot (combine f x y) ts ≤ dot (combine g x y) ts := by
  induction ts generalizing x y with
  | nil => exact Std.le_refl _
  | cons t ts ih =>
    simp only [dot, head_combine _ hf, head_combine _ hg, tail_combine]
    exact OrderedAdd.add_le_add
      (OrderedRing.mul_le_mul_of_nonneg_right (cast_le (h _ _)) (ht t (by simp)))
      (ih _ _ (fun u hu => ht u (by simp [hu])))

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem dot_left (x y : Row) (ts : List K) :
    dot (combine (fun a _ => a) x y) ts = dot x ts := by
  induction ts generalizing x y with
  | nil => rfl
  | cons t ts ih => simp only [dot, head_combine (fun a _ => a) rfl, tail_combine, ih]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem dot_right (x y : Row) (ts : List K) :
    dot (combine (fun _ b => b) x y) ts = dot y ts := by
  induction ts generalizing x y with
  | nil => rfl
  | cons t ts ih => simp only [dot, head_combine (fun _ b => b) rfl, tail_combine, ih]

omit [DecidableLE K] in
theorem dot_min (x y : Row) (ts : List K) (ht : ∀ t ∈ ts, 0 ≤ t) :
    dot (combine min x y) ts ≤ dot x ts ∧ dot (combine min x y) ts ≤ dot y ts := by
  constructor
  · rw [← dot_left x y ts]
    exact dot_order rfl rfl Int.min_le_left x y ts ht
  · rw [← dot_right x y ts]
    exact dot_order rfl rfl Int.min_le_right x y ts ht

omit [DecidableLE K] in
theorem dot_max (x y : Row) (ts : List K) (ht : ∀ t ∈ ts, 0 ≤ t) :
    dot x ts ≤ dot (combine max x y) ts ∧ dot y ts ≤ dot (combine max x y) ts := by
  constructor
  · rw [← dot_left x y ts]
    exact dot_order rfl rfl Int.le_max_left x y ts ht
  · rw [← dot_right x y ts]
    exact dot_order rfl rfl Int.le_max_right x y ts ht

omit [DecidableLE K] in
theorem dot_nonpos (r : Row) (ts : List K) (ht : ∀ t ∈ ts, 0 ≤ t)
    (hr : r.all (· ≤ 0) = true) : dot r ts ≤ 0 := by
  induction ts generalizing r with
  | nil => exact Std.le_refl _
  | cons t ts ih =>
    cases r with
    | nil => rw [dot_nil]; exact Std.le_refl _
    | cons p ps =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
      have hp := cast_le (K := K) hr.1
      rw [Ring.intCast_zero] at hp
      have hp' := OrderedRing.mul_le_mul_of_nonneg_right hp (ht t (by simp))
      rw [Semiring.zero_mul] at hp'
      have ih' := ih ps (fun u hu => ht u (by simp [hu])) hr.2
      simpa [dot, Semiring.add_zero] using OrderedAdd.add_le_add hp' ih'

end Row

private def Holds (ts : List K) (bounds : Bounds) (value : K) : Prop :=
  dot bounds.lower ts ≤ value ∧ value ≤ dot bounds.upper ts

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
private theorem zero_holds (ts : List K) : Holds ts boundOps.zero scalarOps.zero := by
  change dot [] ts ≤ 0 ∧ 0 ≤ dot [] ts
  simp [Row.dot_nil]

omit [LawfulOrderLT K] in
private theorem add_holds {ts : List K} {X Y : Bounds} {x y : K}
    (hx : Holds ts X x) (hy : Holds ts Y y) :
    Holds ts (boundOps.add X Y) (scalarOps.add x y) := by
  rcases hx with ⟨a, b⟩
  rcases hy with ⟨c, d⟩
  simp only [Holds, boundOps, scalarOps, Row.dot_add]
  exact ⟨OrderedAdd.add_le_add a c, OrderedAdd.add_le_add b d⟩

private theorem sub_holds {ts : List K} {X Y : Bounds} {x y : K}
    (hx : Holds ts X x) (hy : Holds ts Y y) :
    Holds ts (boundOps.sub X Y) (scalarOps.sub x y) := by
  rcases hx with ⟨a, b⟩
  rcases hy with ⟨c, d⟩
  simp only [Holds, boundOps, scalarOps, Row.dot_sub]
  grind

private theorem low_holds {ts : List K} (ht : ∀ t ∈ ts, 0 ≤ t)
    {X Y : Bounds} {x y : K} (hx : Holds ts X x) (hy : Holds ts Y y) :
    Holds ts (boundOps.low X Y) (scalarOps.low x y) := by
  rcases hx with ⟨a, b⟩
  rcases hy with ⟨c, d⟩
  obtain ⟨e, f⟩ := Row.dot_min X.lower Y.lower ts ht
  simp only [Holds, boundOps, scalarOps]
  split <;> split <;> grind

private theorem high_holds {ts : List K} (ht : ∀ t ∈ ts, 0 ≤ t)
    {X Y : Bounds} {x y : K} (hx : Holds ts X x) (hy : Holds ts Y y) :
    Holds ts (boundOps.high X Y) (scalarOps.high x y) := by
  rcases hx with ⟨a, b⟩
  rcases hy with ⟨c, d⟩
  obtain ⟨e, f⟩ := Row.dot_max X.upper Y.upper ts ht
  simp only [Holds, boundOps, scalarOps]
  split <;> split <;> grind

private inductive Each (R : α → β → Prop) : List α → List β → Prop where
  | nil : Each R [] []
  | cons : R x y → Each R xs ys → Each R (x :: xs) (y :: ys)

namespace LengthOps

private theorem insert_holds {ts : List K} (ht : ∀ t ∈ ts, 0 ≤ t) {xs ys}
    (hs : Each (Holds ts) xs ys) {X x} (hx : Holds ts X x) :
    Each (Holds ts) (insert boundOps X xs) (insert scalarOps x ys) := by
  induction hs generalizing X x with
  | nil => exact .cons hx .nil
  | cons hy _ ih => exact .cons (low_holds ht hx hy) (ih (high_holds ht hx hy))

private theorem sort_holds {ts : List K} (ht : ∀ t ∈ ts, 0 ≤ t) {xs ys}
    (hs : Each (Holds ts) xs ys) :
    Each (Holds ts) (sort boundOps xs) (sort scalarOps ys) := by
  induction hs with
  | nil => exact .nil
  | cons hx _ ih => exact insert_holds ht ih hx

private theorem scan_holds {ts : List K} (ht : ∀ t ∈ ts, 0 ≤ t)
    {ls ls' rs rs' P p} (hl : Each (Holds ts) ls ls') (hr : Each (Holds ts) rs rs')
    (hp : Holds ts P p) : Holds ts (scan boundOps P ls rs) (scan scalarOps p ls' rs') := by
  induction hl generalizing P p rs rs' with
  | nil => cases hr <;> exact zero_holds _
  | cons hL _ ih =>
    cases hr with
    | nil => exact zero_holds _
    | cons hR hrs => exact add_holds (high_holds ht (zero_holds _) (sub_holds hL hp)) (ih hrs hR)

private def EndsHold (ts : List K) (X : Bounds × Bounds) (x : K × K) :=
  Holds ts X.1 x.1 ∧ Holds ts X.2 x.2

private theorem holes_holds {ts : List K} (ht : ∀ t ∈ ts, 0 ≤ t) {xs ys}
    (h : Each (EndsHold ts) xs ys) : Holds ts (holes boundOps xs) (holes scalarOps ys) := by
  apply scan_holds ht _ _ (zero_holds _)
  · apply sort_holds ht
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons h.1 ih
  · apply sort_holds ht
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons h.2 ih

private theorem each_append {R : α → β → Prop} {as bs cs ds}
    (hab : Each R as bs) (hcd : Each R cs ds) : Each R (as ++ cs) (bs ++ ds) := by
  induction hab with
  | nil => exact hcd
  | cons h _ ih => exact .cons h ih

private theorem each_map {R : α → β → Prop} {S : γ → δ → Prop}
    {as bs} {f : α → γ} {g : β → δ} (hm : ∀ {x y}, R x y → S (f x) (g y))
    (h : Each R as bs) : Each S (as.map f) (bs.map g) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hm hx) ih

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem pairs_hold {ts : List K} {xs ys} {f g}
    (hf : ∀ {X x Y y}, EndsHold ts X x → EndsHold ts Y y → EndsHold ts (f X Y) (g x y))
    (h : Each (EndsHold ts) xs ys) : Each (EndsHold ts) (pairs f xs) (pairs g ys) := by
  induction h with
  | nil => exact .nil
  | cons hx hxs ih => exact each_append (each_map (hf hx) (.cons hx hxs)) ih

end LengthOps

theorem excessBounds_sound (w a x b y c z : Row) (ts : List K) (ht : ∀ t ∈ ts, 0 ≤ t) :
    dot (excessBounds w a x b y c z).lower ts ≤
      excess (dot w ts) (dot a ts) (dot x ts) (dot b ts) (dot y ts) (dot c ts) (dot z ts) ∧
    excess (dot w ts) (dot a ts) (dot x ts) (dot b ts) (dot y ts) (dot c ts) (dot z ts) ≤
      dot (excessBounds w a x b y c z).upper ts := by
  have he (r : Row) : Holds ts (exactRow r) (dot r ts) := ⟨Std.le_refl _, Std.le_refl _⟩
  have h₁ := add_holds (he w) (he a)
  have h₂ := add_holds h₁ (he x)
  have h₃ := add_holds h₂ (he b)
  have h₄ := add_holds h₃ (he y)
  have h₅ := add_holds h₄ (he c)
  have h₆ := add_holds h₅ (he z)
  have hi := Each.cons (show LengthOps.EndsHold ts (_,_) (_,_) from ⟨zero_holds _, he w⟩)
    (.cons (show LengthOps.EndsHold ts (_,_) (_,_) from ⟨h₁,h₂⟩)
      (.cons (show LengthOps.EndsHold ts (_,_) (_,_) from ⟨h₃,h₄⟩)
        (.cons (show LengthOps.EndsHold ts (_,_) (_,_) from ⟨h₅,h₆⟩) .nil)))
  apply sub_holds
  · apply add_holds <;> apply LengthOps.holes_holds ht <;> apply LengthOps.pairs_hold _ hi
    all_goals intro X x Y y hx hy; exact ⟨high_holds ht (zero_holds _) (sub_holds hy.1 hx.2), sub_holds hy.2 hx.1⟩
  · apply LengthOps.holes_holds ht
    apply LengthOps.pairs_hold _ hi
    intro X x Y y hx hy
    exact ⟨add_holds hx.1 hy.1, add_holds hx.2 hy.2⟩

theorem nonposLeaf_sound (w a x b y c z : Row) (ts : List K) (ht : ∀ t ∈ ts, 0 ≤ t)
    (hc : nonposLeaf w a x b y c z = true) :
    excess (dot w ts) (dot a ts) (dot x ts) (dot b ts) (dot y ts) (dot c ts) (dot z ts) ≤ 0 :=
  Std.le_trans (excessBounds_sound _ _ _ _ _ _ _ ts ht).2 (Row.dot_nonpos _ ts ht hc)

theorem positiveLeaf_sound (w a x b y c z : Row) (ts : List K) (ht : ∀ t ∈ ts, 0 ≤ t)
    (hp : 0 < dot (excessBounds w a x b y c z).lower ts) :
    0 < excess (dot w ts) (dot a ts) (dot x ts) (dot b ts) (dot y ts) (dot c ts) (dot z ts) :=
  Std.lt_of_lt_of_le hp (excessBounds_sound _ _ _ _ _ _ _ ts ht).1

omit [DecidableLE K] in
theorem dot_pos_of_two {p q : Int} {s t : K} (hp : 0 < p) (hq : 0 < q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s ∨ 0 < t) : 0 < dot [p,q] [s,t] := by
  have cast_pos {n : Int} (hn : 0 < n) : (0 : K) < (n : K) := by
    apply Classical.byContradiction
    intro h
    have h' := LinearOrder.le_of_not_lt h
    rw [← Ring.intCast_zero] at h'
    have := OrderedRing.le_of_intCast_le_intCast n 0 h'
    omega
  have hp' := cast_pos hp
  have hq' := cast_pos hq
  have h₁ := OrderedRing.mul_nonneg (Std.le_of_lt hp') hs
  have h₂ := OrderedRing.mul_nonneg (Std.le_of_lt hq') ht
  simp only [dot, List.headD_cons, List.tail_cons, Semiring.add_zero]
  rcases hst with hh | hh
  · have := OrderedRing.mul_pos hp' hh; grind
  · have := OrderedRing.mul_pos hq' hh; grind

end FourIntervals
