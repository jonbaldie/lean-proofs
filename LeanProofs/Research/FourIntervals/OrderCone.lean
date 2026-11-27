import LeanProofs.Research.FourIntervals.Length

namespace FourIntervals.OrderCone

open Lean.Grind Std

abbrev Point (K : Type u) := Fin 7 → K

/-- A homogeneous linear form with integer coefficients. -/
inductive Form where
  | zero
  | coord (i : Fin 7)
  | add (a b : Form)
  | sub (a b : Form)

def Form.eval [Field K] (p : Point K) : Form → K
  | .zero => 0
  | .coord i => p i
  | .add a b => a.eval p + b.eval p
  | .sub a b => a.eval p - b.eval p

theorem Form.eval_linear [Field K] (l : Form) (p q : Point K) (s t : K) :
    l.eval (fun i => s * p i + t * q i) = s * l.eval p + t * l.eval q := by
  induction l <;> simp only [Form.eval, *] <;> grind

/-- Each comparison is a closed halfspace, with its left form at most its right. -/
structure Piece where
  comparisons : List (Form × Form)
  form : Form

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

def On (p : Point K) (walls : List (Form × Form)) : Prop :=
  ∀ h ∈ walls, h.1.eval p ≤ h.2.eval p

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem on_append (p : Point K) (l r : List (Form × Form)) :
    On p (l ++ r) ↔ On p l ∧ On p r := by simp [On, or_imp, _root_.forall_and]

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem on_cons (p : Point K) (a b : Form) (r : List (Form × Form)) :
    On p ((a,b) :: r) ↔ a.eval p ≤ b.eval p ∧ On p r := by simp [On]

omit [DecidableLE K] in
theorem cone_closed_under_mix {p q : Point K} {walls : List (Form × Form)}
    (hp : On p walls) (hq : On q walls) {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    On (fun i => s * p i + t * q i) walls := by
  intro h hm
  rw [Form.eval_linear, Form.eval_linear]
  exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left (hp h hm) hs)
    (OrderedRing.mul_le_mul_of_nonneg_left (hq h hm) ht)

private inductive Expr where
  | zero
  | coord (i : Fin 7)
  | add (a b : Expr)
  | sub (a b : Expr)
  | low (a b : Expr)
  | high (a b : Expr)

private def syntaxOps : LengthOps Expr := ⟨.zero, .add, .sub, .low, .high⟩

private def Expr.eval (p : Point K) : Expr → K
  | .zero => 0
  | .coord i => p i
  | .add a b => scalarOps.add (a.eval p) (b.eval p)
  | .sub a b => scalarOps.sub (a.eval p) (b.eval p)
  | .low a b => scalarOps.low (a.eval p) (b.eval p)
  | .high a b => scalarOps.high (a.eval p) (b.eval p)

private def join (op : Form → Form → Form) (a b : Piece) : Piece :=
  ⟨a.comparisons ++ b.comparisons, op a.form b.form⟩

private def branch (takeLow : Bool) (a b : Piece) : Piece :=
  ⟨(a.form,b.form) :: (a.comparisons ++ b.comparisons), if takeLow then a.form else b.form⟩

private def ordered (p : Point K) (takeLow : Bool) (a b : Piece) : Piece :=
  if a.form.eval p ≤ b.form.eval p then branch takeLow a b else branch takeLow b a

private def Expr.choose (p : Point K) : Expr → Piece
  | .zero => ⟨[], .zero⟩
  | .coord i => ⟨[], .coord i⟩
  | .add a b => join .add (a.choose p) (b.choose p)
  | .sub a b => join .sub (a.choose p) (b.choose p)
  | .low a b => ordered p true (a.choose p) (b.choose p)
  | .high a b => ordered p false (a.choose p) (b.choose p)

private def Valid (p : Point K) (piece : Piece) (f : Point K → K) : Prop :=
  On p piece.comparisons ∧ ∀ q, On q piece.comparisons → f q = piece.form.eval q

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem valid_join (p : Point K) {a b : Piece} {f g : Point K → K}
    (ha : Valid p a f) (hb : Valid p b g) (op : Form → Form → Form) (act : K → K → K)
    (he : ∀ q : Point K, (op a.form b.form).eval q = act (a.form.eval q) (b.form.eval q)) :
    Valid p (join op a b) (fun q => act (f q) (g q)) := by
  refine ⟨(on_append ..).mpr ⟨ha.1,hb.1⟩, ?_⟩
  intro q h
  obtain ⟨hl,hr⟩ := (on_append ..).mp h
  change act (f q) (g q) = _
  rw [ha.2 q hl, hb.2 q hr, ← he q]
  rfl

private theorem valid_ordered (p : Point K) {a b : Piece} {f g : Point K → K}
    (ha : Valid p a f) (hb : Valid p b g) (lo : Bool) :
    Valid p (ordered p lo a b)
      (fun q => if lo then scalarOps.low (f q) (g q) else scalarOps.high (f q) (g q)) := by
  unfold ordered
  split <;> rename_i h
  all_goals
    refine ⟨(on_cons ..).mpr ⟨by grind, (on_append ..).mpr ?_⟩, ?_⟩
    · first | exact ⟨ha.1,hb.1⟩ | exact ⟨hb.1,ha.1⟩
    intro q hq
    obtain ⟨hs,hab⟩ := (on_cons ..).mp hq
    obtain ⟨hl,hr⟩ := (on_append ..).mp hab
    have hf := ha.2 q (by assumption)
    have hg := hb.2 q (by assumption)
    cases lo <;> simp only [branch, scalarOps, hf, hg, Bool.false_eq_true, ↓reduceIte] <;> split <;> grind

private theorem choose_valid (p : Point K) (e : Expr) :
    Valid p (e.choose p) (fun q => e.eval q) := by
  induction e with
  | zero | coord => exact ⟨by simp [Expr.choose, On], fun _ _ => rfl⟩
  | add _ _ a b => exact valid_join p a b .add (· + ·) (fun _ => rfl)
  | sub _ _ a b => exact valid_join p a b .sub (· - ·) (fun _ => rfl)
  | low _ _ a b => exact valid_ordered p a b true
  | high _ _ a b => exact valid_ordered p a b false

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem eval_insert (p : Point K) (e : Expr) (xs : List Expr) :
    (syntaxOps.insert e xs).map (Expr.eval p) =
      scalarOps.insert (e.eval p) (xs.map (Expr.eval p)) := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (List.cons (scalarOps.low (e.eval p) (x.eval p))) (ih (.high e x))

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem eval_sort (p : Point K) (xs : List Expr) :
    (syntaxOps.sort xs).map (Expr.eval p) = scalarOps.sort (xs.map (Expr.eval p)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [LengthOps.sort, List.map_cons, eval_insert, ih]

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem eval_scan (p : Point K) (prev : Expr) (xs ys : List Expr) :
    (syntaxOps.scan prev xs ys).eval p =
      scalarOps.scan (prev.eval p) (xs.map (Expr.eval p)) (ys.map (Expr.eval p)) := by
  induction xs generalizing prev ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => exact congrArg (scalarOps.add (scalarOps.high 0 (x.eval p - prev.eval p))) (ih y ys)

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem eval_holes (p : Point K) (xs : List (Expr × Expr)) :
    (syntaxOps.holes xs).eval p =
      scalarOps.holes (xs.map fun (l,r) => (l.eval p, r.eval p)) := by
  simp only [LengthOps.holes, eval_scan, eval_sort, List.map_map]
  rfl

private def formula : Expr :=
  syntaxOps.excess (.coord 0) (.coord 1) (.coord 2) (.coord 3) (.coord 4) (.coord 5) (.coord 6)

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem eval_formula (p : Point K) :
    formula.eval p = excess (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) := by
  unfold formula LengthOps.excess
  change scalarOps.sub (scalarOps.add ((syntaxOps.holes _).eval p) ((syntaxOps.holes _).eval p))
    ((syntaxOps.holes _).eval p) = _
  rw [eval_holes, eval_holes]
  rfl

/-- The whole closed cone selected at a point, including all its ties. -/
def selected (p : Point K) : Piece := formula.choose p

/-- Every parameter point lies in an explicitly selected closed polyhedral cone.
    Throughout that cone the four-interval length excess is a homogeneous linear form. -/
theorem linear_on_selected_cone (p : Point K) :
    On p (selected p).comparisons ∧ ∀ q : Point K, On q (selected p).comparisons →
      excess (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) = (selected p).form.eval q := by
  obtain ⟨hp,he⟩ := choose_valid p formula
  exact ⟨hp, fun q h => (eval_formula q).symm.trans (he q h)⟩

private def combine (as bs : List Piece) (f : Piece → Piece → List Piece) : List Piece :=
  as.flatMap fun a => bs.flatMap fun b => f a b

private def Expr.pieces : Expr → List Piece
  | .zero => [⟨[], .zero⟩]
  | .coord i => [⟨[], .coord i⟩]
  | .add a b => combine a.pieces b.pieces fun x y => [join .add x y]
  | .sub a b => combine a.pieces b.pieces fun x y => [join .sub x y]
  | .low a b => combine a.pieces b.pieces fun x y => [branch true x y, branch true y x]
  | .high a b => combine a.pieces b.pieces fun x y => [branch false x y, branch false y x]

private theorem mem_combine {a b c : Piece} {as bs : List Piece} {f}
    (ha : a ∈ as) (hb : b ∈ bs) (hc : c ∈ f a b) : c ∈ combine as bs f :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, hc⟩⟩

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem choose_mem (p : Point K) (e : Expr) : e.choose p ∈ e.pieces := by
  induction e with
  | zero | coord => simp [Expr.pieces, Expr.choose]
  | add _ _ a b | sub _ _ a b => exact mem_combine a b (List.Mem.head _)
  | low _ _ a b | high _ _ a b =>
    apply mem_combine a b
    simp only [Expr.choose, ordered]
    split <;> simp

/-- This finite cover is independent of the point and of the ordered field.
    The list contains both branches of each comparison in the excess formula. -/
def pieces : List Piece := formula.pieces

theorem finite_linear_cover (p : Point K) :
    ∃ c ∈ pieces, On p c.comparisons ∧ ∀ q : Point K, On q c.comparisons →
      excess (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) = c.form.eval q :=
  ⟨selected p, choose_mem p formula, linear_on_selected_cone p⟩

end FourIntervals.OrderCone
