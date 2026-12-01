import LeanProofs.Research.LaminatedGauge.Path

namespace LeanProofs.LaminatedGauge

structure Block (n : Nat) where
  fixed : Fin (n + 1) → Option Int
  gauge : Fin (n + 1) → Option Int

def sum {m : Nat} (x : Fin m → Rat) : Rat :=
  (List.ofFn x).sum

def Block.Holds {n : Nat} (b : Block n) (x : Fin (n + 1) → Rat) (next : Rat) : Prop :=
  (∀ i k, b.fixed i = some k → x i = (k : Rat)) ∧
  (∀ i c, b.gauge i = some c → sum x - x i + next = (c : Rat))

private theorem sum_add {m : Nat} (f g : Fin m → Rat) :
    sum (fun i => f i + g i) = sum f + sum g := by
  induction m with
  | zero => simp [sum, Rat.zero_add]
  | succ m ih =>
    simp only [sum, List.ofFn_succ, List.sum_cons] at *
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind (splits := 0) only

private def point {m : Nat} (i : Fin m) (r : Rat) (j : Fin m) : Rat :=
  if j = i then r else 0

private theorem sum_map_zero (xs : List α) :
    (xs.map (fun _ => (0 : Rat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih, Rat.zero_add]

private theorem sum_point {m : Nat} (i : Fin m) (r : Rat) : sum (point i r) = r := by
  let indices := List.finRange m
  have perm : (indices.map (point i r)).Perm ((i :: indices.erase i).map (point i r)) :=
    (List.perm_cons_erase (List.mem_finRange i)).map (point i r)
  have hsum : (indices.map (point i r)).sum = ((i :: indices.erase i).map (point i r)).sum :=
    perm.foldr_eq' (f := (· + ·)) (fun a _ b _ c => Rat.add_left_comm b a c) 0
  have hzero : (indices.erase i).map (point i r) = (indices.erase i).map (fun _ => 0) := by
    apply List.map_congr_left
    intro j hj
    have hne : j ≠ i := fun h => (List.nodup_finRange m).not_mem_erase (h ▸ hj)
    simp [point, hne]
  rw [List.map_cons, List.sum_cons, hzero, sum_map_zero, Rat.add_zero] at hsum
  simpa [indices, List.finRange, List.map_ofFn, Function.comp_def, sum] using
    (show (indices.map (point i r)).sum = r by simpa [point] using hsum)

private theorem sum_zero (m : Nat) : sum (fun _ : Fin m => 0) = 0 := by
  simpa only [List.finRange, List.map_ofFn, Function.comp_def, sum] using
    sum_map_zero (List.finRange m)

private inductive Cell where
  | fixed (k : Int)
  | gauged (c : Int)
  | free

private def Block.cell {n : Nat} (b : Block n) (i : Fin n) : Cell :=
  match b.fixed i.succ, b.gauge i.succ with
  | some k, _ => .fixed k
  | none, some c => .gauged c
  | none, none => .free

private def Cell.coefficient : Cell → Nat
  | .gauged _ => 1
  | _ => 0

private def Cell.offset : Cell → Int
  | .fixed k => k
  | .gauged c => -c
  | .free => 0

private def Cell.value (h : Rat) : Cell → Rat
  | .fixed k => (k : Rat)
  | .gauged c => h - (c : Rat)
  | .free => 0

private theorem Cell.value_eq (s : Cell) (h : Rat) :
    Cell.value h s = (s.coefficient : Rat) * h + (s.offset : Rat) := by
  cases s <;> simp [Cell.value, Cell.coefficient, Cell.offset, Rat.zero_add, Rat.one_mul,
    Rat.sub_eq_add_neg]

private def Block.count {n : Nat} (b : Block n) : Nat :=
  (List.ofFn fun i => (b.cell i).coefficient).sum

private def Block.offset {n : Nat} (b : Block n) : Int :=
  (List.ofFn fun i => (b.cell i).offset).sum

private theorem Block.count_le {n : Nat} (b : Block n) : b.count ≤ n := by
  have bound {m : Nat} (f : Fin m → Cell) :
      (List.ofFn fun i => (f i).coefficient).sum ≤ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.sum_cons]
      have h := ih (fun i => f i.succ)
      have hhead : (f 0).coefficient ≤ 1 := by cases f 0 <;> simp [Cell.coefficient]
      omega
  exact bound b.cell

private theorem sum_cell_values {n : Nat} (f : Fin n → Cell) (h : Rat) :
    sum (fun i => Cell.value h (f i)) =
      ((List.ofFn fun i => (f i).coefficient).sum : Rat) * h +
      ((List.ofFn fun i => (f i).offset).sum : Int) := by
  induction n with
  | zero => simp [sum, Rat.zero_add]
  | succ n ih =>
    simp only [sum, List.ofFn_succ, List.sum_cons, Rat.natCast_add, Rat.intCast_add] at *
    rw [ih (fun i => f i.succ)]
    rw [Cell.value_eq]
    grind (splits := 0) only

-- The reference and every doubly marked nonreference constrain the auxiliary total H.
private def Compatible {n : Nat} (b : Block n) (z h : Rat) : Prop :=
  (∀ k, b.fixed 0 = some k → z = (k : Rat)) ∧
  (∀ c, b.gauge 0 = some c → h = z + (c : Rat)) ∧
  (∀ i : Fin n, ∀ k c, b.fixed i.succ = some k → b.gauge i.succ = some c →
    h = ((k + c : Int) : Rat))

private def Supported {n : Nat} (b : Block n) (u : Fin n → Rat) : Prop :=
  ∀ i, b.cell i ≠ .free → u i = 0

private def chart {n : Nat} (b : Block n) (z h : Rat) (u : Fin n → Rat) :
    Fin (n + 1) → Rat :=
  Fin.cases z (fun i => Cell.value h (b.cell i) + u i)

private def residual {n : Nat} (b : Block n) (z t h : Rat) : Rat :=
  (1 - (b.count : Rat)) * h - z - t - (b.offset : Rat)

private theorem chart_sum {n : Nat} (b : Block n) (z h : Rat) (u : Fin n → Rat) :
    sum (chart b z h u) = z + ((b.count : Rat) * h + (b.offset : Rat) + sum u) := by
  simp only [sum, List.ofFn_succ, List.sum_cons, chart, Fin.cases_zero, Fin.cases_succ]
  change z + sum (fun i => Cell.value h (b.cell i) + u i) = _
  rw [sum_add, sum_cell_values]
  rfl

private theorem chart_holds {n : Nat} {b : Block n} {z t h : Rat} {u : Fin n → Rat}
    (hc : Compatible b z h) (hu : Supported b u) (hs : sum u = residual b z t h) :
    b.Holds (chart b z h u) t ∧ sum (chart b z h u) + t = h := by
  have htotal : sum (chart b z h u) + t = h := by
    rw [chart_sum, hs, residual]
    grind (splits := 0) only
  refine ⟨⟨?_, ?_⟩, htotal⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hc.1
    · intro k hk
      have hcell : b.cell j = .fixed k := by simp [Block.cell, hk]
      have hz := hu j (by simp [hcell])
      simp [chart, hcell, hz, Cell.value, Rat.add_zero]
  · intro i c hg
    have heq : h - chart b z h u i = (c : Rat) := by
      refine Fin.cases (motive := fun i => b.gauge i = some c →
        h - chart b z h u i = (c : Rat)) ?_ (fun j => ?_) i hg
      · intro hg
        have hh := hc.2.1 c hg
        simp only [chart, Fin.cases_zero]
        grind (splits := 0) only
      · intro hg
        cases hk : b.fixed j.succ with
        | none =>
          have hcell : b.cell j = .gauged c := by simp [Block.cell, hk, hg]
          have hz := hu j (by simp [hcell])
          simp only [chart, Fin.cases_succ, hcell, Cell.value, hz, Rat.add_zero]
          grind (splits := 0) only
        | some k =>
          have hcell : b.cell j = .fixed k := by simp [Block.cell, hk]
          have hz := hu j (by simp [hcell])
          have hh := hc.2.2 j k c hk hg
          simp only [Rat.intCast_add] at hh
          simp only [chart, Fin.cases_succ, hcell, Cell.value, hz, Rat.add_zero]
          grind (splits := 0) only
    grind (splits := 0) only

private theorem read_chart {n : Nat} {b : Block n} {x : Fin (n + 1) → Rat} {t : Rat}
    (hx : b.Holds x t) :
    let h := sum x + t
    let u := fun i : Fin n => x i.succ - Cell.value h (b.cell i)
    Compatible b (x 0) h ∧ Supported b u ∧ x = chart b (x 0) h u ∧
      sum u = residual b (x 0) t h := by
  let h := sum x + t
  let u := fun i : Fin n => x i.succ - Cell.value h (b.cell i)
  have hg i c (hc : b.gauge i = some c) : h = x i + (c : Rat) := by
    have := hx.2 i c hc
    dsimp [h]
    grind (splits := 0) only
  have hchart : x = chart b (x 0) h u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [chart, Fin.cases_succ, u]
      grind (splits := 0) only
  refine ⟨⟨hx.1 0, hg 0, ?_⟩, ?_, hchart, ?_⟩
  · intro i k c hk hc
    change h = ((k + c : Int) : Rat)
    rw [hg i.succ c hc, hx.1 i.succ k hk, Rat.intCast_add]
  · intro i hi
    cases hk : b.fixed i.succ with
    | some k =>
      simp [Block.cell, hk, hx.1 i.succ k hk, Cell.value, Rat.sub_self]
    | none =>
      cases hc : b.gauge i.succ with
      | none => exact False.elim (hi (by simp [Block.cell, hk, hc]))
      | some c =>
        have hh := hg i.succ c hc
        simp only [Block.cell, hk, hc, Cell.value]
        grind (splits := 0) only
  · have hsum : h = sum (chart b (x 0) h u) + t := by
      rw [← hchart]
    change sum u = residual b (x 0) t h
    rw [chart_sum] at hsum
    unfold residual
    grind (splits := 0) only

private theorem supported_zero {n : Nat} (b : Block n) :
    Supported b (fun _ => 0) :=
  fun _ _ => rfl

private theorem supported_point {n : Nat} {b : Block n} {i : Fin n}
    (hi : b.cell i = .free) (r : Rat) : Supported b (point i r) := by
  intro j hj
  have hne : j ≠ i := fun h => hj (h ▸ hi)
  simp [point, hne]

private theorem supported_add {n : Nat} {b : Block n} {u v : Fin n → Rat}
    (hu : Supported b u) (hv : Supported b v) :
    Supported b (fun i => u i + v i) := by
  intro i hi
  change u i + v i = 0
  rw [hu i hi, hv i hi, Rat.add_zero]

private theorem eq_zero_of_no_free {n : Nat} {b : Block n} {u : Fin n → Rat}
    (hu : Supported b u) (hn : ∀ i, b.cell i ≠ .free) :
    u = fun _ => 0 :=
  funext fun i => hu i (hn i)

/-- If a free cell is available, its value absorbs the entire residual. -/
private theorem fill {n : Nat} {b : Block n} {z t h : Rat} {i : Fin n}
    (hi : b.cell i = .free) (hc : Compatible b z h) :
    b.Holds (chart b z h (point i (residual b z t h))) t ∧
      sum (chart b z h (point i (residual b z t h))) + t = h :=
  chart_holds hc (supported_point hi _) (sum_point i _)

/-- Opposite changes at two free indices preserve the auxiliary total. -/
private theorem free_subsingleton {n : Nat} {b : Block n} {x : Fin (n + 1) → Rat}
    {t h : Rat} {u : Fin n → Rat}
    (unique : ∀ y, b.Holds y t → y 0 = x 0 → y = x)
    (hc : Compatible b (x 0) h) (hu : Supported b u)
    (hx : x = chart b (x 0) h u) (hs : sum u = residual b (x 0) t h)
    {i j : Fin n} (hi : b.cell i = .free) (hj : b.cell j = .free) : i = j := by
  apply Classical.byContradiction
  intro hne
  let v := fun p => (u p + point i 1 p) + point j (-1) p
  have hv : Supported b v :=
    supported_add (supported_add hu (supported_point hi 1)) (supported_point hj (-1))
  have hsum : sum v = residual b (x 0) t h := by
    dsimp [v]
    rw [sum_add, sum_add, sum_point, sum_point, hs]
    grind (splits := 0) only
  have heq := unique _ (chart_holds hc hv hsum).1 rfl
  have hcoord := congrFun (heq.trans hx) i.succ
  simp [chart, v, point, hne, Rat.add_zero] at hcoord
  grind (splits := 0) only

private theorem eq_point_of_only_free {n : Nat} {b : Block n} {u : Fin n → Rat}
    (hu : Supported b u) {j : Fin n} (only : ∀ i, b.cell i = .free → i = j) :
    u = point j (sum u) := by
  have hpoint : u = point j (u j) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [point]
    · simpa [point, hi] using hu i (fun hf => hi (only i hf))
  have hsum : sum u = u j := (congrArg sum hpoint).trans (sum_point j (u j))
  rw [hsum]
  exact hpoint

private theorem on_int (d : Nat) (k : Int) : On d (k : Rat) := by
  exact ⟨(d : Int) * k, by rw [Rat.intCast_mul, Rat.intCast_natCast]⟩

private theorem on_add {d : Nat} {x y : Rat} (hx : On d x) (hy : On d y) :
    On d (x + y) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  exact ⟨k + l, by rw [Rat.mul_add, hk, hl, Rat.intCast_add]⟩

private theorem on_sub {d : Nat} {x y : Rat} (hx : On d x) (hy : On d y) :
    On d (x - y) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨k - l, ?_⟩
  rw [Rat.intCast_sub]
  grind (splits := 0) only

private theorem on_int_mul {d : Nat} {x : Rat} (k : Int) (hx : On d x) :
    On d ((k : Rat) * x) := by
  obtain ⟨l, hl⟩ := hx
  refine ⟨k * l, ?_⟩
  rw [Rat.intCast_mul, ← hl]
  grind (splits := 0) only

private theorem on_zero (d : Nat) : On d 0 :=
  on_int d 0

private theorem on_widen {d : Nat} {x : Rat} (f : Nat) (hx : On d x) :
    On (f * d) x := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨(f : Int) * k, by rw [Rat.natCast_mul, Rat.mul_assoc, hk,
    Rat.intCast_mul, Rat.intCast_natCast]⟩

private theorem on_point {n d : Nat} {i : Fin n} {r : Rat} (hr : On d r) (j : Fin n) :
    On d (point i r j) := by
  by_cases hj : j = i
  · simpa [point, hj] using hr
  · simpa [point, hj] using on_zero d

private theorem on_residual {n d : Nat} {b : Block n} {z t h : Rat}
    (hz : On d z) (ht : On d t) (hh : On d h) : On d (residual b z t h) := by
  have hc : On d ((1 - (b.count : Rat)) * h) := by
    simpa only [Rat.intCast_sub, Rat.intCast_one, Rat.intCast_natCast] using
      on_int_mul (1 - (b.count : Int)) hh
  exact on_sub (on_sub (on_sub hc hz) ht) (on_int d b.offset)

private theorem on_chart {n d : Nat} {b : Block n} {z h : Rat} {u : Fin n → Rat}
    (hz : On d z) (hh : On d h) (hu : ∀ i, On d (u i)) (i : Fin (n + 1)) :
    On d (chart b z h u i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hz
  · apply on_add _ (hu j)
    cases b.cell j with
    | fixed k => exact on_int d k
    | gauged c => exact on_sub hh (on_int d c)
    | free => exact on_zero d

private inductive KnownTotal where
  | constant (k : Int)
  | reference (c : Int)

private def KnownTotal.eval (s : KnownTotal) (z : Rat) : Rat :=
  match s with
  | .constant k => (k : Rat)
  | .reference c => z + (c : Rat)

private theorem KnownTotal.on_eval (s : KnownTotal) {d : Nat} {z : Rat} (hz : On d z) :
    On d (s.eval z) := by
  cases s with
  | constant k => exact on_int d k
  | reference c => exact on_add hz (on_int d c)

private def KnownTotal.row (s : KnownTotal) (q : Nat) (k : Int) : Nat × Int :=
  match s with
  | .constant c => (1, (1 - (q : Int)) * c - k)
  | .reference c => (q, (1 - (q : Int)) * c - k)

private theorem KnownTotal.row_le {n q : Nat} (s : KnownTotal) (k : Int)
    (hn : 0 < n) (hq : q ≤ n) : (s.row q k).1 ≤ n := by
  cases s with
  | constant _ => exact hn
  | reference _ => exact hq

private theorem KnownTotal.row_iff {n : Nat} (s : KnownTotal) (b : Block n) (z t : Rat) :
    let r := s.row b.count b.offset
    (r.1 : Rat) * z + t = (r.2 : Rat) ↔ residual b z t (s.eval z) = 0 := by
  cases s <;>
    simp only [KnownTotal.row, KnownTotal.eval, residual, Rat.intCast_sub, Rat.intCast_mul,
      Rat.intCast_one, Rat.intCast_natCast] <;>
    constructor <;> intro h <;> grind (splits := 0) only

private def NormalForm {n : Nat} (b : Block n) (x : Fin (n + 1) → Rat) (next : Rat) : Prop :=
  ∃ l : Link, ∃ factor : Nat, 0 < factor ∧ factor ≤ n ∧
    l.Holds (x 0) next ∧
    (∀ z t, l.Holds z t → ∃ y, y 0 = z ∧ b.Holds y t) ∧
    (∀ d, On d (x 0) → On d next → ∀ i, On (factor * d) (x i)) ∧
    (l.row ≠ none → factor = 1) ∧
    (∀ a k, l.row = some (a, k) → a ≤ n)

private theorem known_form {n : Nat} {b : Block n} {x : Fin (n + 1) → Rat} {next : Rat}
    (hn : 0 < n)
    (free_unique : ∀ i j, b.cell i = .free → b.cell j = .free → i = j)
    {s : KnownTotal} {a : Option Int} {u : Fin n → Rat}
    (ha : AnchorHolds a (x 0))
    (hc : ∀ z, AnchorHolds a z → Compatible b z (s.eval z))
    (hu : Supported b u) (hx : x = chart b (x 0) (s.eval (x 0)) u)
    (hs : sum u = residual b (x 0) next (s.eval (x 0))) : NormalForm b x next := by
  by_cases hf : ∃ i, b.cell i = .free
  · obtain ⟨j, hj⟩ := hf
    refine ⟨⟨a, none⟩, 1, Nat.one_pos, hn, ⟨ha, by simp⟩, ?_, ?_, by simp, by simp⟩
    · intro z t hl
      exact ⟨_, rfl, (fill (t := t) hj (hc z hl.1)).1⟩
    · intro d hz ht i
      have hpoint := eq_point_of_only_free hu (fun i hi => free_unique i j hi hj)
      have hH := s.on_eval hz
      rw [hx, hpoint, hs, Nat.one_mul]
      exact on_chart hz hH (fun j' => on_point (on_residual hz ht hH) j') i
  · have hnf : ∀ i, b.cell i ≠ .free := fun i hi => hf ⟨i, hi⟩
    have hzero := eq_zero_of_no_free hu hnf
    have hbal : residual b (x 0) next (s.eval (x 0)) = 0 := by
      rw [← hs, hzero, sum_zero]
    let r := s.row b.count b.offset
    refine ⟨⟨a, some r⟩, 1, Nat.one_pos, hn, ⟨ha, ?_⟩, ?_, ?_, by simp, ?_⟩
    · intro q k hk
      change some r = some (q, k) at hk
      have heq : r = (q, k) := Option.some.inj hk
      have he := (s.row_iff b (x 0) next).2 hbal
      change (r.1 : Rat) * x 0 + next = (r.2 : Rat) at he
      simpa only [heq] using he
    · intro z t hl
      have hr : (r.1 : Rat) * z + t = (r.2 : Rat) := hl.2 r.1 r.2 (by simp)
      have hres := (s.row_iff b z t).1 hr
      exact ⟨_, rfl, (chart_holds (hc z hl.1) (supported_zero b)
        ((sum_zero n).trans hres.symm)).1⟩
    · intro d hz _ i
      have hy := on_chart (b := b) (u := u) hz (s.on_eval hz) (fun j => by
        rw [hzero]
        exact on_zero d) i
      rw [← hx] at hy
      simpa only [Nat.one_mul] using hy
    · intro q k hk
      change some r = some (q, k) at hk
      have heq : r = (q, k) := Option.some.inj hk
      have hr : r.1 ≤ n := s.row_le b.offset hn b.count_le
      simpa only [heq] using hr

private theorem coefficient_factor {n q : Nat} (hn : 0 < n) (hq : q ≤ n) (hne : q ≠ 1) :
    ∃ f : Nat, 0 < f ∧ f ≤ n ∧
      ((f : Rat) = 1 - (q : Rat) ∨ (f : Rat) = -(1 - (q : Rat))) := by
  cases q with
  | zero =>
    refine ⟨1, Nat.one_pos, hn, Or.inl ?_⟩
    grind (splits := 0) only
  | succ q =>
    refine ⟨q, by omega, by omega, Or.inr ?_⟩
    rw [Rat.natCast_add]
    grind (splits := 0) only

private theorem free_form {n : Nat} {b : Block n} {x : Fin (n + 1) → Rat} {next h : Rat}
    (hn : 0 < n) (unique : ∀ y, b.Holds y next → y 0 = x 0 → y = x)
    {u : Fin n → Rat} (ha : AnchorHolds (b.fixed 0) (x 0))
    (hc : ∀ z h, AnchorHolds (b.fixed 0) z → Compatible b z h)
    (hH : sum x + next = h) (hu : Supported b u) (hx : x = chart b (x 0) h u)
    (hs : sum u = residual b (x 0) next h) : NormalForm b x next := by
  -- If H can vary, a free cell or a zero coefficient would leave a second solution.
  have htotal_unique {y : Fin (n + 1) → Rat}
      (hy : b.Holds y next) (href : y 0 = x 0) (hnew : sum y + next = h + 1) : False := by
    rw [unique y hy href, hH] at hnew
    grind (splits := 0) only
  have hnf (i : Fin n) : b.cell i ≠ .free := by
    intro hi
    have ⟨hy, hnew⟩ := fill (t := next) hi (hc (x 0) (h + 1) ha)
    exact htotal_unique hy rfl hnew
  have hzero := eq_zero_of_no_free hu hnf
  have hbal : residual b (x 0) next h = 0 := by
    rw [← hs, hzero, sum_zero]
  have hq : b.count ≠ 1 := by
    intro heq
    have hres : residual b (x 0) next (h + 1) = 0 := by
      unfold residual at hbal ⊢
      rw [heq] at hbal ⊢
      grind (splits := 0) only
    have ⟨hy, hnew⟩ := chart_holds (hc (x 0) (h + 1) ha) (supported_zero b)
      ((sum_zero n).trans hres.symm)
    exact htotal_unique hy rfl hnew
  have hcoef : 1 - (b.count : Rat) ≠ 0 := by
    intro heq
    apply hq
    apply Rat.natCast_inj.mp
    grind (splits := 0) only
  obtain ⟨factor, hpos, hbound, hsign⟩ := coefficient_factor hn b.count_le hq
  refine ⟨⟨b.fixed 0, none⟩, factor, hpos, hbound, ⟨ha, by simp⟩, ?_, ?_, by simp, by simp⟩
  · intro z t hl
    let H := (z + t + (b.offset : Rat)) / (1 - (b.count : Rat))
    have hmul := Rat.div_mul_cancel (a := z + t + (b.offset : Rat)) hcoef
    change H * (1 - (b.count : Rat)) = z + t + (b.offset : Rat) at hmul
    have hres : residual b z t H = 0 := by
      unfold residual
      grind (splits := 0) only
    exact ⟨_, rfl, (chart_holds (hc z H hl.1) (supported_zero b)
      ((sum_zero n).trans hres.symm)).1⟩
  · intro d hz ht i
    have hmul : (1 - (b.count : Rat)) * h = x 0 + next + (b.offset : Rat) := by
      unfold residual at hbal
      grind (splits := 0) only
    have hrhs := on_add (on_add hz ht) (on_int d b.offset)
    have hp : On d ((factor : Rat) * h) := by
      rcases hsign with heq | heq
      · rw [heq, hmul]
        exact hrhs
      · rw [heq, Rat.neg_mul, hmul]
        simpa only [Rat.sub_eq_add_neg, Rat.zero_add] using on_sub (on_zero d) hrhs
    have hscaled : On (factor * d) h := by
      obtain ⟨k, hk⟩ := hp
      refine ⟨k, ?_⟩
      rw [Rat.natCast_mul]
      grind (splits := 0) only
    have hy := on_chart (b := b) (u := u) (on_widen factor hz) hscaled (fun j => by
      rw [hzero]
      exact on_zero (factor * d)) i
    rw [← hx] at hy
    exact hy

/-- A block locally unique at a fixed reference and successor eliminates to an
optional integer anchor, an optional row, and a bounded denominator factor.
When the link has a row, the reconstruction factor is one. -/
theorem local_elimination {n : Nat} (b : Block n) (x : Fin (n + 1) → Rat) (next : Rat)
    (hn : 0 < n) (hx : b.Holds x next)
    (unique : ∀ y, b.Holds y next → y 0 = x 0 → y = x) :
    ∃ l : Link, ∃ factor : Nat, 0 < factor ∧ factor ≤ n ∧
      l.Holds (x 0) next ∧
      (∀ z t, l.Holds z t → ∃ y, y 0 = z ∧ b.Holds y t) ∧
      (∀ d, On d (x 0) → On d next → ∀ i, On (factor * d) (x i)) ∧
      (l.row ≠ none → factor = 1) ∧
      (∀ a k, l.row = some (a, k) → a ≤ n) := by
  change NormalForm b x next
  let H := sum x + next
  let u := fun i : Fin n => x i.succ - Cell.value H (b.cell i)
  have hread : Compatible b (x 0) H ∧ Supported b u ∧
      x = chart b (x 0) H u ∧ sum u = residual b (x 0) next H := read_chart hx
  obtain ⟨hc, hu, hchart, hs⟩ := hread
  have free_unique (i j : Fin n) (hi : b.cell i = .free) (hj : b.cell j = .free) : i = j :=
    free_subsingleton unique hc hu hchart hs hi hj
  by_cases hd : ∃ i : Fin n, ∃ k c, b.fixed i.succ = some k ∧ b.gauge i.succ = some c
  · obtain ⟨i, k, c, hk, hg⟩ := hd
    let K := k + c
    have hH : H = (K : Rat) := hc.2.2 i k c hk hg
    let s := KnownTotal.constant K
    have hEval : H = s.eval (x 0) := hH
    rw [hEval] at hchart hs
    cases hcap : b.gauge 0 with
    | none =>
      refine known_form hn free_unique (s := s) (a := b.fixed 0) hc.1 ?_ hu hchart hs
      intro z hz
      refine ⟨hz, ?_, ?_⟩
      · simp [hcap]
      · intro j k' c' hkj hcj
        exact hH.symm.trans (hc.2.2 j k' c' hkj hcj)
    | some cap =>
      -- The integer total and the gauge at the reference together anchor z.
      have hz0 : x 0 = ((K - cap : Int) : Rat) := by
        have heq := hc.2.1 cap hcap
        rw [Rat.intCast_sub]
        grind (splits := 0) only
      refine known_form hn free_unique (s := s) (a := some (K - cap))
        (by intro a ha; simpa [← Option.some.inj ha] using hz0) ?_ hu hchart hs
      intro z hz
      have hz' : z = x 0 := (hz _ rfl).trans hz0.symm
      rw [hz', ← hEval]
      exact hc
  · cases hcap : b.gauge 0 with
    | some cap =>
      let s := KnownTotal.reference cap
      have hEval : H = s.eval (x 0) := hc.2.1 cap hcap
      rw [hEval] at hchart hs
      refine known_form hn free_unique (s := s) (a := b.fixed 0) hc.1 ?_ hu hchart hs
      intro z hz
      refine ⟨hz, ?_, ?_⟩
      · intro c hc'
        have heq := Option.some.inj (hcap.symm.trans hc')
        cases heq
        rfl
      · exact fun i k c hk hg => False.elim (hd ⟨i, k, c, hk, hg⟩)
    | none =>
      refine free_form hn unique hc.1 ?_ rfl hu hchart hs
      intro z h hz
      refine ⟨hz, by simp [hcap], ?_⟩
      exact fun i k c hk hg => False.elim (hd ⟨i, k, c, hk, hg⟩)

end LeanProofs.LaminatedGauge
