import LeanProofs.Research.LaminatedGauge.Plan

namespace LeanProofs.LaminatedGauge

open Lean.Grind Std

private def nextValue (k : Nat) (a : Rat) : Rat :=
  (((k : Rat) * a).ceil : Rat) - (k : Rat) * a

private theorem nextValue_mem (k : Nat) (a : Rat) :
    0 ≤ nextValue k a ∧ nextValue k a < 1 := by
  have hlo := Rat.le_ceil (x := (k : Rat) * a)
  have hhi := Rat.ceil_lt (x := (k : Rat) * a)
  unfold nextValue
  grind

private theorem nextValue_grid {L : Nat} (k : Fin (L + 1) → Nat) (a : Rat)
    (h : ∃ m : Int, ((List.ofFn k).prod : Rat) * a = (m : Rat)) :
    ∃ m : Int, ((List.ofFn fun i : Fin L => k i.succ).prod : Rat) *
      nextValue (k 0) a = (m : Rat) := by
  let d := (List.ofFn fun i : Fin L => k i.succ).prod
  obtain ⟨m, hm⟩ := h
  have he : ((k 0 : Rat) * (d : Rat)) * a = (m : Rat) := by
    simpa only [List.ofFn_succ (f := k), List.prod_cons, Rat.natCast_mul] using hm
  refine ⟨(d : Int) * ((k 0 : Rat) * a).ceil - m, ?_⟩
  change (d : Rat) * nextValue (k 0) a = _
  simp only [nextValue, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast]
  grind

/-- Clear the remaining denominator at each step. The terminal value is an integer
in the half-open unit interval, so it is zero. -/
private theorem successiveValues {L : Nat} (k : Fin L → Nat) (a : Rat)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hstart : L = 0 → a < 1)
    (hgrid : ∃ m : Int, ((List.ofFn k).prod : Rat) * a = (m : Rat)) :
    ∃ values : Fin (L + 1) → Rat,
      values 0 = a ∧ values (Fin.last L) = 0 ∧
      (∀ i, 0 ≤ values i ∧ values i ≤ 1) ∧
      ∀ r : Fin L, values r.succ = nextValue (k r) (values r.castSucc) := by
  induction L generalizing a with
  | zero =>
    obtain ⟨m, hm⟩ := hgrid
    have hm' : a = (m : Rat) := by
      simpa only [List.ofFn_zero, List.prod_nil, Rat.natCast_ofNat, Rat.one_mul] using hm
    have hlo : 0 ≤ m := Rat.intCast_nonneg.mp (hm' ▸ ha)
    have hhi : m < 1 := Rat.intCast_lt_intCast.mp
      (show (m : Rat) < ((1 : Int) : Rat) from hm' ▸ hstart rfl)
    have hz : a = 0 := by rw [hm', show m = 0 by omega]; rfl
    exact ⟨fun _ => 0, hz.symm, rfl, fun _ => by change (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 1; decide, fun r => Fin.elim0 r⟩
  | succ L ih =>
    have hmem := nextValue_mem (k 0) a
    obtain ⟨tail, hzero, hlast, hbox, hstep⟩ :=
      ih (fun i => k i.succ) (nextValue (k 0) a) hmem.1 (Rat.le_of_lt hmem.2)
        (fun _ => hmem.2) (nextValue_grid k a hgrid)
    refine ⟨Fin.cases a tail, rfl, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last]; exact hlast
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨ha, ha'⟩
      · exact hbox j
    · intro r
      refine Fin.cases ?_ (fun s => ?_) r
      · exact hzero
      · exact hstep s

private def sumFn {n : Nat} (f : Fin n → Rat) : Rat := (List.ofFn f).sum

private theorem sumFn_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    sumFn f = f 0 + sumFn (fun i => f i.succ) := by
  simp only [sumFn, List.ofFn_succ (f := f), List.sum_cons]

private theorem sumFn_const (n : Nat) (a : Rat) :
    sumFn (fun _ : Fin n => a) = (n : Rat) * a := by
  induction n with
  | zero => simp [sumFn, Rat.zero_mul]
  | succ n ih =>
    rw [sumFn_succ, ih]
    grind

private theorem sumFn_le {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    sumFn f ≤ sumFn g := by
  induction n with
  | zero => simp [sumFn]
  | succ n ih =>
    rw [sumFn_succ, sumFn_succ]
    have hhead := h 0
    have htail := ih (fun i => h i.succ)
    grind

private theorem sumFn_sub {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFn (fun i => c - f i) = (n : Rat) * c - sumFn f := by
  induction n with
  | zero => simp [sumFn, Rat.zero_mul]; grind
  | succ n ih =>
    rw [sumFn_succ, sumFn_succ, ih]
    grind

private def selected {k n : Nat} (hk : k ≤ n) (i : Fin k) : Fin (n + 1) :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

private def unselected {k n : Nat} (hk : k ≤ n) (i : Fin (n - k)) : Fin (n + 1) :=
  ⟨k + i.val + 1, by have := i.isLt; omega⟩

private theorem sumFn_eq {a b : Nat} (h : a = b) (f : Fin a → Rat) (g : Fin b → Rat)
    (hf : ∀ i j, i.val = j.val → f i = g j) : sumFn f = sumFn g := by
  subst b
  congr 1
  funext i
  exact hf i i rfl

private theorem sumFn_partition {k n : Nat} (hk : k ≤ n) (f : Fin (n + 1) → Rat) :
    sumFn f = f 0 + sumFn (fun i => f (selected hk i)) +
      sumFn (fun i => f (unselected hk i)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sumFn_succ]
  have hsplit : sumFn (fun i : Fin (k + t) => f i.succ) =
      sumFn (fun i : Fin k => f (selected hk i)) +
      sumFn (fun i : Fin t => f ⟨k + i.val + 1, by have := i.isLt; omega⟩) := by
    unfold sumFn
    rw [List.ofFn_add (n := k) (m := t), List.sum_append]
    rfl
  rw [hsplit]
  have hu : sumFn (fun i : Fin t => f ⟨k + i.val + 1, by have := i.isLt; omega⟩) =
      sumFn (fun i => f (unselected hk i)) := by
    apply sumFn_eq (by omega)
    intro i j hij
    congr 1
    apply Fin.ext
    simp only [unselected, hij]
  rw [hu]
  grind

/-- Sum the selected nonreference readings and subtract (k-1) times the
reference reading. The selected nonreference losses cancel. -/
private theorem ringContrast {n L k : Nat} (hk : k ≤ n) (y : Profile n L) (r : Fin L) :
    sumFn (fun i => complementary (r, selected hk i) y) -
      ((k : Rat) - 1) * complementary (r, 0) y =
    (k : Rat) * y (r, 0) + nextRef y r + sumFn (fun i => y (r, unselected hk i)) := by
  let total := sumFn (course y r)
  have hpart : total = y (r, 0) + sumFn (fun i => y (r, selected hk i)) +
      sumFn (fun i => y (r, unselected hk i)) := sumFn_partition hk (course y r)
  have hread (j : Fin (n + 1)) :
      complementary (r, j) y = (total + nextRef y r) - y (r, j) := by
    change total - y (r, j) + nextRef y r = _
    grind
  simp only [hread, sumFn_sub]
  grind

private def upperCourse (r : Nat) : Bool := decide (r % 2 = 0)

private def background (r : Nat) : Nat := if upperCourse r then 0 else 1

private def bandAt (upper : Bool) (c : Int) : Band :=
  if upper then ⟨some (c - 1), some c⟩ else ⟨some c, some (c + 1)⟩

private def upperAt (r k i : Nat) : Bool :=
  if 0 < i ∧ i ≤ k then upperCourse r else !upperCourse r

private def cap (n k r : Nat) (a : Rat) : Int :=
  ((k : Rat) * a).ceil + ((n - k : Nat) : Int) * (background r : Int)

private def widthOnePlan {n L : Nat} (k : Fin L → Nat) (a : Fin (L + 1) → Rat) :
    Plan n L := fun (r, i) => bandAt (upperAt r.val (k r) i.val) (cap n (k r) r.val (a r.castSucc))

private def witness {n L : Nat} (k : Fin L → Nat) (a : Fin (L + 1) → Rat) :
    Profile n L := fun (r, i) => if i.val ≤ k r then a r.castSucc else (background r.val : Rat)

/-- Extend the reference coordinates by the fixed terminal value. -/
private def referenceValue {n L : Nat} (y : Profile n L) (i : Fin (L + 1)) : Rat :=
  if h : i.val < L then y (⟨i.val, h⟩, 0) else 0

private theorem referenceValue_here {n L : Nat} (y : Profile n L) (r : Fin L) :
    referenceValue y r.castSucc = y (r, 0) := by
  simp [referenceValue, r.isLt]

private theorem referenceValue_next {n L : Nat} (y : Profile n L) (r : Fin L) :
    referenceValue y r.succ = nextRef y r := by
  rfl

private theorem referenceValue_last {n L : Nat} (y : Profile n L) :
    referenceValue y (Fin.last L) = 0 := by simp [referenceValue]

private theorem witness_reference {n L : Nat} (k : Fin L → Nat) (a : Fin (L + 1) → Rat)
    (hlast : a (Fin.last L) = 0) (i : Fin (L + 1)) :
    referenceValue (witness (n := n) k a) i = a i := by
  unfold referenceValue
  split
  · simp [witness]
  · have h : i = Fin.last L := Fin.ext (by have := i.isLt; simp; omega)
    rw [h, hlast]

private theorem witness_read {n L : Nat} (k : Fin L → Nat) (a : Fin (L + 1) → Rat)
    (hk : ∀ r, k r ≤ n) (hlast : a (Fin.last L) = 0)
    (hstep : ∀ r : Fin L, a r.succ = nextValue (k r) (a r.castSucc))
    (r : Fin L) (i : Fin (n + 1)) :
    complementary (r, i) (witness (n := n) k a) =
      (cap n (k r) r.val (a r.castSucc) : Rat) + (a r.castSucc - witness k a (r, i)) := by
  let x := witness (n := n) k a
  have hpart := sumFn_partition (hk r) (course x r)
  have href : x (r, 0) = a r.castSucc := by simp [x, witness]
  have hs : (fun j => x (r, selected (hk r) j)) = fun _ => a r.castSucc := by
    funext j
    have hj : j.val + 1 ≤ k r := j.isLt
    simp [x, witness, selected, hj]
  have hu : (fun j => x (r, unselected (hk r) j)) = fun _ => (background r.val : Rat) := by
    funext j
    have hj : ¬ k r + j.val + 1 ≤ k r := by omega
    simp [x, witness, unselected, hj]
  change sumFn (course x r) = x (r, 0) +
    sumFn (fun j => x (r, selected (hk r) j)) +
    sumFn (fun j => x (r, unselected (hk r) j)) at hpart
  rw [href, hs, hu, sumFn_const, sumFn_const] at hpart
  have hnext : nextRef x r = a r.succ := (referenceValue_next x r).symm.trans
    (witness_reference k a hlast r.succ)
  change sumFn (course x r) - x (r, i) + nextRef x r = _ + (a r.castSucc - x (r, i))
  rw [hpart, hnext, hstep]
  simp only [cap, nextValue, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
  grind

private theorem bandAt_width (u : Bool) (c : Int) :
    ∃ b : Int, (bandAt u c).lower = some b ∧ (bandAt u c).upper = some (b + 1) := by
  cases u
  · exact ⟨c, rfl, rfl⟩
  · refine ⟨c - 1, rfl, ?_⟩
    simp [bandAt]

private theorem bandAt_observe (u : Bool) (c : Int) (v : Rat)
    (h : if u then (c : Rat) - 1 ≤ v ∧ v ≤ (c : Rat)
      else (c : Rat) ≤ v ∧ v ≤ (c : Rat) + 1) :
    (∀ b : Int, (bandAt u c).lower = some b → (b : Rat) ≤ v) ∧
    (∀ b : Int, (bandAt u c).upper = some b → v ≤ (b : Rat)) := by
  cases u
  · simpa [bandAt] using h
  · simpa [bandAt] using h

private theorem witness_feasible {n L : Nat} (k : Fin L → Nat) (a : Fin (L + 1) → Rat)
    (hk : ∀ r, k r ≤ n) (hlast : a (Fin.last L) = 0)
    (hbox : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hstep : ∀ r : Fin L, a r.succ = nextValue (k r) (a r.castSucc)) :
    Feasible (widthOnePlan (n := n) k a).rows (witness k a) := by
  apply Plan.observe_iff.mpr
  intro (r, i)
  have hread := witness_read k a hk hlast hstep r i
  have hlo := (hbox r.castSucc).1
  have hhi := (hbox r.castSucc).2
  refine ⟨?_, bandAt_observe _ _ _ ?_⟩
  · by_cases hi : i.val ≤ k r
    · simpa [witness, hi] using hbox r.castSucc
    · cases he : upperCourse r.val <;> simp [witness, hi, background, he] <;> decide
  · rw [hread]
    by_cases hi : i.val ≤ k r
    · simp only [witness, ite_eq_left hi]
      split <;> grind
    · cases he : upperCourse r.val <;>
        simp [upperAt, he, witness, hi, background] <;> grind

/-- The gauge caps bound the contrast. The box bounds allow the unselected
losses to be dropped in the same direction. -/
private theorem course_bound {n L : Nat} (k : Fin L → Nat) (a : Fin (L + 1) → Rat)
    (hk : ∀ r, 1 ≤ k r ∧ k r ≤ n) (y : Profile n L)
    (hy : Feasible (widthOnePlan k a).rows y) (r : Fin L) :
    let c : Rat := (((k r : Rat) * a r.castSucc).ceil : Rat)
    let v := (k r : Rat) * y (r, 0) + nextRef y r
    if upperCourse r.val then v ≤ c else c ≤ v := by
  dsimp only
  let c := cap n (k r) r.val (a r.castSucc)
  let readSelected := fun i => complementary (r, selected (hk r).2 i) y
  let rest := fun i => y (r, unselected (hk r).2 i)
  have hcontrast := ringContrast (hk r).2 y r
  change sumFn readSelected - ((k r : Rat) - 1) * complementary (r, 0) y =
    (k r : Rat) * y (r, 0) + nextRef y r + sumFn rest at hcontrast
  have obs := Plan.observe_iff.mp hy
  have hnonneg : 0 ≤ (k r : Rat) - 1 := by
    have hkr : (1 : Rat) ≤ (k r : Rat) := Rat.natCast_le_natCast.mpr (hk r).1
    grind
  have hsel (i : Fin (k r)) :
      upperAt r.val (k r) (selected (hk r).2 i).val = upperCourse r.val := by
    have hi : i.val + 1 ≤ k r := i.isLt
    simp [upperAt, selected, hi]
  cases he : upperCourse r.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : (k r : Rat) * (c : Rat) ≤ sumFn readSelected := by
      rw [← sumFn_const (k r) (c : Rat)]
      apply sumFn_le
      intro i
      exact (obs (r, selected (hk r).2 i)).2.1 c (by
        simp [widthOnePlan, hsel i, he, bandAt, c])
    have hr : complementary (r, 0) y ≤ (c : Rat) :=
      (obs (r, 0)).2.2 c (by simp [widthOnePlan, upperAt, he, bandAt, c])
    have hm := Rat.mul_le_mul_of_nonneg_left hr hnonneg
    have hu : sumFn rest ≤ ((n - k r : Nat) : Rat) := by
      have hb := sumFn_le (f := rest) (g := fun _ => 1)
        (fun i => (obs (r, unselected (hk r).2 i)).1.2)
      simpa only [sumFn_const, Rat.mul_one] using hb
    have hc : (c : Rat) = (((k r : Rat) * a r.castSucc).ceil : Rat) + ((n - k r : Nat) : Rat) := by
      simp [c, cap, background, he, Int.mul_one, Rat.intCast_natCast]
    grind
  · simp only [↓reduceIte]
    have hs : sumFn readSelected ≤ (k r : Rat) * (c : Rat) := by
      rw [← sumFn_const (k r) (c : Rat)]
      apply sumFn_le
      intro i
      exact (obs (r, selected (hk r).2 i)).2.2 c (by
        simp [widthOnePlan, hsel i, he, bandAt, c])
    have hr : (c : Rat) ≤ complementary (r, 0) y :=
      (obs (r, 0)).2.1 c (by simp [widthOnePlan, upperAt, he, bandAt, c])
    have hm := Rat.mul_le_mul_of_nonneg_left hr hnonneg
    have hu : 0 ≤ sumFn rest := by
      have hb := sumFn_le (f := fun _ => 0) (g := rest)
        (fun i => (obs (r, unselected (hk r).2 i)).1.1)
      simpa only [sumFn_const, Rat.mul_zero] using hb
    have hc : (c : Rat) = (((k r : Rat) * a r.castSucc).ceil : Rat) := by
      simp [c, cap, background, he, Int.mul_zero, Int.add_zero]
    grind

private theorem upperCourse_succ (r : Nat) : upperCourse (r + 1) = !upperCourse r := by
  unfold upperCourse
  by_cases h : r % 2 = 0
  · have hn : (r + 1) % 2 ≠ 0 := by omega
    simp [h, hn]
  · have hn : (r + 1) % 2 = 0 := by omega
    simp [h, hn]

/-- Back-substitute from the terminal reference. Each successive ring supplies
the opposite inequality, so the entrance reference has an upper bound. -/
private theorem reference_bound {n L : Nat} (k : Fin L → Nat) (a : Fin (L + 1) → Rat)
    (hk : ∀ r, 1 ≤ k r ∧ k r ≤ n) (y : Profile n L)
    (hy : Feasible (widthOnePlan k a).rows y)
    (hlast : a (Fin.last L) = 0)
    (hstep : ∀ r : Fin L, a r.succ = nextValue (k r) (a r.castSucc))
    (i : Fin (L + 1)) :
    if upperCourse i.val then referenceValue y i ≤ a i else a i ≤ referenceValue y i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [referenceValue_last, hlast]
    split <;> exact Rat.le_refl
  | cast r ih =>
    have hnext : upperCourse r.succ.val = !upperCourse r.val := upperCourse_succ r.val
    have hsign : 0 < (k r : Rat) := Rat.natCast_pos.mpr (hk r).1
    have heq : (((k r : Rat) * a r.castSucc).ceil : Rat) =
        (k r : Rat) * a r.castSucc + a r.succ := by
      rw [hstep]
      unfold nextValue
      grind
    have hb := course_bound k a hk y hy r
    rw [heq, ← referenceValue_here y r, ← referenceValue_next y r] at hb
    rw [hnext] at ih
    change if upperCourse r.val then referenceValue y r.castSucc ≤ a r.castSucc
      else a r.castSucc ≤ referenceValue y r.castSucc
    cases he : upperCourse r.val
    · simp only [he, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ih hb ⊢
      apply Rat.le_of_mul_le_mul_left _ hsign
      grind
    · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih hb ⊢
      apply Rat.le_of_mul_le_mul_left _ hsign
      grind

/-- Every point of the product grid in the unit interval is the exact entrance
maximum of a plan with two integer bounds one unit apart at every gauge. The
numerator and the product of factors need not be coprime. -/
theorem entranceMaximum_attain {n L : Nat} (k : Fin (L + 1) → Nat)
    (hk : ∀ r, 1 ≤ k r ∧ k r ≤ n) (m : Nat) (hm : m ≤ (List.ofFn k).prod) :
    ∃ P : Plan n (L + 1), ∃ x : Profile n (L + 1),
      (∀ p, ∃ b : Int, (P p).lower = some b ∧ (P p).upper = some (b + 1)) ∧
      Feasible P.rows x ∧ x (0, 0) = (m : Rat) / ((List.ofFn k).prod : Rat) ∧
      ∀ y : Profile n (L + 1), Feasible P.rows y →
        y (0, 0) ≤ (m : Rat) / ((List.ofFn k).prod : Rat) := by
  let d := (List.ofFn k).prod
  let target := (m : Rat) / (d : Rat)
  have hd : 0 < d := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro j hj
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hj
    exact (hk r).1)
  have hdRat := Rat.natCast_pos.mpr hd
  have hdne : (d : Rat) ≠ 0 := by
    intro he
    have hz := Rat.natCast_eq_zero_iff.mp he
    omega
  have hmul : (d : Rat) * target = (m : Rat) := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel hdne
  have ha : 0 ≤ target := Rat.le_of_mul_le_mul_left (by
    rw [Rat.mul_zero, hmul]
    exact Rat.natCast_nonneg) hdRat
  have ha' : target ≤ 1 := Rat.le_of_mul_le_mul_left (by
    rw [Rat.mul_one, hmul]
    exact Rat.natCast_le_natCast.mpr hm) hdRat
  obtain ⟨a, hzero, hlast, hbox, hstep⟩ :=
    successiveValues k target ha ha' (by omega) ⟨(m : Int), hmul⟩
  refine ⟨widthOnePlan k a, witness k a, ?_, ?_, ?_, ?_⟩
  · intro (r, i)
    exact bandAt_width _ _
  · exact witness_feasible k a (fun r => (hk r).2) hlast hbox hstep
  · simpa [witness, target, d] using hzero
  · intro y hy
    have h := reference_bound k a hk y hy hlast hstep 0
    have hhere : referenceValue y 0 = y (0, 0) := referenceValue_here y 0
    change referenceValue y 0 ≤ a 0 at h
    rwa [hhere, hzero] at h

end LeanProofs.LaminatedGauge
