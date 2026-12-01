import LeanProofs.Research.RollSpectrum.LocalObservers
import LeanProofs.Research.RollSpectrum.GuardCells
import LeanProofs.Research.RollSpectrum.WeakCells

namespace RollThree

open RollSpectrum
open Substitution (siteSum siteSum_congr substitute)
open LocalObservers (cyclicWindow)

/-- Count an ordered bit triple at offsets zero, `a`, and `b` in one period. -/
def bitTripleCount (period : Nat) (w : Nat → Bool) (a b : Nat) (x y z : Bool) : Nat :=
  siteSum period fun i =>
    bif (w i == x) && (w ((i + a) % period) == y) && (w ((i + b) % period) == z)
    then 1 else 0

/-- Equality of all eight entries at each ordered pair of lags. -/
def TripleCountsEq (period : Nat) (u v : Nat → Bool) : Prop :=
  ∀ (a b : Nat) (x y z : Bool),
    bitTripleCount period u a b x y z = bitTripleCount period v a b x y z

/-- Count any joint event on three cyclic windows. Both lags are relative to the first start. -/
def windowTripleCount (period : Nat) (w : Nat → α) (k₀ k₁ k₂ a b : Nat)
    (p : List α → List α → List α → Bool) : Nat :=
  siteSum period fun i =>
    bif p (cyclicWindow period w k₀ i) (cyclicWindow period w k₁ ((i + a) % period))
      (cyclicWindow period w k₂ ((i + b) % period)) then 1 else 0

private theorem siteSum_zero (n : Nat) : siteSum n (fun _ => (0 : Nat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem siteSum_add (n : Nat) (f g : Nat → Nat) :
    siteSum n (fun i => f i + g i) = siteSum n f + siteSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [siteSum, ih]
    exact Nat.add_add_add_comm _ _ _ _

private theorem siteSum_swap (n m : Nat) (f : Nat → Nat → Nat) :
    siteSum n (fun i => siteSum m (f i)) = siteSum m (fun j => siteSum n (fun i => f i j)) := by
  induction n with
  | zero => exact (siteSum_zero m).symm
  | succ n ih =>
    change siteSum n (fun i => siteSum m (f i)) + siteSum m (f n) =
      siteSum m (fun j => siteSum n (fun i => f i j) + f n j)
    rw [ih, siteSum_add]

private def sumBits (f : Bool → Nat) := f false + f true

private def select (b : Bool) (n : Nat) := bif b then n else 0

private theorem select_zero (b : Bool) : select b 0 = 0 := by cases b <;> rfl

private theorem siteSum_select (n : Nat) (b : Bool) (f : Nat → Nat) :
    siteSum n (fun i => select b (f i)) = select b (siteSum n f) := by
  cases b with
  | false => exact siteSum_zero n
  | true => rfl

/-- Sum the entries of the three-bit table selected by the joint predicate. -/
private theorem TripleCountsEq.eventCount_eq {n : Nat} {u v : Nat → Bool} (h : TripleCountsEq n u v)
    (a b : Nat) (p : Bool → Bool → Bool → Bool) :
    siteSum n (fun i => select (p (u i) (u ((i + a) % n)) (u ((i + b) % n))) 1) =
    siteSum n (fun i => select (p (v i) (v ((i + a) % n)) (v ((i + b) % n))) 1) := by
  let entry (l m r x y z : Bool) := bif (l == x) && (m == y) && (r == z) then 1 else 0
  have partition (l m r : Bool) :
      select (p l m r) 1 = sumBits (fun x => sumBits (fun y => sumBits (fun z =>
        select (p x y z) (entry l m r x y z)))) := by
    cases l <;> cases m <;> cases r <;>
      (conv => rhs; simp only [sumBits, entry, Bool.false_beq, Bool.true_beq,
        Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.cond_true, Bool.cond_false,
        select_zero, Nat.add_zero, Nat.zero_add])
  have expand (w : Nat → Bool) :
      siteSum n (fun i => select (p (w i) (w ((i + a) % n)) (w ((i + b) % n))) 1) =
      sumBits (fun x => sumBits (fun y => sumBits (fun z =>
        select (p x y z) (bitTripleCount n w a b x y z)))) := by
    calc
      _ = siteSum n (fun i => sumBits (fun x => sumBits (fun y => sumBits (fun z =>
          select (p x y z) (entry (w i) (w ((i + a) % n)) (w ((i + b) % n)) x y z))))) :=
        siteSum_congr fun i _ => partition _ _ _
      _ = _ := by
        conv => lhs; simp only [sumBits, siteSum_add, siteSum_select]
        rfl
  rw [expand u, expand v]
  conv => lhs; simp only [sumBits, h a b]
  rfl

/-- Fixed-width substitution with a shared prefix preserves the full three-window law.
The widths can differ, and coincidences and overlaps among the three windows are allowed. -/
theorem substitute_windowTripleCount_eq {n d k k₀ k₁ k₂ : Nat} {u v : Nat → Bool}
    (hd : 0 < d) (hk : k ≤ d) (h₀ : k₀ ≤ k) (h₁ : k₁ ≤ k) (h₂ : k₂ ≤ k)
    (h : TripleCountsEq n u v) (P : Bool → Nat → α) (hguard : ∀ j < k, P false j = P true j)
    (a b : Nat) (p : List α → List α → List α → Bool) :
    windowTripleCount (n * d) (substitute d P u) k₀ k₁ k₂ a b p =
    windowTripleCount (n * d) (substitute d P v) k₀ k₁ k₂ a b p := by
  let W := fun width => LocalObservers.guardedWindow d width P
  let event (r : Nat) (x y z : Bool) :=
    p (W k₀ x r) (W k₁ y ((r + a) % d)) (W k₂ z ((r + b) % d))
  have group (w : Nat → Bool) :
      windowTripleCount (n * d) (substitute d P w) k₀ k₁ k₂ a b p =
      siteSum d (fun r => siteSum n (fun i => select (event r (w i)
        (w ((i + (r + a) / d) % n)) (w ((i + (r + b) / d) % n))) 1)) := by
    unfold windowTripleCount
    rw [Substitution.siteSum_cells, siteSum_swap]
    apply siteSum_congr
    intro r hr
    apply siteSum_congr
    intro i hi
    have start : i * d + r < n * d := Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left hr (i * d)) (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right d hi)
    have hn := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    have periodPos := Nat.lt_of_le_of_lt (Nat.zero_le _) start
    have window {j s : Nat} (hj : j ≤ k) (hs : s < n * d) :=
      LocalObservers.cyclicWindow_substitute hd (Nat.le_trans hj hk) P
        (fun t ht => hguard t (Nat.lt_of_lt_of_le ht hj)) hs (w := w)
    rw [window h₀ start, window h₁ (Nat.mod_lt _ periodPos), window h₂ (Nat.mod_lt _ periodPos),
      Substitution.substitute_at_cell hd, Substitution.div_of_lt d r hd hr, Nat.add_zero,
      Substitution.mod_of_lt d r hd hr, Nat.add_assoc, Nat.add_assoc (i * d) r b,
      Substitution.substitute_at_cyclic_cell hd _ w hn, Substitution.substitute_at_cyclic_cell hd _ w hn]
    rfl
  rw [group u, group v]
  exact siteSum_congr fun r _ => h.eventCount_eq ((r + a) / d) ((r + b) / d) (event r)

theorem windowTripleCount_congr {period k₀ k₁ k₂ a b : Nat} {u v : Nat → α}
    (h : ∀ i < period, u i = v i) (p : List α → List α → List α → Bool) :
    windowTripleCount period u k₀ k₁ k₂ a b p = windowTripleCount period v k₀ k₁ k₂ a b p := by
  apply siteSum_congr
  intro i hi
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have window (width start : Nat) : cyclicWindow period u width start = cyclicWindow period v width start :=
    Substitution.map_range_congr 0 width fun j _ _ => h _ (Nat.mod_lt (start + j) hn)
  rw [window k₀, window k₁, window k₂]

open GuardCells Cells

/-- For list codewords, the period is the length of the actual concatenation. -/
theorem flatMap_windowTripleCount_eq {u v : List Bool} (hlen : u.length = v.length)
    (h : TripleCountsEq u.length (periodicStream false u) (periodicStream false v))
    {d k k₀ k₁ k₂ : Nat} (hd : 0 < d) (hk : k ≤ d) (h₀ : k₀ ≤ k) (h₁ : k₁ ≤ k) (h₂ : k₂ ≤ k)
    (code : Bool → List α) (width : ∀ x, (code x).length = d) (fallback : α)
    (hguard : ∀ j < k, ((code false).drop j).headD fallback = ((code true).drop j).headD fallback)
    (a b : Nat) (p : List α → List α → List α → Bool) :
    let count := fun (w : List Bool) => windowTripleCount (w.flatMap code).length
      (periodicStream fallback (w.flatMap code)) k₀ k₁ k₂ a b p
    count u = count v := by
  let profile (x : Bool) (r : Nat) := ((code x).drop r).headD fallback
  have length (w : List Bool) : (w.flatMap code).length = w.length * d := by
    induction w with
    | nil => exact (Nat.zero_mul d).symm
    | cons x w ih =>
      change (code x ++ w.flatMap code).length = (w.length + 1) * d
      rw [Substitution.length_append, width, ih, Nat.succ_mul, Nat.add_comm]
  have readWord (w : List Bool) :
      windowTripleCount (w.flatMap code).length (periodicStream fallback (w.flatMap code)) k₀ k₁ k₂ a b p =
      windowTripleCount (w.length * d) (substitute d profile (periodicStream false w)) k₀ k₁ k₂ a b p := by
    rw [length]
    apply windowTripleCount_congr
    intro i hi
    cases w with
    | nil => rw [List.length_nil, Nat.zero_mul] at hi; exact (Nat.not_lt_zero _ hi).elim
    | cons x xs =>
      exact Substitution.cyclicWordOfList_flatMap hd (x :: xs) (Nat.zero_lt_succ _)
        code width false fallback i
  dsimp only
  rw [readWord u, readWord v, ← hlen]
  exact substitute_windowTripleCount_eq hd hk h₀ h₁ h₂ h profile hguard a b p

-- Compute the common width structurally so the physical theorem also has an axiom-free proof.
private theorem guardedWidth (k n : Nat) (x : Bool) : (guardedMacroWord k n x).length = guardedStride k n := by
  have copies (m : Nat) (cell : Cell) : (List.replicate m cell).length = m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.length_cons, ih]
  have pairs (m : Nat) (left right : Cell) : (List.replicate m [left, right]).flatten.length = 2 * m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, Substitution.length_append, ih, Nat.mul_succ]
      exact Nat.add_comm _ _
  unfold guardedMacroWord
  rw [Substitution.length_append, copies]
  change 4 * k + (macroWord n x).length = (4 * k + 4 * n) + 1
  rw [Nat.add_assoc]
  apply congrArg (fun t => 4 * k + t)
  cases x with
  | false => exact copies _ _
  | true =>
    unfold macroWord
    rw [Substitution.length_append, Substitution.length_append, pairs, pairs]
    change 2 * n + 1 + 2 * n = 4 * n + 1
    rw [Nat.add_right_comm]
    apply congrArg (· + 1)
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ, Nat.mul_succ, Nat.add_add_add_comm, ih]

/-- The guarded J/C/R schedules of any two equal-length words with the same coarse three-bit
counts agree on every joint event on three cell windows of widths at most `4 * k`. -/
theorem guardedRealize_windowTripleCount_eq {u v : List Bool} (hlen : u.length = v.length)
    (h : TripleCountsEq u.length (periodicStream false u) (periodicStream false v))
    (k n : Nat) {k₀ k₁ k₂ : Nat} (h₀ : k₀ ≤ 4 * k) (h₁ : k₁ ≤ 4 * k) (h₂ : k₂ ≤ 4 * k)
    (a b : Nat) (p : List Cell → List Cell → List Cell → Bool) :
    let count := fun (w : List Bool) => windowTripleCount (guardedRealize k n w).length
      (periodicStream Cell.j (guardedRealize k n w)) k₀ k₁ k₂ a b p
    count u = count v :=
  flatMap_windowTripleCount_eq hlen h (guardedStride_pos k n) (guardedPrefix_le_stride k n)
    h₀ h₁ h₂ (guardedMacroWord k n) (guardedWidth k n) .j
    (fun _ hj => guardedProfile_eq_of_lt k n false true hj) a b p

/-- Changing the alphabet amounts to applying the readout to each entry of each window. -/
theorem windowTripleCount_map (period : Nat) (w : Nat → α) (f : α → β) (k₀ k₁ k₂ a b : Nat)
    (p : List β → List β → List β → Bool) :
    windowTripleCount period (fun i => f (w i)) k₀ k₁ k₂ a b p =
    windowTripleCount period w k₀ k₁ k₂ a b (fun x y z => p (x.map f) (y.map f) (z.map f)) := by
  have maps (l : List Nat) (g : Nat → α) : l.map (fun i => f (g i)) = (l.map g).map f := by
    induction l with
    | nil => rfl
    | cons i l ih => exact congrArg (List.cons (f (g i))) ih
  have window (j s : Nat) :
      cyclicWindow period (fun i => f (w i)) j s = (cyclicWindow period w j s).map f :=
    maps _ (fun t => w ((s + t) % period))
  apply siteSum_congr
  intro i _
  dsimp only
  rw [window, window, window]

/-- The same equality for windows of the sampled weak-cell restoring stiffness at every lift. -/
theorem weakStiffness_windowTripleCount_eq {K : Type _} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    {u v : List Bool} (hlen : u.length = v.length)
    (h : TripleCountsEq u.length (periodicStream false u) (periodicStream false v))
    (lift k n : Nat) {k₀ k₁ k₂ : Nat} (h₀ : k₀ ≤ 4 * k) (h₁ : k₁ ≤ 4 * k) (h₂ : k₂ ≤ 4 * k)
    (a b : Nat) (p : List K → List K → List K → Bool) :
    let count := fun (w : List Bool) =>
      let cells := guardedRealize k n w
      windowTripleCount cells.length (fun i => WeakCells.stiffness lift (periodicStream Cell.j cells i))
        k₀ k₁ k₂ a b p
    count u = count v := by
  dsimp only
  simp only [windowTripleCount_map _ _ (WeakCells.stiffness (K := K) lift)]
  exact guardedRealize_windowTripleCount_eq hlen h k n h₀ h₁ h₂ a b _

end RollThree
