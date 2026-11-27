import Std

namespace RollSpectrum.Substitution

/-- Read the symbol's fixed-width profile at the offset within its cell. -/
def substitute (m : Nat) (profile : α → Nat → β) (w : Nat → α) (i : Nat) : β :=
  profile (w (i / m)) (i % m)

/-- Read a chronological list as a periodic word, using the fallback for the empty list. -/
def cyclicWordOfList (fallback : α) (cells : List α) (i : Nat) : α :=
  (cells.drop (i % cells.length)).headD fallback

/-- The window starts at `i` and wraps at the declared period `n`. -/
def cyclicWindow (n : Nat) (w : Nat → α) (k i : Nat) : List α :=
  (List.range' 0 k).map fun j => w ((i + j) % n)

/-- Sum a weight over starts in one declared period. -/
def siteSum [Add γ] [Zero γ] (n : Nat) (f : Nat → γ) : γ :=
  match n with
  | 0 => 0
  | j + 1 => siteSum j f + f j

def pairSum [Add γ] [Zero γ] (n : Nat) (w : Nat → α) (lag : Nat)
    (weight : α → α → γ) : γ :=
  siteSum n fun i => weight (w i) (w ((i + lag) % n))

def windowSum [Add γ] [Zero γ] (n : Nat) (w : Nat → α) (k : Nat)
    (weight : List α → γ) : γ :=
  siteSum n fun i => weight (cyclicWindow n w k i)

private def indicator (b : Bool) : Nat := bif b then 1 else 0

def pairCount (n : Nat) (w : Nat → α) (lag : Nat) (p : α → α → Bool) : Nat :=
  pairSum n w lag fun a b => indicator (p a b)

def symbolPairCount [BEq α] (n : Nat) (w : Nat → α) (lag : Nat) (a b : α) : Nat :=
  pairCount n w lag fun x y => (x == a) && (y == b)

def PairCountsEqAt [BEq α] (n : Nat) (w v : Nat → α) (lag : Nat) : Prop :=
  ∀ a b, symbolPairCount n w lag a b = symbolPairCount n v lag a b

def PairCountsEq [BEq α] (n : Nat) (w v : Nat → α) : Prop :=
  ∀ lag, PairCountsEqAt n w v lag

private def pairCountsRow (n : Nat) (w : Nat → Bool) (lag : Nat) : Nat × Nat × Nat × Nat :=
  (symbolPairCount n w lag false false, symbolPairCount n w lag false true,
    symbolPairCount n w lag true false, symbolPairCount n w lag true true)

/-- Rows are in increasing lag order. Each row contains the counts for 00, 01, 10, and 11. -/
def pairCountsTable (n : Nat) (w : Nat → Bool) : List (Nat × Nat × Nat × Nat) :=
  (List.range' 0 n).map (pairCountsRow n w)

def windowCount (n : Nat) (w : Nat → α) (k : Nat) (p : List α → Bool) : Nat :=
  windowSum n w k fun xs => indicator (p xs)

def blockCount [BEq α] (n : Nat) (w : Nat → α) (pattern : List α) : Nat :=
  windowCount n w pattern.length fun xs => xs == pattern

section Coordinates

-- The standard division and modulo rewrite lemmas use logical axioms.
-- These coordinate identities follow directly from the recursive definitions.
private theorem divFuel_congr (y : Nat) (hy : 0 < y) (f g x : Nat)
    (hf : x < f) (hg : x < g) : Nat.div.go y hy f x hf = Nat.div.go y hy g x hg := by
  match f, g with
  | 0, _ => exact (Nat.not_lt_zero _ hf).elim
  | _, 0 => exact (Nat.not_lt_zero _ hg).elim
  | f + 1, g + 1 =>
    rw [Nat.div.go, Nat.div.go]
    split
    · congr 1
      apply divFuel_congr
    · rfl
termination_by structural f

private theorem modFuel_congr (y : Nat) (hy : 0 < y) (f g x : Nat)
    (hf : x < f) (hg : x < g) : Nat.modCore.go y hy f x hf = Nat.modCore.go y hy g x hg := by
  match f, g with
  | 0, _ => exact (Nat.not_lt_zero _ hf).elim
  | _, 0 => exact (Nat.not_lt_zero _ hg).elim
  | f + 1, g + 1 =>
    rw [Nat.modCore.go, Nat.modCore.go]
    split
    · apply modFuel_congr
    · rfl
termination_by structural f

private theorem div_step (y x : Nat) (hy : 0 < y) (h : y ≤ x) :
    x / y = (x - y) / y + 1 := by
  change Nat.div x y = Nat.div (x - y) y + 1
  unfold Nat.div
  rw [dite_eq_left hy, dite_eq_left hy, Nat.div.go, dite_eq_left h]
  congr 1
  apply divFuel_congr

theorem div_of_lt (y x : Nat) (hy : 0 < y) (h : x < y) :
    x / y = 0 := by
  change Nat.div x y = 0
  unfold Nat.div
  rw [dite_eq_left hy, Nat.div.go, dite_eq_right (Nat.not_le_of_gt h)]

private theorem modCore_step (y x : Nat) (hy : 0 < y) (h : y ≤ x) :
    Nat.modCore x y = Nat.modCore (x - y) y := by
  unfold Nat.modCore
  rw [dite_eq_left hy, dite_eq_left hy, Nat.modCore.go, dite_eq_left h]
  apply modFuel_congr

private theorem modCore_of_lt (y x : Nat) (hy : 0 < y) (h : x < y) :
    Nat.modCore x y = x := by
  unfold Nat.modCore
  rw [dite_eq_left hy, Nat.modCore.go, dite_eq_right (Nat.not_le_of_gt h)]

private theorem mod_eq_modCore (y x : Nat) (hy : 0 < y) :
    x % y = Nat.modCore x y := by
  change Nat.mod x y = Nat.modCore x y
  cases x with
  | zero => exact (modCore_of_lt _ _ hy hy).symm
  | succ x =>
    rw [Nat.mod]
    cases Nat.lt_or_ge (x + 1) y with
    | inl h => rw [ite_eq_right (Nat.not_le_of_gt h), modCore_of_lt _ _ hy h]
    | inr h => rw [ite_eq_left h]

private theorem mod_step (y x : Nat) (hy : 0 < y) (h : y ≤ x) :
    x % y = (x - y) % y := by
  rw [mod_eq_modCore _ x hy, mod_eq_modCore _ (x - y) hy, modCore_step _ _ hy h]

theorem mod_of_lt (y x : Nat) (hy : 0 < y) (h : x < y) :
    x % y = x := by
  rw [mod_eq_modCore _ x hy, modCore_of_lt _ _ hy h]

private theorem add_sub_cancel (x y : Nat) : (x + y) - y = x := by
  induction y with
  | zero => rfl
  | succ y ih => exact (Nat.succ_sub_succ_eq_sub (x + y) y).trans ih

private theorem sub_add_cancel {x y : Nat} (h : y ≤ x) : x - y + y = x := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ x =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b c, Nat.mul_add, ih]

theorem div_mod_decompose (x m : Nat) (hm : 0 < m) :
    (x / m) * m + x % m = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases Nat.lt_or_ge x m with
    | inl h => rw [div_of_lt m x hm h, Nat.zero_mul, Nat.zero_add, mod_of_lt m x hm h]
    | inr h =>
      rw [div_step m x hm h, mod_step m x hm h, Nat.succ_mul, Nat.add_right_comm,
        ih (x - m) (Nat.div_rec_lemma ⟨hm, h⟩), sub_add_cancel h]

private theorem cell_div (i m r : Nat) (hm : 0 < m) : (i * m + r) / m = i + r / m := by
  induction i with
  | zero => rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add]
  | succ i ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, div_step m _ hm (Nat.le_add_left _ _),
      add_sub_cancel, ih, Nat.succ_add]

private theorem cell_mod (i m r : Nat) (hm : 0 < m) : (i * m + r) % m = r % m := by
  induction i with
  | zero => rw [Nat.zero_mul, Nat.zero_add]
  | succ i ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, mod_step m _ hm (Nat.le_add_left _ _),
      add_sub_cancel, ih]

theorem div_lt_of_lt_mul (x m n : Nat) (hm : 0 < m) (h : x < n * m) : x / m < n := by
  apply Nat.lt_of_not_ge
  intro hquot
  have hbound := Nat.mul_le_mul_right m hquot
  have hprod : x / m * m ≤ x :=
    calc x / m * m ≤ x / m * m + x % m := Nat.le_add_right _ _
         _ = x := div_mod_decompose x m hm
  exact Nat.not_le_of_gt h (Nat.le_trans hbound hprod)

private theorem wrap_coordinates (x n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    x % (n * m) / m = (x / m) % n ∧ x % (n * m) % m = x % m := by
  have hp := Nat.mul_pos hn hm
  let q := x / (n * m)
  let r := x % (n * m)
  have hx : q * n * m + r = x := (nat_mul_assoc q n m ▸ div_mod_decompose x (n * m) hp)
  have hdiv : x / m = q * n + r / m := by
    rw [← hx, cell_div _ _ _ hm]
  have hmod : x % m = r % m := by
    rw [← hx, cell_mod _ _ _ hm]
  constructor
  · change r / m = (x / m) % n
    rw [hdiv, cell_mod _ _ _ hn, mod_of_lt _ _ hn (div_lt_of_lt_mul r m n hm (Nat.mod_lt x hp))]
  · exact hmod.symm

end Coordinates

theorem substitute_periodic {n m : Nat} {w : Nat → α}
    (hm : 0 < m) (h : ∀ i, w (i + n) = w i) (profile : α → Nat → β) (i : Nat) :
    substitute m profile w (i + n * m) = substitute m profile w i := by
  unfold substitute
  rw [Nat.add_comm i, cell_div _ _ _ hm, cell_mod _ _ _ hm, Nat.add_comm n, h]

theorem length_append (xs ys : List β) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, Nat.add_right_comm]

private theorem flatMap_length {m : Nat} (words : α → List β)
    (width : ∀ a, (words a).length = m) (cells : List α) :
    (cells.flatMap words).length = cells.length * m := by
  induction cells with
  | nil => exact (Nat.zero_mul _).symm
  | cons a cells ih =>
    change (words a ++ cells.flatMap words).length = (cells.length + 1) * m
    rw [length_append, width a, ih, Nat.succ_mul, Nat.add_comm]

private theorem head_drop_append_left (fallback : β) (xs ys : List β) {i : Nat}
    (hi : i < xs.length) : ((xs ++ ys).drop i).headD fallback = (xs.drop i).headD fallback := by
  induction xs generalizing i with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem drop_append_add_length (xs ys : List β) (i : Nat) :
    (xs ++ ys).drop (xs.length + i) = ys.drop i := by
  induction xs with
  | nil =>
    change ys.drop (0 + i) = ys.drop i
    rw [Nat.zero_add]
  | cons x xs ih =>
    change (x :: xs ++ ys).drop ((xs.length + 1) + i) = ys.drop i
    rw [Nat.add_right_comm]
    exact ih

private theorem flatMap_at_cell {m : Nat} (words : α → List β) (width : ∀ a, (words a).length = m)
    (coarseFallback : α) (fallback : β) (cells : List α) {q r : Nat}
    (hq : q < cells.length) (hr : r < m) :
    ((cells.flatMap words).drop (q * m + r)).headD fallback =
      ((words ((cells.drop q).headD coarseFallback)).drop r).headD fallback := by
  induction cells generalizing q with
  | nil => exact (Nat.not_lt_zero _ hq).elim
  | cons a cells ih =>
    cases q with
    | zero =>
      change ((words a ++ cells.flatMap words).drop (0 * m + r)).headD fallback =
        ((words a).drop r).headD fallback
      rw [Nat.zero_mul, Nat.zero_add]
      exact head_drop_append_left fallback (words a) (cells.flatMap words) (width a ▸ hr)
    | succ q =>
      change ((words a ++ cells.flatMap words).drop ((q + 1) * m + r)).headD fallback =
        ((words ((cells.drop q).headD coarseFallback)).drop r).headD fallback
      have start : (q + 1) * m + r = (words a).length + (q * m + r) := by
        rw [Nat.succ_mul, width a, Nat.add_assoc, Nat.add_left_comm (q * m) m]
      rw [start, drop_append_add_length]
      exact ih (Nat.lt_of_succ_lt_succ hq)

/-- The index-based substitution agrees with chronological list concatenation. -/
theorem cyclicWordOfList_flatMap {m : Nat} (hm : 0 < m) (cells : List α)
    (hn : 0 < cells.length) (words : α → List β) (width : ∀ a, (words a).length = m)
    (coarseFallback : α) (fallback : β) (i : Nat) :
    cyclicWordOfList fallback (cells.flatMap words) i =
      substitute m (fun a r => ((words a).drop r).headD fallback)
        (cyclicWordOfList coarseFallback cells) i := by
  unfold cyclicWordOfList substitute
  rw [flatMap_length words width]
  have ⟨hq, hr⟩ := wrap_coordinates i cells.length m hn hm
  rw [← div_mod_decompose (i % (cells.length * m)) m hm, hq, hr]
  exact flatMap_at_cell words width coarseFallback fallback cells (Nat.mod_lt _ hn) (Nat.mod_lt _ hm)

section Sums

variable {γ : Type _} [Add γ] [Zero γ]

theorem siteSum_congr {n : Nat} {f g : Nat → γ} (h : ∀ i < n, f i = g i) :
    siteSum n f = siteSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [siteSum, siteSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem pairSum_congr {n lag : Nat} {w v : Nat → α}
    (h : ∀ i, w i = v i) (weight : α → α → γ) :
    pairSum n w lag weight = pairSum n v lag weight :=
  siteSum_congr fun i _ => by rw [h i, h ((i + lag) % n)]

theorem map_range_congr {f g : Nat → β} (s k : Nat)
    (h : ∀ j, s ≤ j → j < s + k → f j = g j) :
    (List.range' s k).map f = (List.range' s k).map g := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons]
    have hhead : s < s + (k + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.succ_le_succ (Nat.le_add_right s k))
    rw [h s (Nat.le_refl s) hhead]
    exact congrArg (List.cons (g s))
      (ih (s + 1) (fun j hj hlt => h j (Nat.le_trans (Nat.le_succ s) hj) (by
        rw [Nat.add_right_comm] at hlt
        exact hlt)))

theorem windowSum_congr {n k : Nat} {w v : Nat → α}
    (h : ∀ i, w i = v i) (weight : List α → γ) :
    windowSum n w k weight = windowSum n v k weight := by
  apply siteSum_congr
  intro i _
  apply congrArg weight
  unfold cyclicWindow
  exact map_range_congr 0 k fun j _ _ => h ((i + j) % n)

private theorem add_mod_lag (n i lag : Nat) (hn : 0 < n) :
    (i + lag) % n = (i + lag % n) % n := by
  calc
    _ = (i + (lag / n * n + lag % n)) % n :=
      congrArg (fun j => (i + j) % n) (div_mod_decompose lag n hn).symm
    _ = _ := by rw [Nat.add_left_comm, cell_mod _ _ _ hn]

theorem pairSum_lag_mod (n : Nat) (w : Nat → α) (lag : Nat) (weight : α → α → γ) :
    pairSum n w lag weight = pairSum n w (lag % n) weight := by
  cases n with
  | zero => rfl
  | succ n =>
    exact siteSum_congr fun i _ => congrArg (fun j => weight (w i) (w j))
      (add_mod_lag (n + 1) i lag (Nat.succ_pos n))

variable [Std.Associative (α := γ) (· + ·)]
  [Std.LawfulIdentity (α := γ) (· + ·) 0]

private theorem siteSum_append (n m : Nat) (f : Nat → γ) :
    siteSum (n + m) f = siteSum n f + siteSum m (fun i => f (n + i)) := by
  induction m with
  | zero => exact (Std.LawfulRightIdentity.right_id (op := (· + ·)) _).symm
  | succ m ih =>
    change siteSum (n + m) f + f (n + m) =
      siteSum n f + (siteSum m (fun i => f (n + i)) + f (n + m))
    rw [ih, Std.Associative.assoc (op := (· + ·))]

theorem siteSum_cells (n m : Nat) (f : Nat → γ) :
    siteSum (n * m) f = siteSum n (fun i => siteSum m (fun r => f (i * m + r))) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ n ih => rw [Nat.succ_mul, siteSum_append, ih, siteSum]

omit [Std.Associative (α := γ) (· + ·)] in
private theorem siteSum_zero (n : Nat) : siteSum n (fun _ => (0 : γ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [siteSum, ih]
    exact Std.LawfulRightIdentity.right_id (op := (· + ·)) 0

variable [Std.Commutative (α := γ) (· + ·)]

omit [Zero γ] [Std.LawfulIdentity (α := γ) (· + ·) 0] in
private theorem add_interchange (a b c d : γ) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Std.Associative.assoc (op := (· + ·)) a b,
    ← Std.Associative.assoc (op := (· + ·)) b c,
    Std.Commutative.comm (op := (· + ·)) b c,
    Std.Associative.assoc (op := (· + ·)) c b,
    ← Std.Associative.assoc (op := (· + ·)) a c]

private theorem siteSum_add (n : Nat) (f g : Nat → γ) :
    siteSum n (fun i => f i + g i) = siteSum n f + siteSum n g := by
  induction n with
  | zero => exact (Std.LawfulRightIdentity.right_id 0).symm
  | succ n ih =>
    simp only [siteSum, ih]
    exact add_interchange (siteSum n f) (siteSum n g) (f n) (g n)

private theorem siteSum_swap (n m : Nat) (f : Nat → Nat → γ) :
    siteSum n (fun i => siteSum m (f i)) = siteSum m (fun j => siteSum n (fun i => f i j)) := by
  induction n with
  | zero => exact (siteSum_zero m).symm
  | succ n ih =>
    change siteSum n (fun i => siteSum m (f i)) + siteSum m (f n) =
      siteSum m (fun j => siteSum n (fun i => f i j) + f n j)
    rw [ih, siteSum_add]

private theorem siteSum_offsets (n m : Nat) (f : Nat → γ) :
    siteSum (n * m) f = siteSum m (fun r => siteSum n (fun i => f (i * m + r))) :=
  (siteSum_cells n m f).trans (siteSum_swap n m _)

private def repeatAdd (x : γ) (count : Nat) : γ :=
  match count with
  | 0 => 0
  | j + 1 => repeatAdd x j + x

omit [Std.Associative (α := γ) (· + ·)] [Std.Commutative (α := γ) (· + ·)] in
private theorem siteSum_indicator_weight (n : Nat) (p : Nat → Bool) (x : γ) :
    siteSum n (fun i => bif p i then x else 0) =
      repeatAdd x (siteSum n (fun i => indicator (p i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [siteSum, ih, indicator]
    cases p n with
    | false => exact Std.LawfulRightIdentity.right_id (op := (· + ·)) _
    | true => rfl

theorem pairSum_eq_of_pairCountsAt {n lag : Nat} {w v : Nat → Bool}
    (h : PairCountsEqAt n w v lag) (weight : Bool → Bool → γ) :
    pairSum n w lag weight = pairSum n v lag weight := by
  have expand (u : Nat → Bool) :
      pairSum n u lag weight =
        (repeatAdd (weight false false) (symbolPairCount n u lag false false) +
          repeatAdd (weight false true) (symbolPairCount n u lag false true)) +
        (repeatAdd (weight true false) (symbolPairCount n u lag true false) +
          repeatAdd (weight true true) (symbolPairCount n u lag true true)) := by
    let event (a b : Bool) (i : Nat) : Bool :=
      (u i == a) && (u ((i + lag) % n) == b)
    have expandAt (x y : Bool) :
        weight x y =
          ((bif (x == false) && (y == false) then weight false false else 0) +
            (bif (x == false) && (y == true) then weight false true else 0)) +
          ((bif (x == true) && (y == false) then weight true false else 0) +
            (bif (x == true) && (y == true) then weight true true else 0)) := by
      have l (a : γ) : 0 + a = a := Std.LawfulLeftIdentity.left_id (op := (· + ·)) a
      have r (a : γ) : a + 0 = a := Std.LawfulRightIdentity.right_id (op := (· + ·)) a
      cases x <;> cases y
      · change weight false false = (weight false false + 0) + (0 + 0)
        rw [r, r, r]
      · change weight false true = (0 + weight false true) + (0 + 0)
        rw [l, r, r]
      · change weight true false = (0 + 0) + (weight true false + 0)
        rw [r, r, l]
      · change weight true true = (0 + 0) + (0 + weight true true)
        rw [r, l, l]
    unfold pairSum
    calc
      _ = siteSum n (fun i =>
          ((bif event false false i then weight false false else 0) +
            (bif event false true i then weight false true else 0)) +
          ((bif event true false i then weight true false else 0) +
            (bif event true true i then weight true true else 0))) :=
        siteSum_congr (fun i _ => expandAt (u i) (u ((i + lag) % n)))
      _ = _ := by
        simp only [siteSum_add, siteSum_indicator_weight]
        rfl
  rw [expand w, expand v, h false false, h false true, h true false, h true true]

theorem substitute_at_cell (hm : 0 < m) (profile : α → Nat → β) (w : Nat → α)
    (i r : Nat) :
    substitute m profile w (i * m + r) = profile (w (i + r / m)) (r % m) := by
  unfold substitute
  rw [cell_div i m r hm, cell_mod i m r hm]

theorem substitute_at_cyclic_cell (hm : 0 < m) (profile : α → Nat → β) (w : Nat → α)
    (hn : 0 < n) (i r : Nat) :
    substitute m profile w ((i * m + r) % (n * m)) =
      profile (w ((i + r / m) % n)) (r % m) := by
  unfold substitute
  have ⟨hd, hr⟩ := wrap_coordinates (i * m + r) n m hn hm
  rw [hd, hr, cell_div i m r hm, cell_mod i m r hm]

/-- An arbitrary weight on two physical samples is preserved at every cyclic lag. -/
theorem substitute_pairSum_eq {n m : Nat} {w v : Nat → Bool} (hm : 0 < m)
    (h : PairCountsEq n w v) (profile : Bool → Nat → β) (lag : Nat) (weight : β → β → γ) :
    pairSum (n * m) (substitute m profile w) lag weight =
      pairSum (n * m) (substitute m profile v) lag weight := by
  let cellWeight (r : Nat) (a b : Bool) :=
    weight (profile a r) (profile b ((r + lag) % m))
  have group (u : Nat → Bool) :
      pairSum (n * m) (substitute m profile u) lag weight =
        siteSum m (fun r => pairSum n u ((r + lag) / m) (cellWeight r)) := by
    unfold pairSum
    rw [siteSum_offsets]
    apply siteSum_congr
    intro r hr
    apply siteSum_congr
    intro i hi
    have hn := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    rw [substitute_at_cell hm, div_of_lt m r hm hr, Nat.add_zero, mod_of_lt m r hm hr]
    rw [Nat.add_assoc, substitute_at_cyclic_cell hm profile u hn]
  rw [group w, group v]
  exact siteSum_congr fun r _ => pairSum_eq_of_pairCountsAt (h ((r + lag) / m)) (cellWeight r)

def profileWindow (m k r : Nat) (profile : α → Nat → β) (a b : α) : List β :=
  (List.range' 0 k).map fun j =>
    if r + j < m then profile a (r + j) else profile b (r + j - m)

theorem cyclicWindow_at_cell {n m k i r : Nat} (hm : 0 < m) (hk : k ≤ m)
    (hi : i < n) (hr : r < m) (profile : α → Nat → β) (w : Nat → α) :
    cyclicWindow (n * m) (substitute m profile w) k (i * m + r) =
      profileWindow m k r profile (w i) (w ((i + 1) % n)) := by
  unfold cyclicWindow profileWindow
  apply map_range_congr
  intro j _ hj
  rw [Nat.zero_add] at hj
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  rw [Nat.add_assoc, substitute_at_cyclic_cell hm profile w hn]
  cases Nat.lt_or_ge (r + j) m with
  | inl h =>
    rw [ite_eq_left h, div_of_lt _ _ hm h, Nat.add_zero, mod_of_lt _ _ hn hi, mod_of_lt _ _ hm h]
  | inr h =>
    have hlt : r + j < m + m := Nat.add_lt_add hr (Nat.lt_of_lt_of_le hj hk)
    have hrem : r + j - m < m := by
      apply Nat.lt_of_add_lt_add_right
      rw [sub_add_cancel h]
      exact hlt
    rw [ite_eq_right (Nat.not_lt_of_ge h), div_step _ _ hm h, div_of_lt _ _ hm hrem,
      mod_step _ _ hm h, mod_of_lt _ _ hm hrem]

/-- Every window of length at most the cell width is determined by two adjacent cells. -/
theorem substitute_windowSum_eq_of_adjacent {n m k : Nat} {w v : Nat → Bool} (hm : 0 < m)
    (hk : k ≤ m) (h : PairCountsEqAt n w v 1) (profile : Bool → Nat → β)
    (weight : List β → γ) :
    windowSum (n * m) (substitute m profile w) k weight =
      windowSum (n * m) (substitute m profile v) k weight := by
  let cellWeight (r : Nat) (a b : Bool) := weight (profileWindow m k r profile a b)
  have group (u : Nat → Bool) :
      windowSum (n * m) (substitute m profile u) k weight =
        siteSum m (fun r => pairSum n u 1 (cellWeight r)) := by
    unfold windowSum pairSum
    rw [siteSum_offsets]
    exact siteSum_congr fun r hr => siteSum_congr fun i hi =>
      congrArg weight (cyclicWindow_at_cell hm hk hi hr profile u)
  rw [group w, group v]
  exact siteSum_congr fun r _ => pairSum_eq_of_pairCountsAt h (cellWeight r)

theorem substitute_windowSum_eq {n m k : Nat} {w v : Nat → Bool} (hm : 0 < m)
    (hk : k ≤ m) (h : PairCountsEq n w v) (profile : Bool → Nat → β) (weight : List β → γ) :
    windowSum (n * m) (substitute m profile w) k weight =
      windowSum (n * m) (substitute m profile v) k weight :=
  substitute_windowSum_eq_of_adjacent hm hk (h 1) profile weight

end Sums

/-- A finite table with one row per residue suffices for all natural lags. -/
theorem pairCountsEq_iff_fin {n : Nat} {w v : Nat → α} [BEq α] :
    PairCountsEq n w v ↔ ∀ lag : Fin n, PairCountsEqAt n w v lag.val := by
  constructor
  · exact fun h lag => h lag.val
  · intro h lag a b
    cases n with
    | zero => rfl
    | succ n =>
      unfold symbolPairCount pairCount
      rw [pairSum_lag_mod (n + 1) w lag, pairSum_lag_mod (n + 1) v lag]
      exact h ⟨lag % (n + 1), Nat.mod_lt lag (Nat.succ_pos n)⟩ a b

private theorem map_range_eq_at {f g : Nat → β} {s k j : Nat}
    (h : (List.range' s k).map f = (List.range' s k).map g)
    (hlo : s ≤ j) (hhi : j < s + k) : f j = g j := by
  induction k generalizing s with
  | zero => exact (Nat.not_lt_of_ge hlo hhi).elim
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons] at h
    obtain ⟨head, tail⟩ := List.cons.inj h
    cases Nat.eq_or_lt_of_le hlo with
    | inl he => exact he ▸ head
    | inr hlt =>
      apply ih tail (Nat.succ_le_of_lt hlt)
      rw [Nat.add_right_comm]
      exact hhi

/-- A concrete table equality can be certified by kernel reduction. -/
theorem pairCountsEq_of_table_eq {n : Nat} {w v : Nat → Bool}
    (h : pairCountsTable n w = pairCountsTable n v) : PairCountsEq n w v := by
  apply pairCountsEq_iff_fin.mpr
  intro lag a b
  have hlt : lag.val < 0 + n := (Nat.zero_add n).symm ▸ lag.isLt
  have row : pairCountsRow n w lag.val = pairCountsRow n v lag.val :=
    map_range_eq_at h (Nat.zero_le _) hlt
  cases a <;> cases b
  · exact congrArg (fun r => r.1) row
  · exact congrArg (fun r => r.2.1) row
  · exact congrArg (fun r => r.2.2.1) row
  · exact congrArg (fun r => r.2.2.2) row

theorem substitute_pairCount_eq {n m : Nat} {w v : Nat → Bool} (hm : 0 < m)
    (h : PairCountsEq n w v) (profile : Bool → Nat → β) (lag : Nat) (p : β → β → Bool) :
    pairCount (n * m) (substitute m profile w) lag p =
      pairCount (n * m) (substitute m profile v) lag p :=
  substitute_pairSum_eq hm h profile lag (fun a b => indicator (p a b))

theorem substitute_pairCounts_eq [BEq β] {n m : Nat} {w v : Nat → Bool} (hm : 0 < m)
    (h : PairCountsEq n w v) (profile : Bool → Nat → β) :
    PairCountsEq (n * m) (substitute m profile w) (substitute m profile v) :=
  fun lag a b => substitute_pairCount_eq hm h profile lag (fun x y => (x == a) && (y == b))

theorem substitute_windowCount_eq {n m k : Nat} {w v : Nat → Bool} (hm : 0 < m)
    (hk : k ≤ m) (h : PairCountsEq n w v) (profile : Bool → Nat → β) (p : List β → Bool) :
    windowCount (n * m) (substitute m profile w) k p =
      windowCount (n * m) (substitute m profile v) k p :=
  substitute_windowSum_eq hm hk h profile (fun xs => indicator (p xs))

theorem substitute_blockCount_eq [BEq β] {n m : Nat} {w v : Nat → Bool} (hm : 0 < m)
    (h : PairCountsEq n w v) (profile : Bool → Nat → β) (pattern : List β)
    (hk : pattern.length ≤ m) :
    blockCount (n * m) (substitute m profile w) pattern =
      blockCount (n * m) (substitute m profile v) pattern :=
  substitute_windowCount_eq hm hk h profile (fun xs => xs == pattern)

end RollSpectrum.Substitution
