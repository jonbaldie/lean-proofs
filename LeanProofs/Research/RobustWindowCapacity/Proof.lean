import Lean

namespace LeanProofs.Research.RobustWindowCapacity

def flags : List Bool → Nat
  | [] => 0
  | b :: xs => (if b then 1 else 0) + flags xs

inductive Dominates : List Bool → List Bool → Prop
  | nil : Dominates [] []
  | cons {a b xs ys} : (a = true → b = true) → Dominates xs ys →
      Dominates (a :: xs) (b :: ys)

def addFlags : Nat → List Bool → List Bool
  | _, [] => []
  | n, true :: xs => true :: addFlags n xs
  | 0, false :: xs => false :: addFlags 0 xs
  | n + 1, false :: xs => true :: addFlags n xs

theorem addFlags_dominates (n : Nat) (xs : List Bool) : Dominates xs (addFlags n xs) := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons b xs ih =>
    cases b <;> cases n <;> simp only [addFlags] <;>
      exact .cons (by simp_all) (ih _)

theorem flags_le_length (xs : List Bool) : flags xs ≤ xs.length := by
  induction xs with
  | nil => simp [flags]
  | cons b xs ih => cases b <;> simp_all [flags] <;> omega

theorem addFlags_count (n : Nat) (xs : List Bool) :
    flags (addFlags n xs) = flags xs + min n (xs.length - flags xs) := by
  induction xs generalizing n with
  | nil => simp [addFlags, flags]
  | cons b xs ih =>
    have h := flags_le_length xs
    cases b <;> cases n <;> simp_all [addFlags, flags, Nat.min_def]
    all_goals split <;> split
    all_goals omega

theorem dominates_length {xs ys : List Bool} (h : Dominates xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem dominates_flags {xs ys : List Bool} (h : Dominates xs ys) : flags xs ≤ flags ys := by
  induction h with
  | nil => simp [flags]
  | @cons a b xs ys hab h ih => cases a <;> cases b <;> simp_all [flags] <;> omega

def Robust (r e : Nat) (xs : List Bool) : Prop :=
  ∀ ys, Dominates xs ys → flags ys ≤ flags xs + e → flags ys ≤ r + e

theorem robust_iff (r e w : Nat) (xs : List Bool)
    (hlen : xs.length = w) (hstrict : r + e < w) :
    Robust r e xs ↔ flags xs ≤ r := by
  constructor
  · intro h
    have hc := addFlags_count e xs
    have hl := flags_le_length xs
    have hu : flags (addFlags e xs) ≤ flags xs + e := by omega
    have hr := h (addFlags e xs) (addFlags_dominates e xs) hu
    omega
  · intro h ys _ hy
    omega

theorem flags_append (xs ys : List Bool) : flags (xs ++ ys) = flags xs + flags ys := by
  induction xs with
  | nil => simp [flags]
  | cons b xs ih => simp [flags, ih, Nat.add_assoc]

def WindowsBounded (w r : Nat) (xs : List Bool) : Prop :=
  ∀ i, i + w ≤ xs.length → flags ((xs.drop i).take w) ≤ r

theorem row_upper_bound (w r k : Nat) (xs : List Bool)
    (hlen : xs.length = k * w) (hwin : WindowsBounded w r xs) :
    flags xs ≤ r * k := by
  induction k generalizing xs with
  | zero =>
    have : xs = [] := by cases xs <;> simp_all
    simp [this, flags]
  | succ k ih =>
    have hw : w ≤ xs.length := by simp only [Nat.succ_mul] at hlen; omega
    have hfirst : flags (xs.take w) ≤ r := by
      simpa using hwin 0 (by simpa using hw)
    have hlen' : (xs.drop w).length = k * w := by
      simp only [List.length_drop, Nat.succ_mul] at *
      omega
    have hwin' : WindowsBounded w r (xs.drop w) := by
      intro i hi
      have h := hwin (w + i) (by simp only [List.length_drop] at hi; omega)
      simpa [List.drop_drop, Nat.add_comm] using h
    have ht := ih (xs.drop w) hlen' hwin'
    have heq := flags_append (xs.take w) (xs.drop w)
    rw [List.take_append_drop] at heq
    simp only [Nat.mul_succ]
    omega

def RobustWindows (w r e : Nat) (xs : List Bool) : Prop :=
  ∀ i, i + w ≤ xs.length → Robust r e ((xs.drop i).take w)

theorem robust_row_upper_bound (w r e k : Nat) (xs : List Bool)
    (hstrict : r + e < w) (hlen : xs.length = k * w)
    (hrobust : RobustWindows w r e xs) : flags xs ≤ r * k := by
  apply row_upper_bound w r k xs hlen
  intro i hi
  apply (robust_iff r e w _ ?_ hstrict).mp (hrobust i hi)
  simp only [List.length_take, List.length_drop]
  omega

def pattern (w r : Nat) : List Bool := List.replicate r true ++ List.replicate (w - r) false

def periodicRow (w r : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => pattern w r ++ periodicRow w r k

theorem flags_replicate_true (n : Nat) : flags (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, flags, ih, Nat.add_comm]

theorem flags_replicate_false (n : Nat) : flags (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, flags, ih]

theorem pattern_length (w r : Nat) (h : r ≤ w) : (pattern w r).length = w := by
  simp [pattern, h]

theorem pattern_flags (w r : Nat) : flags (pattern w r) = r := by
  simp [pattern, flags_append, flags_replicate_true, flags_replicate_false]

theorem periodicRow_length (w r k : Nat) (h : r ≤ w) :
    (periodicRow w r k).length = k * w := by
  induction k with
  | zero => simp [periodicRow]
  | succ k ih => simp [periodicRow, pattern_length w r h, ih, Nat.succ_mul, Nat.add_comm]

theorem periodicRow_flags (w r k : Nat) : flags (periodicRow w r k) = r * k := by
  induction k with
  | zero => simp [periodicRow, flags]
  | succ k ih => simp [periodicRow, flags_append, pattern_flags, ih, Nat.mul_succ, Nat.add_comm]

theorem pattern_robust (w r e : Nat) (hstrict : r + e < w) :
    RobustWindows w r e (pattern w r) := by
  have hr : r ≤ w := by omega
  have hl := pattern_length w r hr
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  simp only [List.drop_zero, List.take_of_length_le (by omega : w ≥ (pattern w r).length)]
  apply (robust_iff r e w _ hl hstrict).mpr
  simp [pattern_flags]

/-- Every full window of the repeated row is a rotation of one block as far as its count is concerned. -/
theorem periodic_window_flags (w r k i : Nat) (hr : r ≤ w)
    (hi : i + w ≤ (periodicRow w r k).length) :
    flags (((periodicRow w r k).drop i).take w) = r := by
  by_cases hw : w = 0
  · subst w
    have : r = 0 := by omega
    simp [flags, this]
  have hl := pattern_length w r hr
  induction k generalizing i with
  | zero => simp [periodicRow] at hi; omega
  | succ k ih =>
    rw [periodicRow, List.length_append, hl] at hi
    by_cases hwhole : w ≤ i
    · rw [periodicRow, List.drop_append, List.drop_of_length_le (by omega : (pattern w r).length ≤ i),
        List.nil_append, hl]
      exact ih (i - w) (by omega)
    · have hsmall : i ≤ (pattern w r).length := by omega
      by_cases hz : i = 0
      · subst i
        simp only [periodicRow, List.drop_zero]
        rw [List.take_append_of_le_length (by omega : w ≤ (pattern w r).length),
          List.take_of_length_le (by omega : (pattern w r).length ≤ w), pattern_flags]
      · cases k with
        | zero => simp [periodicRow] at hi; omega
        | succ k =>
          simp only [periodicRow]
          rw [List.drop_append_of_le_length hsmall, List.take_append, List.length_drop, hl]
          have htail : ((pattern w r).drop i).length ≤ w := by simp [hl]
          have hoffset : w - (w - i) = i := by omega
          rw [List.take_of_length_le htail, hoffset, List.take_append_of_le_length hsmall, flags_append]
          have hf := flags_append ((pattern w r).take i) ((pattern w r).drop i)
          rw [List.take_append_drop, pattern_flags] at hf
          omega

theorem periodic_robust (w r e k : Nat) (hstrict : r + e < w) :
    RobustWindows w r e (periodicRow w r k) := by
  intro i hi
  have hlen : (((periodicRow w r k).drop i).take w).length = w := by
    simp only [List.length_take, List.length_drop]
    omega
  apply (robust_iff r e w _ hlen hstrict).mpr
  exact Nat.le_of_eq (periodic_window_flags w r k i (by omega) hi)

/-- The maximum is attained, even under the adversarial requirement on crossing windows. -/
theorem exact_capacity (w r e k : Nat) (hstrict : r + e < w) :
    (∀ xs, xs.length = k * w → RobustWindows w r e xs → flags xs ≤ r * k) ∧
      ∃ xs, xs.length = k * w ∧ RobustWindows w r e xs ∧ flags xs = r * k :=
  ⟨fun xs hlen h => robust_row_upper_bound w r e k xs hstrict hlen h,
    periodicRow w r k, periodicRow_length w r k (by omega), periodic_robust w r e k hstrict,
    periodicRow_flags w r k⟩

end LeanProofs.Research.RobustWindowCapacity
