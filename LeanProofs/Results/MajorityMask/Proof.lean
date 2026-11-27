import Lean

namespace LeanProofs.Results.MajorityMask

def bit (b : Bool) : Nat := if b then 1 else 0

def ones : List Bool → Nat
  | [] => 0
  | b :: bs => bit b + ones bs

def detector (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem detector_false_iff (a b c : Bool) :
    detector a b c = false ↔ bit a + bit b + bit c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> decide

def quiet : List Bool → Prop
  | a :: b :: c :: rest => bit a + bit b + bit c ≤ 1 ∧ quiet (b :: c :: rest)
  | _ => True

def encode : List Bool → List Bool
  | [] => []
  | b :: bs => b :: false :: false :: encode bs

theorem quiet_bound (xs : List Bool) (h : quiet xs) (hd : xs.length % 3 = 0) : 3 * ones xs ≤ xs.length := by
  match xs with
  | [] => simp [ones]
  | [a] => simp at hd
  | [a,b] => simp at hd
  | a :: b :: c :: rest =>
    have ht : quiet rest := by
      cases rest with
      | nil => simp [quiet]
      | cons d ds =>
        cases ds with
        | nil => simp [quiet]
        | cons e es =>
          cases es with
          | nil => simp [quiet]
          | cons f fs => exact h.2.2.2
    have hdrest : rest.length % 3 = 0 := by simp only [List.length_cons] at hd; omega
    have hb := quiet_bound rest ht hdrest
    simp only [quiet] at h
    simp only [ones, List.length_cons] at *
    omega
termination_by xs.length

theorem bound_of_length (xs : List Bool) (n : Nat)
    (h : quiet xs) (hlen : xs.length = 3 * n) : ones xs ≤ n := by
  have hd : xs.length % 3 = 0 := by omega
  have hb := quiet_bound xs h hd
  omega

theorem encode_length (xs : List Bool) : (encode xs).length = 3 * xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons b bs ih => simp [encode, ih]; omega

theorem encode_quiet (xs : List Bool) : quiet (encode xs) := by
  induction xs with
  | nil => simp [encode, quiet]
  | cons b bs ih =>
    cases bs with
    | nil => cases b <;> simp [encode, quiet, bit]
    | cons c cs =>
      cases cs with
      | nil => cases b <;> cases c <;> simp [encode, quiet, bit]
      | cons d ds =>
        cases b <;> cases c <;> cases d <;> simp_all [encode, quiet, bit]

theorem encode_injective : Function.Injective encode := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys <;> simp_all [encode]
  | cons b bs ih =>
    intro ys h
    cases ys with
    | nil => simp [encode] at h
    | cons c cs =>
      simp only [encode, List.cons.injEq] at h
      cases h.1
      cases ih h.2.2.2
      rfl

theorem encode_ones (xs : List Bool) : ones (encode xs) = ones xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [encode, ones, bit, ih]

theorem all_true_attains (n : Nat) :
    ones (encode (List.replicate n true)) = n := by
  rw [encode_ones]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ones, bit, ih, Nat.add_comm]

example : encode [true, false, true] =
    [true, false, false, false, false, false, true, false, false] := rfl

end LeanProofs.Results.MajorityMask
