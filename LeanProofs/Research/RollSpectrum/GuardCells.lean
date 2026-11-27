import LeanProofs.Research.RollSpectrum.Torsion

namespace RollSpectrum.GuardCells

open Cells Lean.Grind

def guardedStride (k n : Nat) : Nat := 4 * k + 4 * n + 1

theorem guardedStride_pos (k n : Nat) : 0 < guardedStride k n :=
  Nat.zero_lt_succ _

theorem guardedPrefix_le_stride (k n : Nat) : 4 * k ≤ guardedStride k n :=
  Nat.le_add_right (4 * k) (4 * n + 1)

theorem memory_le_guardedPrefix (k : Nat) : k ≤ 4 * k := by
  calc
    k = 1 * k := (Nat.one_mul k).symm
    _ ≤ 4 * k := Nat.mul_le_mul_right k (by decide)

def guardedMacroWord (k n : Nat) (b : Bool) : List Cell :=
  List.replicate (4 * k) .j ++ macroWord n b

def guardedRealize (k n : Nat) (word : List Bool) : List Cell :=
  word.flatMap (guardedMacroWord k n)

@[simp] theorem guardedMacroWord_length (k n : Nat) (b : Bool) :
    (guardedMacroWord k n b).length = guardedStride k n := by
  rw [guardedMacroWord, List.length_append, List.length_replicate, macroWord_length]
  rfl

@[simp] theorem guardedRealize_length (k n : Nat) (word : List Bool) :
    (guardedRealize k n word).length = word.length * guardedStride k n := by
  induction word with
  | nil => exact (Nat.zero_mul _).symm
  | cons b word ih =>
    change (guardedMacroWord k n b ++ guardedRealize k n word).length = _
    rw [List.length_append, guardedMacroWord_length, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

section Monodromy

variable {K : Type u}

theorem monodromy_guard [CommRing K] (f : Cell → Mat K) (hj : (f .j).pow 4 = Mat.one)
    (k : Nat) : monodromy f (List.replicate (4 * k) .j) = Mat.one := by
  rw [monodromy_replicate, Mat.pow_mul, hj, Mat.one_pow]

theorem monodromy_guardedMacroWord [CommRing K] (f : Cell → Mat K)
    (hj : (f .j).pow 4 = Mat.one) (k n : Nat) (b : Bool) :
    monodromy f (guardedMacroWord k n b) = monodromy f (macroWord n b) := by
  rw [guardedMacroWord, monodromy_append, monodromy_guard f hj, Mat.mul_one]

theorem monodromy_guardedRealize [CommRing K] (f : Cell → Mat K)
    (hj : (f .j).pow 4 = Mat.one) (k n : Nat) (word : List Bool) :
    monodromy f (guardedRealize k n word) = monodromy f (realize n word) := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    change monodromy f (guardedMacroWord k n b ++ guardedRealize k n word) =
      monodromy f (macroWord n b ++ realize n word)
    rw [monodromy_append, monodromy_append, monodromy_guardedMacroWord f hj, ih]

theorem transfer_guardedRealize [Field K] (s : K) (k n : Nat) (word : List Bool) :
    transfer s (guardedRealize k n word) = transfer s (realize n word) :=
  monodromy_guardedRealize (cellMatrix s) J_pow_four k n word

end Monodromy

def guardedProfile (k n : Nat) (b : Bool) (i : Nat) : Cell :=
  ((guardedMacroWord k n b).drop i).headD .j

theorem guardedProfile_eq_getD (k n : Nat) (b : Bool) (i : Nat) :
    guardedProfile k n b i = (guardedMacroWord k n b)[i]?.getD .j := by
  rw [guardedProfile, List.headD_eq_head?_getD, List.head?_drop]

private theorem headD_drop_guard (rest : List Cell) {m i : Nat} (h : i < m) :
    ((List.replicate m Cell.j ++ rest).drop i).headD .j = .j := by
  induction m generalizing i with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem guardedProfile_eq_j (k n : Nat) (b : Bool) {i : Nat} (hi : i < 4 * k) :
    guardedProfile k n b i = .j :=
  headD_drop_guard (macroWord n b) hi

theorem guardedProfile_eq_of_lt (k n : Nat) (b c : Bool) {i : Nat} (hi : i < 4 * k) :
    guardedProfile k n b i = guardedProfile k n c i :=
  (guardedProfile_eq_j k n b hi).trans (guardedProfile_eq_j k n c hi).symm

private theorem guardedProfile_false (k n i : Nat) : guardedProfile k n false i = .j := by
  rw [guardedProfile, guardedMacroWord, macroWord, List.replicate_append_replicate]
  generalize 4 * k + (4 * n + 1) = m
  induction m generalizing i with
  | zero => cases i <;> rfl
  | succ m ih => cases i with
    | zero => rfl
    | succ i => exact ih i

abbrev periodicStream (default : α) (word : List α) (i : Nat) : α :=
  Substitution.cyclicWordOfList default word i

private theorem periodicStream_nil (default : α) (i : Nat) :
    periodicStream default [] i = default := by
  change (([] : List α).drop (i % 0)).headD default = default
  cases i % 0 <;> rfl

theorem periodicStream_periodic (default : α) (word : List α) (i : Nat) :
    periodicStream default word (i + word.length) = periodicStream default word i := by
  unfold periodicStream Substitution.cyclicWordOfList
  rw [Nat.add_mod_right]

private theorem headD_drop_getElem (default : α) (word : List α) (i : Nat)
    (hi : i < word.length) : (word.drop i).headD default = word[i] := by
  induction word generalizing i with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons a word ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem periodicStream_getElem (default : α) (word : List α) (i : Nat)
    (hi : i < word.length) : periodicStream default word i = word[i] := by
  unfold periodicStream Substitution.cyclicWordOfList
  rw [Nat.mod_eq_of_lt hi]
  exact headD_drop_getElem default word i hi

theorem guardedRealize_stream (k n : Nat) (word : List Bool) (i : Nat) :
    periodicStream .j (guardedRealize k n word) i =
      Substitution.substitute (guardedStride k n) (guardedProfile k n)
        (periodicStream false word) i := by
  cases word with
  | nil =>
    change periodicStream Cell.j [] i = _
    unfold Substitution.substitute
    rw [periodicStream_nil, periodicStream_nil, guardedProfile_false]
  | cons b word =>
    exact Substitution.cyclicWordOfList_flatMap (guardedStride_pos k n) (b :: word)
      (Nat.zero_lt_succ _) (guardedMacroWord k n) (guardedMacroWord_length k n)
      false .j i

theorem guardedRealize_getElem (k n : Nat) (word : List Bool) (i : Nat)
    (hi : i < (guardedRealize k n word).length) :
    (guardedRealize k n word)[i] =
      Substitution.substitute (guardedStride k n) (guardedProfile k n)
        (periodicStream false word) i :=
  (periodicStream_getElem .j (guardedRealize k n word) i hi).symm.trans
    (guardedRealize_stream k n word i)

theorem witness_pairCountsTables :
    let table := [(4, 0, 0, 4), (2, 2, 2, 2), (1, 3, 3, 1), (2, 2, 2, 2),
      (2, 2, 2, 2), (2, 2, 2, 2), (1, 3, 3, 1), (2, 2, 2, 2)]
    Substitution.pairCountsTable 8 (periodicStream false Torsion.ellipticWord) = table ∧
      Substitution.pairCountsTable 8 (periodicStream false Torsion.hyperbolicWord) = table := by
  decide

theorem witness_pairCountsEq :
    Substitution.PairCountsEq 8 (periodicStream false Torsion.ellipticWord)
      (periodicStream false Torsion.hyperbolicWord) :=
  Substitution.pairCountsEq_of_table_eq
    (witness_pairCountsTables.1.trans witness_pairCountsTables.2.symm)

end RollSpectrum.GuardCells
