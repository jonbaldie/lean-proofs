import LeanProofs.Research.HeterogeneousTokenCycle.Proof

namespace LeanProofs.Research.HeterogeneousTokenCycle

inductive Move where
  | east
  | north
  deriving DecidableEq, Repr

open Move

inductive ReverseTrace (p q : Nat) : State → List Move → State → Prop where
  | nil (s) : ReverseTrace p q s [] s
  | east {a b w t} : ReverseTrace p q ⟨a + p, b⟩ w t →
      ReverseTrace p q ⟨a, b + 1⟩ (.east :: w) t
  | north {a b w t} : ReverseTrace p q ⟨a, b + q⟩ w t →
      ReverseTrace p q ⟨a + 1, b⟩ (.north :: w) t

def eastCount : List Move → Nat
  | [] => 0
  | east :: w => eastCount w + 1
  | north :: w => eastCount w

def northCount : List Move → Nat
  | [] => 0
  | east :: w => northCount w
  | north :: w => northCount w + 1

theorem ReverseTrace.reaches {p q s w t} (h : ReverseTrace p q s w t) : Reach p q t s := by
  induction h with
  | nil => exact .refl _
  | east _ ih => exact .tail ih (.first ..)
  | north _ ih => exact .tail ih (.second ..)

theorem reach_iff_reverseTrace {p q s t} : Reach p q t s ↔ ∃ w, ReverseTrace p q s w t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], .nil _⟩
    | tail _ step ih =>
      obtain ⟨w, hw⟩ := ih
      cases step
      · exact ⟨east :: w, .east hw⟩
      · exact ⟨north :: w, .north hw⟩
  · rintro ⟨_, hw⟩
    exact hw.reaches

theorem ReverseTrace.balance {p q s w t} (h : ReverseTrace p q s w t) :
    t.first + northCount w = s.first + p * eastCount w ∧
    t.second + eastCount w = s.second + q * northCount w := by
  induction h with
  | nil => simp [eastCount, northCount]
  | east _ ih => simp only [eastCount, northCount, Nat.mul_succ] at *; omega
  | north _ ih => simp only [eastCount, northCount, Nat.mul_succ] at *; omega

def schedules (p q : Nat) (a b e n : Nat) : List (List Move) :=
  if e = 0 ∧ n = 0 then [[]]
  else
    (if 0 < e ∧ 0 < b then (schedules p q (a + p) (b - 1) (e - 1) n).map (east :: ·) else []) ++
    (if 0 < n ∧ 0 < a then (schedules p q (a - 1) (b + q) e (n - 1)).map (north :: ·) else [])
termination_by e + n

theorem mem_schedules_iff {p q a b e n w} :
    w ∈ schedules p q a b e n ↔
      eastCount w = e ∧ northCount w = n ∧ ∃ t, ReverseTrace p q ⟨a, b⟩ w t := by
  induction w generalizing a b e n with
  | nil =>
    rw [schedules]
    split
    · rename_i h
      simpa [eastCount, northCount, h] using
        (show ∃ t, ReverseTrace p q ⟨a, b⟩ [] t from ⟨_, .nil _⟩)
    · rename_i h
      simp only [eastCount, northCount, List.mem_append]
      constructor
      · intro hm
        rcases hm with hm | hm <;> split at hm <;> simp at hm
      · rintro ⟨he, hn, _⟩
        exact (h ⟨he.symm, hn.symm⟩).elim
  | cons d w ih =>
    rw [schedules]
    split
    · rename_i h
      cases d <;> simp [eastCount, northCount, h]
    · cases d with
      | east =>
        simp only [eastCount, northCount, List.mem_append]
        split
        · rename_i h
          have hb : b - 1 + 1 = b := by omega
          rw [← hb] at ⊢
          simp only [Nat.add_sub_cancel, List.mem_map, List.cons.injEq, true_and,
            exists_eq_right]
          have hnorth : east :: w ∉
              (if 0 < n ∧ 0 < a then (schedules p q (a - 1) (b - 1 + 1 + q) e (n - 1)).map (north :: ·) else []) := by
            split <;> simp
          rw [or_iff_left hnorth, ih]
          constructor
          · rintro ⟨he, hn, t, ht⟩
            exact ⟨by omega, hn, t, .east ht⟩
          · rintro ⟨he, hn, t, ht⟩
            cases ht with
            | east ht => exact ⟨by omega, hn, _, ht⟩
        · rename_i h
          simp only [List.not_mem_nil, false_or]
          constructor
          · intro hm
            split at hm <;> simp at hm
          · rintro ⟨he, _, t, ht⟩
            cases ht with
            | east ht => exact (h ⟨by omega, by omega⟩).elim
      | north =>
        have heast : north :: w ∉
            (if 0 < e ∧ 0 < b then (schedules p q (a + p) (b - 1) (e - 1) n).map (east :: ·) else []) := by
          split <;> simp
        simp only [eastCount, northCount, List.mem_append, heast, false_or]
        split
        · rename_i h
          have ha : a - 1 + 1 = a := by omega
          rw [← ha] at ⊢
          simp only [Nat.add_sub_cancel, List.mem_map, List.cons.injEq, true_and,
            exists_eq_right]
          rw [ih]
          constructor
          · rintro ⟨he, hn, t, ht⟩
            exact ⟨he, by omega, t, .north ht⟩
          · rintro ⟨he, hn, t, ht⟩
            cases ht with
            | north ht => exact ⟨he, by omega, _, ht⟩
        · rename_i h
          simp only [List.not_mem_nil]
          constructor
          · exact False.elim
          · rintro ⟨_, hn, t, ht⟩
            cases ht with
            | north ht => exact (h ⟨by omega, by omega⟩).elim

theorem schedules_nodup (p q a b e n : Nat) : (schedules p q a b e n).Nodup := by
  rw [schedules]
  split
  · simp
  · rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · split
      · exact List.Pairwise.map _ (by intro x y h hxy; exact h (List.cons.inj hxy).2)
          (schedules_nodup p q _ _ _ _)
      · simp
    · split
      · exact List.Pairwise.map _ (by intro x y h hxy; exact h (List.cons.inj hxy).2)
          (schedules_nodup p q _ _ _ _)
      · simp
    · intro u hu v hv
      split at hu <;> split at hv <;> simp_all
      obtain ⟨_, _, rfl⟩ := hu
      obtain ⟨_, _, rfl⟩ := hv
      simp
termination_by e + n

def sliceStart (p q a b m : Nat) : State := ⟨0, b + q * a + (p * q - 1) * m⟩

theorem mem_slice_iff {p q a b m w} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    w ∈ schedules p q a b m (a + p * m) ↔
      ReverseTrace p q ⟨a, b⟩ w (sliceStart p q a b m) := by
  have hm := modulus_pos hp hq
  have hmul : p * q - 1 + 1 = q * p := by rw [Nat.mul_comm q p]; omega
  rw [mem_schedules_iff]
  constructor
  · rintro ⟨he, hn, ⟨⟨x, y⟩, ht⟩⟩
    obtain ⟨hx, hy⟩ := ht.balance
    simp only [he, hn] at hx hy
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hmul, Nat.add_mul, Nat.one_mul] at hy
    have : (⟨x, y⟩ : State) = sliceStart p q a b m := by
      simp only [sliceStart, State.mk.injEq]
      omega
    rwa [← this]
  · intro ht
    obtain ⟨hx, hy⟩ := ht.balance
    simp only [sliceStart, Nat.zero_add] at hx hy
    rw [hx, Nat.mul_add, ← Nat.mul_assoc, ← hmul, Nat.add_mul, Nat.one_mul] at hy
    have he : eastCount w = m := Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact ⟨he, by simpa [he] using hx, _, ht⟩

def scheduleCount (p q a b e n : Nat) : Nat := (schedules p q a b e n).length

theorem scheduleCount_step (p q a b e n : Nat) :
    scheduleCount p q a b e n =
      (if e = 0 ∧ n = 0 then 1 else 0) +
      (if 0 < e ∧ 0 < b then scheduleCount p q (a + p) (b - 1) (e - 1) n else 0) +
      (if 0 < n ∧ 0 < a then scheduleCount p q (a - 1) (b + q) e (n - 1) else 0) := by
  unfold scheduleCount
  rw [schedules]
  by_cases h : e = 0 ∧ n = 0
  · simp [h]
  · simp only [h, ↓reduceIte, List.length_append, Nat.zero_add]
    split <;> split <;> simp

end LeanProofs.Research.HeterogeneousTokenCycle
