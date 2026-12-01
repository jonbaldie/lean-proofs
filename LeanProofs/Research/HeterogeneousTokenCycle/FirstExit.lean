import LeanProofs.Research.HeterogeneousTokenCycle.Schedules

namespace LeanProofs.Research.HeterogeneousTokenCycle

def oneWall (p a e n : Nat) : Nat :=
  (if e = 0 ∧ n = 0 then 1 else 0) +
  (if 0 < e then oneWall p (a + p) (e - 1) n else 0) +
  (if 0 < n ∧ 0 < a then oneWall p (a - 1) e (n - 1) else 0)
termination_by e + n

def firstExitSum (p q a b e n : Nat) (pay : Nat → Nat → Nat → Nat) : Nat :=
  (if 0 < e then
    if 0 < b then firstExitSum p q (a + p) (b - 1) (e - 1) n pay
    else pay (a + p) (e - 1) n
   else 0) +
  (if 0 < n ∧ 0 < a then firstExitSum p q (a - 1) (b + q) e (n - 1) pay else 0)
termination_by e + n

theorem oneWall_eq_count_add_firstExit (p q a b e n : Nat) :
    oneWall p a e n = scheduleCount p q a b e n + firstExitSum p q a b e n (oneWall p) := by
  have heast :
      (if 0 < e then oneWall p (a + p) (e - 1) n else 0) =
        (if 0 < e ∧ 0 < b then scheduleCount p q (a + p) (b - 1) (e - 1) n else 0) +
        (if 0 < e then
          if 0 < b then firstExitSum p q (a + p) (b - 1) (e - 1) n (oneWall p)
          else oneWall p (a + p) (e - 1) n
         else 0) := by
    by_cases he : 0 < e
    · by_cases hb : 0 < b
      · simpa [he, hb] using oneWall_eq_count_add_firstExit p q (a + p) (b - 1) (e - 1) n
      · simp [he, hb]
    · simp [he]
  have hnorth :
      (if 0 < n ∧ 0 < a then oneWall p (a - 1) e (n - 1) else 0) =
        (if 0 < n ∧ 0 < a then scheduleCount p q (a - 1) (b + q) e (n - 1) else 0) +
        (if 0 < n ∧ 0 < a then firstExitSum p q (a - 1) (b + q) e (n - 1) (oneWall p) else 0) := by
    by_cases hn : 0 < n ∧ 0 < a
    · simpa [hn] using oneWall_eq_count_add_firstExit p q (a - 1) (b + q) e (n - 1)
    · simp [hn]
  rw [oneWall, scheduleCount_step, firstExitSum, heast, hnorth]
  omega
termination_by e + n

theorem firstExitSum_zero_of_e_le_b (p q a b e n : Nat) (pay : Nat → Nat → Nat → Nat)
    (h : e ≤ b) : firstExitSum p q a b e n pay = 0 := by
  rw [firstExitSum]
  have heast :
      (if 0 < e then
        if 0 < b then firstExitSum p q (a + p) (b - 1) (e - 1) n pay
        else pay (a + p) (e - 1) n
       else 0) = 0 := by
    split
    · have hb : 0 < b := by omega
      simp only [hb, ↓reduceIte]
      exact firstExitSum_zero_of_e_le_b p q _ _ _ _ pay (by omega)
    · rfl
  have hnorth :
      (if 0 < n ∧ 0 < a then firstExitSum p q (a - 1) (b + q) e (n - 1) pay else 0) = 0 := by
    split
    · exact firstExitSum_zero_of_e_le_b p q _ _ _ _ pay (by omega)
    · rfl
  rw [heast, hnorth]
termination_by e + n

theorem oneWall_eq_count_of_e_le_b {p q a b e n : Nat} (h : e ≤ b) :
    oneWall p a e n = scheduleCount p q a b e n := by
  rw [oneWall_eq_count_add_firstExit p q a b e n, firstExitSum_zero_of_e_le_b p q a b e n _ h,
    Nat.add_zero]

def exitPrefixCount (p q a b k : Nat) : Nat := scheduleCount p q a b (b + q * k) k

theorem mem_exit_prefix_iff {p q a b k : Nat} {w : List Move} :
    w ∈ schedules p q a b (b + q * k) k ↔
      northCount w = k ∧ ∃ h, ReverseTrace p q ⟨a, b⟩ w ⟨h, 0⟩ := by
  rw [mem_schedules_iff]
  constructor
  · rintro ⟨he, hn, ⟨⟨x, y⟩, ht⟩⟩
    obtain ⟨_, hy⟩ := ht.balance
    change y + eastCount w = b + q * northCount w at hy
    have : y = 0 := by rw [he, hn] at hy; omega
    subst y
    exact ⟨hn, _, ht⟩
  · rintro ⟨hn, h, ht⟩
    obtain ⟨_, hy⟩ := ht.balance
    change 0 + eastCount w = b + q * northCount w at hy
    exact ⟨by simpa [hn] using hy, hn, _, ht⟩

theorem first_exit_point {p q a b h : Nat} {w : List Move}
    (ht : ReverseTrace p q ⟨a, b⟩ w ⟨h, 0⟩) :
    eastCount (Move.east :: w) = b + q * northCount w + 1 ∧
    h + p + northCount w = a + p * (b + q * northCount w + 1) := by
  obtain ⟨hx, hy⟩ := ht.balance
  change h + northCount w = a + p * eastCount w at hx
  change 0 + eastCount w = b + q * northCount w at hy
  rw [Nat.zero_add] at hy
  rw [eastCount, hy, Nat.mul_succ]
  rw [hy] at hx
  omega

theorem scheduleCount_le_binary (p q a b e n : Nat) :
    scheduleCount p q a b e n ≤ 2 ^ (e + n) := by
  rw [scheduleCount_step]
  by_cases hz : e = 0 ∧ n = 0
  · simp [hz]
  · have he :
        (if 0 < e ∧ 0 < b then scheduleCount p q (a + p) (b - 1) (e - 1) n else 0) ≤
          2 ^ (e + n - 1) := by
      split
      · rename_i h
        have harg : e - 1 + n = e + n - 1 := by omega
        simpa only [harg] using scheduleCount_le_binary p q (a + p) (b - 1) (e - 1) n
      · exact Nat.zero_le _
    have hn :
        (if 0 < n ∧ 0 < a then scheduleCount p q (a - 1) (b + q) e (n - 1) else 0) ≤
          2 ^ (e + n - 1) := by
      split
      · rename_i h
        have harg : e + (n - 1) = e + n - 1 := by omega
        simpa only [harg] using scheduleCount_le_binary p q (a - 1) (b + q) e (n - 1)
      · exact Nat.zero_le _
    have harg : e + n = (e + n - 1) + 1 := by omega
    have hpow : 2 ^ (e + n) = 2 ^ (e + n - 1) * 2 :=
      (congrArg (fun j : Nat => 2 ^ j) harg).trans (Nat.pow_succ _ _)
    simp only [hz, ↓reduceIte, Nat.zero_add]
    omega
termination_by e + n

theorem exit_geometric_numerator (p q a b k : Nat) :
    exitPrefixCount p q a b k * p ^ k ≤ 2 ^ (b + 1) * (2 ^ (q + 1) * p) ^ k := by
  have h := scheduleCount_le_binary p q a b (b + q * k) k
  calc
    _ ≤ 2 ^ (b + q * k + k) * p ^ k := Nat.mul_le_mul_right _ h
    _ ≤ 2 ^ (b + 1 + (q + 1) * k) * p ^ k := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul, Nat.one_mul]; omega
    _ = _ := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_pow, Nat.mul_assoc]

theorem exit_geometric_contracts {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    2 ^ (q + 1) * p < (p + 1) ^ (q + 1) := by
  have hp' : 3 ≤ p + 1 := by omega
  have hb : 2 ^ 3 * p < (p + 1) ^ 3 := by
    have hsq : 9 ≤ (p + 1) ^ 2 := Nat.pow_le_pow_left hp' 2
    have hm := Nat.mul_le_mul_right (p + 1) hsq
    rw [Nat.pow_succ]
    change 8 * p < (p + 1) ^ 2 * (p + 1)
    omega
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
  have he : q + 1 = 3 + z := by omega
  rw [he, Nat.pow_add, Nat.pow_add]
  calc
    _ = (2 ^ 3 * p) * 2 ^ z := by ac_rfl
    _ < (p + 1) ^ 3 * 2 ^ z := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem critical_harmonic (p h : Nat) :
    (h + p + 1) + p * h = (p + 1) * (h + 1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

example : scheduleCount 2 3 1 1 2 5 = 6 := by cbv

end LeanProofs.Research.HeterogeneousTokenCycle
