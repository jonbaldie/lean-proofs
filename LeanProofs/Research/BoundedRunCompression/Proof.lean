import Lean

namespace LeanProofs.Research.BoundedRunCompression

def ceilRuns (n c : Nat) : Nat := (n + c - 1) / c

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_le_length_mul (c : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ c) : total xs ≤ xs.length * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx : x ≤ c := h x (by simp)
    have ht : ∀ y ∈ xs, y ≤ c := by
      intro y hy
      exact h y (by simp [hy])
    simp only [total, List.length_cons, Nat.succ_mul]
    have := ih ht
    omega

theorem ceilRuns_le_of_le_mul {n c k : Nat} (hc : 0 < c)
    (h : n ≤ k * c) : ceilRuns n c ≤ k := by
  unfold ceilRuns
  apply (Nat.div_le_iff_le_mul hc).2
  omega

theorem lower_bound (c : Nat) (hc : 0 < c) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ c) : ceilRuns (total xs) c ≤ xs.length :=
  ceilRuns_le_of_le_mul hc (total_le_length_mul c xs h)

def schedule (n c : Nat) : List Nat :=
  List.replicate (n / c) c ++ if n % c = 0 then [] else [n % c]

theorem total_replicate (k c : Nat) : total (List.replicate k c) = k * c := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp [List.replicate_succ, total, ih, Nat.succ_mul, Nat.add_comm]

theorem schedule_total (n c : Nat) : total (schedule n c) = n := by
  have h := Nat.div_add_mod n c
  have ha : ∀ xs ys, total (xs ++ ys) = total xs + total ys := by
    intro xs ys
    induction xs with
    | nil => simp [total]
    | cons x xs ih => simp [total, ih, Nat.add_assoc]
  simp only [schedule, ha, total_replicate]
  split <;> simp_all [total, Nat.mul_comm]

theorem schedule_bounded (n c : Nat) (hc : 0 < c) :
    ∀ x ∈ schedule n c, x ≤ c := by
  intro x hx
  simp only [schedule, List.mem_append, List.mem_replicate] at hx
  have hm := Nat.mod_lt n hc
  split at hx <;> simp_all <;> omega

theorem schedule_length (n c : Nat) (hc : 0 < c) :
    (schedule n c).length = ceilRuns n c := by
  have hm := Nat.mod_lt n hc
  have hd := Nat.div_add_mod n c
  rw [Nat.mul_comm] at hd
  unfold schedule ceilRuns
  simp only [List.length_append, List.length_replicate]
  split
  next hz =>
    simp only [List.length_nil, Nat.add_zero]
    symm
    apply (Nat.div_eq_iff hc).2
    constructor <;> omega
  next hz =>
    simp only [List.length_cons, List.length_nil]
    symm
    apply (Nat.div_eq_iff hc).2
    constructor
    · simp only [Nat.add_mul, Nat.one_mul]; omega
    · simp only [Nat.add_mul, Nat.one_mul]; omega

theorem one_coordinate_optimal (n c : Nat) (hc : 0 < c) :
    (∃ xs, total xs = n ∧ (∀ x ∈ xs, x ≤ c) ∧ xs.length = ceilRuns n c) ∧
    (∀ xs, total xs = n → (∀ x ∈ xs, x ≤ c) → ceilRuns n c ≤ xs.length) := by
  constructor
  · exact ⟨schedule n c, schedule_total n c, schedule_bounded n c hc, schedule_length n c hc⟩
  · intro xs ht hb
    rw [← ht]
    exact lower_bound c hc xs hb

def signedTotal : List Int → Int
  | [] => 0
  | x :: xs => x + signedTotal xs

theorem signed_abs_total_le (xs : List Int) :
    (signedTotal xs).natAbs ≤ total (xs.map Int.natAbs) := by
  induction xs with
  | nil => simp [signedTotal, total]
  | cons x xs ih =>
    simp only [signedTotal, List.map_cons, total]
    exact Nat.le_trans (Int.natAbs_add_le x (signedTotal xs)) (Nat.add_le_add_left ih _)

theorem signed_lower_bound (c : Nat) (hc : 0 < c) (xs : List Int)
    (hb : ∀ x ∈ xs, x.natAbs ≤ c) :
    ceilRuns (signedTotal xs).natAbs c ≤ xs.length := by
  apply ceilRuns_le_of_le_mul hc
  have h := total_le_length_mul c (xs.map Int.natAbs) (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hb y hy)
  simp only [List.length_map] at h
  exact Nat.le_trans (signed_abs_total_le xs) h

theorem cast_total (xs : List Nat) : signedTotal (xs.map (fun (x : Nat) => (x : Int))) = (total xs : Int) := by
  induction xs with
  | nil => simp [signedTotal, total]
  | cons x xs ih => simp [signedTotal, total, ih]

theorem neg_total (xs : List Int) : signedTotal (xs.map Neg.neg) = -signedTotal xs := by
  induction xs with
  | nil => simp [signedTotal]
  | cons x xs ih => simp [signedTotal, ih, Int.neg_add]

def signedSchedule (z : Int) (c : Nat) : List Int :=
  let xs := (schedule z.natAbs c).map (fun (x : Nat) => (x : Int))
  if z < 0 then xs.map Neg.neg else xs

theorem signed_schedule_total (z : Int) (c : Nat) : signedTotal (signedSchedule z c) = z := by
  unfold signedSchedule
  split
  · rename_i h
    rw [neg_total, cast_total, schedule_total]
    cases z with
    | ofNat n => omega
    | negSucc n => simp; omega
  · rename_i h
    rw [cast_total, schedule_total]
    exact Int.natAbs_of_nonneg (by omega)

theorem signed_schedule_length (z : Int) (c : Nat) (hc : 0 < c) :
    (signedSchedule z c).length = ceilRuns z.natAbs c := by
  unfold signedSchedule
  split <;> simp only [List.length_map, schedule_length _ _ hc]

theorem signed_schedule_bounded (z : Int) (c : Nat) (hc : 0 < c) :
    ∀ x ∈ signedSchedule z c, x.natAbs ≤ c := by
  intro x hx
  unfold signedSchedule at hx
  split at hx
  · simp only [List.mem_map] at hx
    obtain ⟨y, ⟨a, ha, rfl⟩, rfl⟩ := hx
    simpa using schedule_bounded z.natAbs c hc a ha
  · simp only [List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simpa using schedule_bounded z.natAbs c hc a ha

theorem signed_optimal (z : Int) (c : Nat) (hc : 0 < c) :
    (∃ xs, signedTotal xs = z ∧ (∀ x ∈ xs, x.natAbs ≤ c) ∧
      xs.length = ceilRuns z.natAbs c) ∧
    (∀ xs, signedTotal xs = z → (∀ x ∈ xs, x.natAbs ≤ c) →
      ceilRuns z.natAbs c ≤ xs.length) := by
  constructor
  · exact ⟨signedSchedule z c, signed_schedule_total z c, signed_schedule_bounded z c hc,
      signed_schedule_length z c hc⟩
  · intro xs ht hb
    rw [← ht]
    exact signed_lower_bound c hc xs hb

theorem signed_budget_iff (z : Int) (c budget : Nat) (hc : 0 < c) :
    (∃ xs, signedTotal xs = z ∧ (∀ x ∈ xs, x.natAbs ≤ c) ∧ xs.length ≤ budget) ↔
      ceilRuns z.natAbs c ≤ budget := by
  constructor
  · rintro ⟨xs, ht, hb, hl⟩
    have h := signed_lower_bound c hc xs hb
    rw [ht] at h
    exact Nat.le_trans h hl
  · intro h
    exact ⟨signedSchedule z c, signed_schedule_total z c,
      signed_schedule_bounded z c hc, by rw [signed_schedule_length z c hc]; exact h⟩

end LeanProofs.Research.BoundedRunCompression
