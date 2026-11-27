import Lean

namespace LeanProofs.Research.MarginReversal

-- Extras beyond the mandatory one observation per team.
def Local (C x y : Nat) : Prop := (x = 0 ∨ y = 0) ∧ x ≤ C ∧ y ≤ C

def Rate (D x y : Nat) : Prop :=
  D * ((x + 1) + (y + 1)) ≥ (D + 1) * (x + 1) * (y + 1)

theorem local_rate (D x y : Nat) (hD : 0 < D) :
    Rate D x y ↔ Local (D - 1) x y := by
  unfold Rate Local
  constructor
  · intro h
    have hxy : x * y = 0 := by
      by_cases hz : x * y = 0
      · exact hz
      · have hn := hz
        have hp : 0 < x * y := Nat.pos_of_ne_zero hn
        have hm : x * y ≤ D * (x * y) := by
          simpa using Nat.mul_le_mul_right (x * y) hD
        have hm2 : D ≤ D * (x*y) := by
          simpa using Nat.mul_le_mul_left D hp
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at h
        omega
    have hd : x = 0 ∨ y = 0 := Nat.mul_eq_zero.mp hxy
    constructor
    · exact hd
    constructor
    · rcases hd with hx | hy
      · omega
      · subst y
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at h
        omega
    · rcases hd with hx | hy
      · subst x
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at h
        omega
      · omega
  · rintro ⟨h, hx, hy⟩
    rcases h with hx0 | hy0
    · subst x
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at *
      omega
    · subst y
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at *
      omega

inductive Groups (C : Nat) : Nat → Nat → Nat → Prop
  | nil : Groups C 0 0 0
  | cons {n s t x y} : Local C x y → Groups C n s t →
      Groups C (n + 1) (s + x) (t + y)

theorem local_total {C x y : Nat} (h : Local C x y) : x + y ≤ C := by
  rcases h with ⟨h, hx, hy⟩
  rcases h with h | h <;> omega

theorem total_bound {C n s t : Nat} (h : Groups C n s t) : s + t ≤ n * C := by
  induction h with
  | nil => simp
  | @cons n s t x y hl hg ih =>
    have := local_total hl
    simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem support_counts {C n s t : Nat} (h : Groups C n s t) :
    ∃ p q, p+q ≤ n ∧ s ≤ p*C ∧ t ≤ q*C := by
  induction h with
  | nil => exact ⟨0, 0, by simp⟩
  | @cons n s t x y hl hg ih =>
    obtain ⟨p, q, hpq, hs, ht⟩ := ih
    rcases hl with ⟨hz, hx, hy⟩
    rcases hz with hx0 | hy0
    · refine ⟨p, q+1, ?_, ?_, ?_⟩
      · omega
      · simpa [hx0] using hs
      · simp only [Nat.add_mul, Nat.one_mul]; omega
    · refine ⟨p+1, q, ?_, ?_, ?_⟩
      · omega
      · simp only [Nat.add_mul, Nat.one_mul]; omega
      · simpa [hy0] using ht

theorem supported_balanced_bound {C k r p q : Nat}
    (hcount : p+q ≤ 2*k) (hl : r ≤ p*C) (hr : r ≤ q*C) : r ≤ k*C := by
  have hsmall : p ≤ k ∨ q ≤ k := by omega
  rcases hsmall with hp | hq
  · exact Nat.le_trans hl (Nat.mul_le_mul_right C hp)
  · exact Nat.le_trans hr (Nat.mul_le_mul_right C hq)

theorem balanced_bound {C k r : Nat} (h : Groups C (2*k) r r) : r ≤ k*C := by
  obtain ⟨p, q, hc, hl, hr⟩ := support_counts h
  exact supported_balanced_bound hc hl hr

-- Split a bounded amount over n slots, each holding at most C.
theorem fill (C n r : Nat) (h : r ≤ n*C) :
    ∃ xs : List Nat, xs.length = n ∧ xs.sum = r ∧ ∀ x ∈ xs, x ≤ C := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by simp at h; omega
    subst r
    exact ⟨[], by simp⟩
  | succ n ih =>
    let x := min r C
    let rest := r - x
    have hx : x ≤ C := Nat.min_le_right _ _
    have hrest : rest ≤ n*C := by
      dsimp [rest, x]
      by_cases hr : r ≤ C
      · simp [Nat.min_eq_left hr]
      · have hc : C ≤ r := by omega
        simp only [Nat.min_eq_right hc]
        simp only [Nat.succ_mul] at h
        omega
    obtain ⟨xs, hlen, hsum, hcap⟩ := ih rest hrest
    refine ⟨x :: xs, by simp [hlen], ?_, ?_⟩
    · simp only [List.sum_cons, hsum]
      dsimp [rest, x]
      have := Nat.min_le_left r C
      omega
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact hcap z hz

theorem construct_left {C : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x ≤ C) :
    Groups C xs.length xs.sum 0 := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have hx : x ≤ C := h x (by simp)
    have ht : ∀ x ∈ xs, x ≤ C := by intro x hx; exact h x (by simp [hx])
    have hg := Groups.cons (C := C) (x := x) (y := 0) ⟨Or.inr rfl, hx, Nat.zero_le C⟩ (ih ht)
    simpa [Nat.add_comm] using hg

theorem construct_right {C : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x ≤ C) :
    Groups C xs.length 0 xs.sum := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have hx : x ≤ C := h x (by simp)
    have ht : ∀ x ∈ xs, x ≤ C := by intro x hx; exact h x (by simp [hx])
    have hg := Groups.cons (C := C) (x := 0) (y := x) ⟨Or.inl rfl, Nat.zero_le C, hx⟩ (ih ht)
    simpa [Nat.add_comm] using hg

theorem append_groups {C n s t m u v : Nat} (h : Groups C n s t)
    (g : Groups C m u v) : Groups C (n+m) (s+u) (t+v) := by
  induction g with
  | nil => simpa using h
  | @cons m u v x y hl hg ih =>
    have := Groups.cons hl ih
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this

theorem balanced_feasible (C k r : Nat) :
    Groups C (2*k) r r ↔ r ≤ k*C := by
  constructor
  · exact balanced_bound
  · intro h
    obtain ⟨xs, hn, hs, hc⟩ := fill C k r h
    have hl := construct_left xs hc
    have hr := construct_right xs hc
    have ha := append_groups hl hr
    simpa [hn, hs, Nat.two_mul] using ha

def Feasible (D k N : Nat) : Prop :=
  ∃ r, N = 2*k + r ∧ Groups (D-1) (2*k) r r

theorem sharp_feasibility (D k N : Nat) :
    Feasible D k N ↔ 2*k ≤ N ∧ N ≤ 2*k + k*(D-1) := by
  unfold Feasible
  constructor
  · rintro ⟨r, rfl, h⟩
    have := balanced_bound h
    omega
  · rintro ⟨hl, hu⟩
    refine ⟨N - 2*k, by omega, ?_⟩
    apply (balanced_feasible _ _ _).2
    omega

inductive RateGroups (D : Nat) : Nat → Nat → Nat → Prop
  | nil : RateGroups D 0 0 0
  | cons {n s t x y} : Rate D x y → RateGroups D n s t →
      RateGroups D (n+1) (s+x) (t+y)

theorem rate_groups_iff (D : Nat) (hD : 0 < D) (n s t : Nat) :
    RateGroups D n s t ↔ Groups (D-1) n s t := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons hr hg ih => exact .cons ((local_rate D _ _ hD).1 hr) ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons hl hg ih => exact .cons ((local_rate D _ _ hD).2 hl) ih

def RateFeasible (D k N : Nat) : Prop :=
  ∃ r, N = 2*k + r ∧ RateGroups D (2*k) r r

theorem sharp_rate_feasibility (D k N : Nat) (hD : 0 < D) :
    RateFeasible D k N ↔ 2*k ≤ N ∧ N ≤ 2*k + k*(D-1) := by
  have he : RateFeasible D k N ↔ Feasible D k N := by
    unfold RateFeasible Feasible
    simp only [rate_groups_iff D hD]
  exact he.trans (sharp_feasibility D k N)

/-- An unmatched group in an odd-sized partition cannot add balanced capacity. -/
theorem balanced_feasible_any (C n r : Nat) : Groups C n r r ↔ r ≤ (n / 2) * C := by
  constructor
  · intro h
    obtain ⟨p, q, hcount, hl, hr⟩ := support_counts h
    have : p ≤ n / 2 ∨ q ≤ n / 2 := by omega
    rcases this with hp | hq
    · exact Nat.le_trans hl (Nat.mul_le_mul_right C hp)
    · exact Nat.le_trans hr (Nat.mul_le_mul_right C hq)
  · intro h
    have main := (balanced_feasible C (n / 2) r).mpr h
    have extra (m : Nat) : Groups C m 0 0 := by
      induction m with
      | zero => exact .nil
      | succ m ih => exact .cons ⟨Or.inl rfl, Nat.zero_le C, Nat.zero_le C⟩ ih
    have whole := append_groups main (extra (n % 2))
    have hn : 2 * (n / 2) + n % 2 = n := by omega
    simpa [hn] using whole

def SaturatedReversal (D n N g : Nat) : Prop :=
  (∃ r, N = n + r ∧ RateGroups D n r r) ∧ n + g ≤ N - n

/-- A saturated reversal beats the other team's total by at least `g` successes
exactly in this budget interval. Both odd and even group counts are allowed. -/
theorem reversal_budget_interval (D n N g : Nat) (hD : 0 < D) :
    SaturatedReversal D n N g ↔ 2 * n + g ≤ N ∧ N ≤ n + (n / 2) * (D - 1) := by
  simp only [SaturatedReversal, rate_groups_iff D hD, balanced_feasible_any]
  constructor
  · rintro ⟨⟨r, hr, hcap⟩, hgap⟩
    omega
  · rintro ⟨hgap, hcap⟩
    exact ⟨⟨N - n, by omega, by omega⟩, by omega⟩

example : SaturatedReversal 6 3 8 2 := by
  apply (reversal_budget_interval 6 3 8 2 (by omega)).2
  decide

end LeanProofs.Research.MarginReversal
