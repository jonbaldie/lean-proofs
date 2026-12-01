import Lean

namespace LeanProofs.Results.PeakStencil

def output (a b c : Int) : Int := 3*b + a - c

def Wing (m D : Int) (n : Nat) (x : Nat → Int) : Prop :=
  x 0 = m ∧ (∀ i ≤ n, -m ≤ x i ∧ x i ≤ m) ∧
    (∀ i, i+2 ≤ n → -D ≤ output (x i) (x (i+1)) (x (i+2)) ∧
      output (x i) (x (i+1)) (x (i+2)) ≤ D)

/-- The left wing stores the physical reading at `-i` multiplied by `(-1)^i`. -/
def Window (m D : Int) (l r : Nat) (left right : Nat → Int) : Prop :=
  Wing m D l left ∧ Wing m D r right ∧
    -D ≤ 3*m - left 1 - right 1 ∧ 3*m - left 1 - right 1 ≤ D

def orbit (m D s : Int) : Nat → Int
  | 0 => m
  | 1 => s
  | i+2 => 3 * orbit m D s (i+1) + orbit m D s i - D

private theorem orbit_invariant (m D s : Int) (hs : s ≤ m) (n : Nat) :
    (∀ i ≤ n+1, orbit m D s i ≤ m) ∨
      (m < orbit m D s (n+1) ∧ orbit m D s n ≤ orbit m D s (n+1) ∧
        orbit m D s (n+1) < orbit m D s (n+2)) := by
  induction n with
  | zero =>
    left
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Int.le_refl _
    · exact hs
  | succ n ih =>
    have h₀ := orbit.eq_3 m D s n
    have h₁ := orbit.eq_3 m D s (n+1)
    rcases ih with h | ⟨h, hprev, hnext⟩
    · by_cases hn : orbit m D s (n+2) ≤ m
      · left
        intro i hi
        by_cases he : i = n+2
        · simpa [he] using hn
        · exact h _ (by omega)
      · have hprev := h n (by omega)
        have hcurr := h (n+1) (by omega)
        right
        simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
        exact ⟨by omega, by omega, by omega⟩
    · right
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
      exact ⟨by omega, by omega, by omega⟩

private theorem orbit_le_of_terminal (m D s : Int) (hs : s ≤ m) (n : Nat)
    (h : orbit m D s (n+1) ≤ m) : ∀ i ≤ n+1, orbit m D s i ≤ m := by
  rcases orbit_invariant m D s hs n with hi | hi
  · exact hi
  · omega

private theorem orbit_lower {m D : Int} {n : Nat} {x : Nat → Int} (h : Wing m D n x)
    (i : Nat) (hi : i ≤ n) : orbit m D (x 1) i ≤ x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simpa [orbit] using Int.le_of_eq h.1.symm
    | succ i =>
      cases i with
      | zero => exact Int.le_refl _
      | succ i =>
        have h₀ := ih i (by omega) (by omega)
        have h₁ := ih (i+1) (by omega) (by omega)
        have h₂ := (h.2.2 i hi).2
        rw [orbit.eq_3]
        unfold output at h₂
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        omega

private theorem capped_orbit_wing {m D s : Int} {n : Nat} (hm : 0 ≤ m) (hD : m ≤ D)
    (hs : 0 ≤ s) (hsm : s ≤ m) (ht : orbit m D s (n+1) ≤ m) :
    Wing m D (n+1) (fun i => max 0 (orbit m D s i)) := by
  have h := orbit_le_of_terminal m D s hsm n ht
  refine ⟨Int.max_eq_right hm, ?_, ?_⟩
  · intro i hi
    have hu := h i hi
    dsimp
    omega
  · intro i hi
    have hp := h i (by omega)
    have hq := h (i+1) (by omega)
    have hr := h (i+2) hi
    have he := orbit.eq_3 m D s i
    have hsign : orbit m D s i < 0 → orbit m D s (i+1) ≤ 0 := by
      intro hn
      cases i with
      | zero => exact False.elim (Int.not_lt_of_ge hm hn)
      | succ i =>
        have hp' := h i (by omega)
        have he' := orbit.eq_3 m D s i
        simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
        omega
    dsimp [output]
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
    omega

structure Coefficients where
  start : Int
  peak : Int
  cap : Int

def coeff : Nat → Coefficients
  | 0 => ⟨0, 1, 0⟩
  | 1 => ⟨1, 0, 0⟩
  | i+2 =>
    let p := coeff i
    let q := coeff (i+1)
    ⟨3*q.start + p.start, 3*q.peak + p.peak, 3*q.cap + p.cap + 1⟩

private theorem start_nonneg (n : Nat) : 0 ≤ (coeff n).start := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        have h₀ := ih n (by omega)
        have h₁ := ih (n+1) (by omega)
        rw [coeff.eq_3]
        dsimp
        omega

private theorem start_pos (n : Nat) : 0 < (coeff (n+1)).start := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hn := start_nonneg n
    rw [coeff.eq_3]
    dsimp
    omega

private theorem orbit_coeff (m D s : Int) (n : Nat) :
    orbit m D s n = s * (coeff n).start + m * (coeff n).peak - D * (coeff n).cap := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [orbit, coeff]
    | succ n =>
      cases n with
      | zero => simp [orbit, coeff]
      | succ n =>
        rw [orbit.eq_3, ih n (by omega), ih (n+1) (by omega), coeff.eq_3]
        dsimp
        simp only [Int.mul_add, Int.mul_left_comm s 3, Int.mul_left_comm m 3,
          Int.mul_left_comm D 3, Int.mul_one]
        omega

def capacity (m D : Int) (n : Nat) : Int :=
  let c := coeff n
  min m ((m - m*c.peak + D*c.cap) / c.start)

private theorem le_capacity_iff (m D s : Int) (n : Nat) :
    s ≤ capacity m D (n+1) ↔ s ≤ m ∧ orbit m D s (n+1) ≤ m := by
  unfold capacity
  rw [Int.le_min, Int.le_ediv_iff_mul_le (start_pos n), orbit_coeff]
  omega

private theorem capacity_nonneg (m D : Int) (n : Nat) (hm : 0 ≤ m) (hD : m ≤ D) :
    0 ≤ capacity m D (n+1) := by
  apply (le_capacity_iff m D 0 n).2
  refine ⟨hm, ?_⟩
  have h : ∀ i : Nat, orbit m D 0 i ≤ m ∧ orbit m D 0 (i+1) ≤ 0 := by
    intro i
    induction i with
    | zero => simp [orbit]
    | succ i ih =>
      have he := orbit.eq_3 m D 0 i
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
      omega
  exact (h (n+1)).1

theorem wing_capacity {m D : Int} {n : Nat} {x : Nat → Int}
    (h : Wing m D (n+1) x) : x 1 ≤ capacity m D (n+1) := by
  apply (le_capacity_iff m D (x 1) n).2
  exact ⟨(h.2.1 1 (by omega)).2,
    Int.le_trans (orbit_lower h (n+1) (Nat.le_refl _)) (h.2.1 (n+1) (Nat.le_refl _)).2⟩

theorem wing_attains (m D : Int) (n : Nat) (hm : 0 ≤ m) (hD : m ≤ D) :
    ∃ x : Nat → Int, Wing m D (n+1) x ∧ x 1 = capacity m D (n+1) := by
  let s := capacity m D (n+1)
  have h := (le_capacity_iff m D s n).1 (Int.le_refl s)
  have hs := capacity_nonneg m D n hm hD
  exact ⟨_, capped_orbit_wing hm hD hs h.1 h.2, Int.max_eq_right hs⟩

theorem window_feasible_iff (m D : Int) (l r : Nat) :
    (∃ left right, Window m D (l+1) (r+1) left right) ↔
      0 ≤ m ∧ m ≤ D ∧ 3*m ≤ D + capacity m D (l+1) + capacity m D (r+1) := by
  constructor
  · rintro ⟨left, right, hl, hr, _, hout⟩
    have hm := hl.2.1 1 (by omega)
    have hL := (hl.2.1 1 (by omega)).2
    have hR := (hr.2.1 1 (by omega)).2
    have hL' := wing_capacity hl
    have hR' := wing_capacity hr
    omega
  · rintro ⟨hm, hD, h⟩
    obtain ⟨left, hl, hLs⟩ := wing_attains m D l hm hD
    obtain ⟨right, hr, hRs⟩ := wing_attains m D r hm hD
    have hL := (hl.2.1 1 (by omega)).2
    have hR := (hr.2.1 1 (by omega)).2
    exact ⟨left, right, hl, hr, by omega, by omega⟩

theorem symmetric_parity_iff (m D : Int) (n : Nat) :
    (∃ left right, Window m D (n+1) (n+1) left right) ↔
      0 ≤ m ∧ m ≤ D ∧
        let c := coeff (n+1)
        (3*m - D + (3*m - D) % 2)*c.start + 2*(m*c.peak) - 2*(D*c.cap) ≤ 2*m := by
  let s := (3*m - D + 1) / 2
  let c := coeff (n+1)
  have hTwo : 2*s = 3*m - D + (3*m - D) % 2 := by
    dsimp [s]
    omega
  have hMul := congrArg (fun t : Int => t * c.start) hTwo
  change (2*s)*c.start = _ at hMul
  rw [Int.mul_assoc] at hMul
  have hcap := le_capacity_iff m D s n
  have hOrb := orbit_coeff m D s (n+1)
  change orbit m D s (n+1) = s*c.start + m*c.peak - D*c.cap at hOrb
  rw [window_feasible_iff]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧
    (3*m-D+(3*m-D)%2)*c.start + 2*(m*c.peak) - 2*(D*c.cap) ≤ 2*m)
  have hceil (t : Int) : 3*m ≤ D+t+t ↔ s ≤ t := by
    dsimp [s]
    omega
  rw [hceil, hcap]
  constructor
  · rintro ⟨hm, hD, _, h⟩
    exact ⟨hm, hD, by omega⟩
  · rintro ⟨hm, hD, h⟩
    exact ⟨hm, hD, by omega, by omega⟩

theorem five_reading_budget (m D : Int) :
    (∃ left right, Window m D 2 2 left right) ↔
      0 ≤ m ∧ (9*m+4)/5 + (if m%5 = 1 then 1 else 0) ≤ D := by
  change (∃ left right, Window m D (1+1) (1+1) left right) ↔ _
  rw [symmetric_parity_iff]
  change (0 ≤ m ∧ m ≤ D ∧
    (3*m-D+(3*m-D)%2)*3 + 2*(m*1) - 2*(D*1) ≤ 2*m) ↔ _
  by_cases hr : m%5 = 1
  · simp only [hr, ite_true]
    omega
  · simp only [hr, ite_false]
    by_cases he : D = (9*m+4)/5
    · have hpar : 3*m-D = 6*(m/5) + m%5 := by omega
      have hp : (3*m-D)%2 = (m%5)%2 := by
        rw [hpar, Int.add_emod, Int.mul_emod]
        simp
      rw [hp]
      omega
    · omega

private theorem floor_scaled_lt (a N q : Int) (ha : 0 < a) (hq : 0 < q) :
    q*N / a < q*(N/a + 1) := by
  apply (Int.ediv_lt_iff_lt_mul ha).2
  rw [Int.mul_assoc]
  apply Int.mul_lt_mul_of_pos_left _ hq
  exact (Int.ediv_lt_iff_lt_mul ha).1 (by omega)

private theorem capacity_scaled (m D q : Int) (n : Nat) (hq : 0 < q) :
    capacity (q*m) (q*D) (n+1) < q*capacity m D (n+1) + q := by
  unfold capacity
  dsimp only
  let c := coeff (n+1)
  let N := m - m*c.peak + D*c.cap
  have he : q*m - q*m*c.peak + q*D*c.cap = q*N := by
    simp only [N, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  rw [he]
  change min (q*m) (q*N / c.start) < q*min m (N/c.start) + q
  by_cases h : m ≤ N/c.start
  · rw [Int.min_eq_left h]
    have hle : min (q*m) (q*N/c.start) ≤ q*m := Int.min_le_left ..
    omega
  · rw [Int.min_eq_right (show N/c.start ≤ m by omega)]
    have hle : min (q*m) (q*N/c.start) ≤ q*N/c.start := Int.min_le_right ..
    have hlt : q*N/c.start < q*(N/c.start) + q :=
      calc q*N/c.start < q*(N/c.start+1) := floor_scaled_lt c.start N q (start_pos n) hq
           _ = _ := by rw [Int.mul_add, Int.mul_one]
    omega

private theorem capacity_mono (m D E : Int) (n : Nat) (hm : 0 ≤ m) (hD : m ≤ D)
    (h : D ≤ E) : capacity m D (n+1) ≤ capacity m E (n+1) := by
  obtain ⟨x, hx, hs⟩ := wing_attains m D n hm hD
  have he : Wing m E (n+1) x :=
    ⟨hx.1, hx.2.1, fun i hi =>
      ⟨Int.le_trans (by omega) (hx.2.2 i hi).1, Int.le_trans (hx.2.2 i hi).2 h⟩⟩
  rw [← hs]
  exact wing_capacity he

theorem one_unit_rounding (m D q : Int) (l r : Nat) (hq : 0 < q)
    (h : ∃ left right, Window (q*m) (q*D) (l+1) (r+1) left right) :
    ∃ left right, Window m (D+1) (l+1) (r+1) left right := by
  rcases (window_feasible_iff ..).1 h with ⟨hm, hD, hsum⟩
  have hm' : 0 ≤ m := by
    apply Int.le_of_mul_le_mul_left _ hq
    simpa only [Int.mul_zero] using hm
  have hD' : m ≤ D := Int.le_of_mul_le_mul_left hD hq
  have hL := capacity_scaled m D q l hq
  have hR := capacity_scaled m D q r hq
  let u := capacity m D (l+1)
  let v := capacity m D (r+1)
  have hl : 3*m ≤ D + u + v + 1 := by
    by_cases hn : 3*m ≤ D+u+v+1
    · exact hn
    · have hmul := Int.mul_le_mul_of_nonneg_left
        (show D+u+v+2 ≤ 3*m by omega) (show 0 ≤ q by omega)
      simp only [Int.mul_add] at hmul
      rw [← Int.mul_assoc 3 q m, Int.mul_comm 3 q, Int.mul_assoc] at hsum
      change _ < q*u+q at hL
      change _ < q*v+q at hR
      have htwo : q*2 = q+q := by rw [show (2 : Int) = 1+1 by decide, Int.mul_add, Int.mul_one]
      omega
  have hu := capacity_mono m D (D+1) l hm' hD' (by omega)
  have hv := capacity_mono m D (D+1) r hm' hD' (by omega)
  change u ≤ _ at hu
  change v ≤ _ at hv
  exact (window_feasible_iff ..).2 ⟨hm', by omega, by omega⟩

theorem rounding_is_sharp :
    (∃ left right, Window 2 4 2 2 left right) ∧
      ¬ (∃ left right, Window 1 2 2 2 left right) ∧
      (∃ left right, Window 1 3 2 2 left right) := by
  simp only [window_feasible_iff]
  decide

def PhysicalWindow (m D : Int) (l r : Nat) (left right : Nat → Int) : Prop :=
  (left 0 = m ∧ (∀ i ≤ l, -m ≤ left i ∧ left i ≤ m) ∧
    (∀ i, i+2 ≤ l → -D ≤ output (left (i+2)) (left (i+1)) (left i) ∧
      output (left (i+2)) (left (i+1)) (left i) ≤ D)) ∧
  Wing m D r right ∧ -D ≤ 3*m + left 1 - right 1 ∧ 3*m + left 1 - right 1 ≤ D

def reflect (x : Nat → Int) (i : Nat) : Int := if i % 2 = 0 then x i else -x i

theorem physical_to_wings (m D : Int) (l r : Nat) (left right : Nat → Int) :
    PhysicalWindow m D l r left right ↔ Window m D l r (reflect left) right := by
  have hbox (i : Nat) : (-m ≤ left i ∧ left i ≤ m) ↔
      (-m ≤ reflect left i ∧ reflect left i ≤ m) := by
    unfold reflect
    split <;> omega
  have hout (i : Nat) :
      (-D ≤ output (left (i+2)) (left (i+1)) (left i) ∧
        output (left (i+2)) (left (i+1)) (left i) ≤ D) ↔
      (-D ≤ output (reflect left i) (reflect left (i+1)) (reflect left (i+2)) ∧
        output (reflect left i) (reflect left (i+1)) (reflect left (i+2)) ≤ D) := by
    by_cases he : i%2 = 0
    · have h₁ : (i+1)%2 ≠ 0 := by omega
      have h₂ : (i+2)%2 = 0 := by omega
      simp only [reflect, output, he, h₁, h₂, ite_true, ite_false]
      omega
    · have h₁ : (i+1)%2 = 0 := by omega
      have h₂ : (i+2)%2 ≠ 0 := by omega
      simp only [reflect, output, he, h₁, h₂, ite_true, ite_false]
      omega
  have h₀ : reflect left 0 = left 0 := rfl
  have h₁ : reflect left 1 = -left 1 := rfl
  unfold PhysicalWindow Window Wing
  rw [h₀, h₁, Int.sub_neg]
  exact and_congr (and_congr Iff.rfl (and_congr (forall_congr' fun i =>
    forall_congr' fun _ => hbox i) (forall_congr' fun i => forall_congr' fun _ => hout i))) Iff.rfl

private theorem physical_exists_iff (m D : Int) (l r : Nat) :
    (∃ left right, PhysicalWindow m D (l+1) (r+1) left right) ↔
      (∃ left right, Window m D (l+1) (r+1) left right) := by
  constructor
  · rintro ⟨left, right, h⟩
    exact ⟨reflect left, right, (physical_to_wings ..).1 h⟩
  · rintro ⟨left, right, h⟩
    refine ⟨reflect left, right, (physical_to_wings ..).2 ?_⟩
    have hr : reflect (reflect left) = left := by
      funext i
      unfold reflect
      split <;> omega
    rw [hr]
    exact h

theorem physical_feasible_iff (m D : Int) (l r : Nat) :
    (∃ left right, PhysicalWindow m D (l+1) (r+1) left right) ↔
      0 ≤ m ∧ m ≤ D ∧ 3*m ≤ D + capacity m D (l+1) + capacity m D (r+1) :=
  (physical_exists_iff m D l r).trans (window_feasible_iff m D l r)

theorem physical_one_unit_rounding (m D q : Int) (l r : Nat) (hq : 0 < q)
    (h : ∃ left right, PhysicalWindow (q*m) (q*D) (l+1) (r+1) left right) :
    ∃ left right, PhysicalWindow m (D+1) (l+1) (r+1) left right :=
  (physical_exists_iff m (D+1) l r).2
    (one_unit_rounding m D q l r hq ((physical_exists_iff (q*m) (q*D) l r).1 h))

theorem asymmetric_example :
    (∃ left right, PhysicalWindow 8 15 2 3 left right) ∧
      ¬ (∃ left right, PhysicalWindow 8 15 3 3 left right) := by
  simp only [physical_feasible_iff]
  decide

end LeanProofs.Results.PeakStencil
