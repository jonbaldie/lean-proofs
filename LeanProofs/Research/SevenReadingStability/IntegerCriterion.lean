import LeanProofs.Research.SevenReadingStability.Proof

namespace LeanProofs.Research.SevenReadingStability

/-- Signed half-readings: `l j` is the physical reading at `-j` multiplied by `(-1)^j`. -/
def HalfOK (n : Nat) (A M D : Int) (f : Nat → Int) : Prop :=
  f 0 = M ∧ (∀ j ≤ n, bounded M (f j)) ∧
    ∀ j, j + 2 ≤ n → bounded D (A * f (j + 1) + f j - f (j + 2))

def Feasible (n : Nat) (A M D : Int) : Prop :=
  ∃ l r : Nat → Int, HalfOK n A M D l ∧ HalfOK n A M D r ∧
    bounded D (A * M - (l 1 + r 1))

def first (A M D : Int) : Int := (A * M - D + 1) / 2

def orbit (A M D s : Int) : Nat → Int
  | 0 => M
  | 1 => s
  | j + 2 => A * orbit A M D s (j + 1) + orbit A M D s j - D

def raw (A M D : Int) : Nat → Int := orbit A M D (first A M D)

theorem orbit_le_half (n : Nat) (A M D s : Int) (hA : 0 ≤ A) (f : Nat → Int)
    (hf : HalfOK n A M D f) (h1 : s ≤ f 1) :
    ∀ j ≤ n, orbit A M D s j ≤ f j := by
  have pair (j : Nat) : j + 1 ≤ n → orbit A M D s j ≤ f j ∧
      orbit A M D s (j + 1) ≤ f (j + 1) := by
    induction j with
    | zero => exact fun _ => ⟨by rw [orbit, hf.1]; exact Int.le_refl _, h1⟩
    | succ j ih =>
      intro hj
      obtain ⟨u, v⟩ := ih (by omega)
      have w := Int.mul_le_mul_of_nonneg_left v hA
      have o := (hf.2.2 j hj).2
      exact ⟨v, by change A * orbit A M D s (j + 1) + orbit A M D s j - D ≤ f (j + 2); omega⟩
  intro j hj
  cases j with
  | zero => rw [orbit, hf.1]; exact Int.le_refl _
  | succ j => exact (pair j hj).2

private theorem terminal_necessary (n : Nat) (A M D : Int) (hA : 0 ≤ A)
    (h : Feasible n A M D) : raw A M D n ≤ M := by
  obtain ⟨l, r, hl, hr, hc⟩ := h
  have hc := hc.2
  by_cases h1 : first A M D ≤ l 1
  · exact Int.le_trans (orbit_le_half n A M D _ hA l hl h1 n (Nat.le_refl n))
      (hl.2.1 n (Nat.le_refl n)).2
  · have h2 : first A M D ≤ r 1 := by unfold first at *; omega
    exact Int.le_trans (orbit_le_half n A M D _ hA r hr h2 n (Nat.le_refl n))
      (hr.2.1 n (Nat.le_refl n)).2

private def shiftedOrbit (A M D s : Int) (j : Nat) : Int := A * orbit A M D s j - D

private theorem shiftedOrbit_step (A M D s : Int) (j : Nat) :
    shiftedOrbit A M D s (j + 2) = A * shiftedOrbit A M D s (j + 1) + shiftedOrbit A M D s j := by
  simp only [shiftedOrbit, orbit]
  grind

private theorem orbit_caps_of_active (A M D s : Int) (hA : 3 ≤ A) (hD : D < A * M) (n : Nat)
    (ht : orbit A M D s (n + 1) ≤ M) : ∀ j ≤ n + 1, orbit A M D s j ≤ M := by
  let z := shiftedOrbit A M D s
  have hz : 0 < z 0 := by simpa [z, shiftedOrbit, orbit] using (show 0 < A * M - D by omega)
  have zn (j : Nat) : z (j + 2) = A * z (j + 1) + z j := shiftedOrbit_step A M D s j
  have inv (k : Nat) : (∀ j ≤ k + 1, z j ≤ z 0) ∨ (0 < z k ∧ z 0 < z (k + 1)) := by
    induction k with
    | zero =>
      by_cases h : z 1 ≤ z 0
      · left
        intro j hj
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact Int.le_refl _
        · exact h
      · exact Or.inr ⟨hz, Int.lt_of_not_ge h⟩
    | succ k ih =>
      change (∀ j ≤ k + 2, z j ≤ z 0) ∨ (0 < z (k + 1) ∧ z 0 < z (k + 2))
      have step := zn k
      rcases ih with h | ⟨prev, curr⟩
      · by_cases next : z (k + 2) ≤ z 0
        · left
          intro j hj
          by_cases e : j = k + 2
          · simpa [e] using next
          · exact h j (by omega)
        · right
          have old := h k (by omega)
          refine ⟨?_, by omega⟩
          apply Int.lt_of_not_ge
          intro hp
          have mul := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ A by omega) hp
          omega
      · right
        have hn : z (k + 1) ≤ A * z (k + 1) := by
          simpa using Int.mul_le_mul_of_nonneg_right (a := 1) (c := z (k + 1)) (by omega : 1 ≤ A) (by omega)
        exact ⟨by omega, by omega⟩
  have cap : z (n + 1) ≤ z 0 := by
    have hm := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ A by omega)
    change A * orbit A M D s (n + 1) - D ≤ A * M - D
    omega
  intro j hj
  have hjz := (inv n).resolve_right (fun h => by omega) j hj
  change A * orbit A M D s j - D ≤ A * M - D at hjz
  exact Int.le_of_mul_le_mul_left (by omega : A * orbit A M D s j ≤ A * M) (by omega)

theorem orbit_caps (A M D s : Int) (hA : 3 ≤ A) (hs : s ≤ M) (n : Nat)
    (ht : orbit A M D s (n + 1) ≤ M) : ∀ j ≤ n + 1, orbit A M D s j ≤ M := by
  by_cases hD : D < A * M
  · exact orbit_caps_of_active A M D s hA hD n ht
  · have cap (j : Nat) : orbit A M D s j ≤ M ∧ orbit A M D s (j+1) ≤ M := by
      induction j with
      | zero => exact ⟨Int.le_refl _, hs⟩
      | succ j ih =>
        have hm := Int.mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ A by omega)
        exact ⟨ih.2, by change A * orbit A M D s (j+1) + orbit A M D s j - D ≤ M; omega⟩
    exact fun j _ => (cap j).1

theorem clipped_orbit_half (n : Nat) (A M D s : Int) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hMD : M ≤ D) (cap : ∀ j ≤ n, orbit A M D s j ≤ M) :
    HalfOK n A M D (fun j => max 0 (orbit A M D s j)) := by
  let u := orbit A M D s
  have stop (j : Nat) (hj : j + 2 ≤ n) (h : u (j + 1) ≤ 0) : u (j + 2) ≤ 0 := by
    have mul := Int.mul_nonpos_of_nonneg_of_nonpos hA h
    have hc := cap j (by omega)
    change u j ≤ M at hc
    change A * u (j + 1) + u j - D ≤ 0
    omega
  refine ⟨Int.max_eq_right hM, ?_, ?_⟩
  · intro j hj
    have hc := cap j hj
    change bounded M (max 0 (orbit A M D s j))
    unfold bounded
    omega
  · intro j hj
    have hc : u j ≤ M := cap j (by omega)
    have step : u (j + 2) = A * u (j + 1) + u j - D := rfl
    change bounded D (A * max 0 (u (j + 1)) + max 0 (u j) - max 0 (u (j + 2)))
    unfold bounded
    by_cases h1 : u (j + 1) ≤ 0
    · have h2 := stop j hj h1
      simp only [Int.max_eq_left h1, Int.max_eq_left h2, Int.mul_zero, Int.zero_add, Int.sub_zero]
      omega
    · have h0 : 0 ≤ u j := by
        cases j with
        | zero => exact hM
        | succ j =>
          apply Int.le_of_not_gt
          intro hn
          exact h1 (stop j (by omega) (Int.le_of_lt hn))
      simp only [Int.max_eq_right h0, Int.max_eq_right (show 0 ≤ u (j + 1) by omega)]
      by_cases h2 : u (j + 2) ≤ 0
      · rw [Int.max_eq_left h2, Int.sub_zero]
        have hm := Int.mul_nonneg hA (show 0 ≤ u (j + 1) by omega)
        omega
      · rw [Int.max_eq_right (show 0 ≤ u (j + 2) by omega)]
        omega

/-- The raw terminal test decides exact integer feasibility for any positive radius. -/
theorem feasible_iff_terminal (n : Nat) (A M D : Int) (hA : 3 ≤ A) (hM : 0 ≤ M)
    (hD : 0 ≤ D) : Feasible (n + 1) A M D ↔ raw A M D (n + 1) ≤ M := by
  refine ⟨terminal_necessary _ _ _ _ (by omega), ?_⟩
  intro ht
  by_cases trivial : A * M ≤ D
  · let f : Nat → Int := fun j => if j = 0 then M else 0
    have hf : HalfOK (n + 1) A M D f := by
      refine ⟨rfl, ?_, ?_⟩
      · intro j _
        unfold bounded
        simp only [f]
        split <;> omega
      · intro j _
        have hMD : M ≤ D := by
          have h := Int.mul_le_mul_of_nonneg_right (a := 1) (c := M) (by omega : 1 ≤ A) hM
          simp at h
          omega
        simp only [f, Nat.succ_ne_zero, ite_false, Int.mul_zero, Int.zero_add, Int.sub_zero]
        unfold bounded
        split <;> omega
    refine ⟨f, f, hf, hf, ?_⟩
    have hAM := Int.mul_nonneg (show 0 ≤ A by omega) hM
    simp only [f, Nat.one_ne_zero, ite_false, Int.add_zero, Int.sub_zero, bounded]
    omega
  · have cap := orbit_caps_of_active A M D _ hA (by omega) n ht
    have hp : first A M D ≤ M := cap 1 (by omega)
    have hMD : M ≤ D := by
      have h := Int.mul_le_mul_of_nonneg_right (a := 3) (c := M) hA hM
      unfold first at hp
      omega
    let f := fun j => max 0 (raw A M D j)
    have hf : HalfOK (n + 1) A M D f := clipped_orbit_half _ _ _ _ _ (by omega) hM hMD cap
    refine ⟨f, f, hf, hf, ?_⟩
    change bounded D (A * M - (max 0 (first A M D) + max 0 (first A M D)))
    have hp0 : 0 ≤ first A M D := by unfold first; omega
    rw [Int.max_eq_right hp0]
    have hDpos : 0 < D := by
      by_cases hm : M = 0
      · simp [hm] at trivial
        omega
      · omega
    unfold bounded first
    omega

def continuant (A : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | j + 2 => A * continuant A (j + 1) + continuant A j

private def shifted (A M D : Int) : Nat → Int := shiftedOrbit A M D (first A M D)

private theorem shifted_step (A M D : Int) (j : Nat) :
    shifted A M D (j + 2) = A * shifted A M D (j + 1) + shifted A M D j :=
  shiftedOrbit_step A M D _ j

private theorem shifted_closed (n : Nat) (A M D : Int) :
    shifted A M D (n + 1) =
      continuant A (n + 1) * shifted A M D 1 + continuant A n * shifted A M D 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [continuant]
    | 1 => rw [shifted_step A M D 0]; simp [continuant]
    | j + 2 =>
      have u := ih j (by omega)
      have v := ih (j + 1) (by omega)
      rw [show j + 2 + 1 = (j + 1) + 2 by omega, shifted_step A M D (j + 1), v, u]
      change _ = (A * continuant A (j + 2) + continuant A (j + 1)) * shifted A M D 1 +
        (A * continuant A (j + 1) + continuant A j) * shifted A M D 0
      grind

/-- Continuant form of the test. The extra term is zero or `A * continuant A (n + 1)`. -/
theorem feasible_iff_parity (n : Nat) (A M D : Int) (hA : 3 ≤ A) (hM : 0 ≤ M)
    (hD : 0 ≤ D) :
    let F := continuant A (n + 1)
    let G := continuant A n
    Feasible (n + 1) A M D ↔
      (A^2 * F + 2 * A * (G - 1)) * M + A * F * ((A * M - D) % 2) ≤
        ((A + 2) * F + 2 * (G - 1)) * D := by
  dsimp only
  rw [feasible_iff_terminal n A M D hA hM hD]
  let F := continuant A (n + 1)
  let G := continuant A n
  have row : A * raw A M D (n + 1) - D =
      F * (A * first A M D - D) + G * (A * M - D) := shifted_closed n A M D
  have parity : 2 * first A M D = A * M - D + (A * M - D) % 2 := by
    unfold first
    omega
  have algebra : 2 * (A * raw A M D (n + 1) - A * M) =
      (A^2 * F + 2 * A * (G - 1)) * M + A * F * ((A * M - D) % 2) -
        ((A + 2) * F + 2 * (G - 1)) * D := by
    have prod := congrArg (fun z : Int => A * F * z) parity
    grind
  change raw A M D (n + 1) ≤ M ↔ (A^2 * F + 2 * A * (G - 1)) * M +
    A * F * ((A * M - D) % 2) ≤ ((A + 2) * F + 2 * (G - 1)) * D
  constructor
  · intro h
    have mul := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ A by omega)
    omega
  · intro h
    exact Int.le_of_mul_le_mul_left (by omega : A * raw A M D (n + 1) ≤ A * M) (by omega)

private theorem continuant_pos (A : Int) (hA : 1 ≤ A) (n : Nat) :
    1 ≤ continuant A (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact Int.le_refl _
    | 1 => simpa [continuant] using hA
    | j + 2 =>
      have hp := ih (j + 1) (by omega)
      have hq := ih j (by omega)
      have hm := Int.mul_nonneg (show 0 ≤ A by omega)
        (show 0 ≤ continuant A (j + 1 + 1) by omega)
      change 1 ≤ A * continuant A (j + 2) + continuant A (j + 1)
      exact Int.le_trans hq (by
        change 0 ≤ A * continuant A (j + 2) at hm
        omega)

/-- Scaling by two removes the parity term and exactly tests the half-integer grid. -/
theorem half_grid_iff (n : Nat) (A M D : Int) (hA : 3 ≤ A) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    let F := continuant A (n + 1)
    let G := continuant A n
    Feasible (n + 1) A (2*M) (2*D) ↔
      (A^2 * F + 2 * A * (G - 1)) * M ≤ ((A + 2) * F + 2 * (G - 1)) * D := by
  have criterion := feasible_iff_parity n A (2*M) (2*D) hA (by omega) (by omega)
  dsimp only at criterion ⊢
  rw [criterion]
  have even : (A * (2*M) - 2*D) % 2 = 0 := by
    have e : A * (2*M) = 2 * (A*M) := by grind
    omega
  simp only [even, Int.mul_zero, Int.add_zero]
  have twice (k v : Int) : k * (2*v) = 2 * (k*v) := by grind
  rw [twice, twice]
  omega

/-- A feasible half-grid budget always becomes integer-feasible after adding one. -/
theorem integer_at_next_budget (n : Nat) (A M D : Int) (hA : 3 ≤ A) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (h : Feasible (n + 1) A (2*M) (2*D)) : Feasible (n + 1) A M (D+1) := by
  have relaxed := (half_grid_iff n A M D hA hM hD).1 h
  apply (feasible_iff_parity n A M (D+1) hA hM (by omega)).2
  let F := continuant A (n + 1)
  let G := continuant A n
  let S := (A+2)*F + 2*(G-1)
  have hF : 1 ≤ F := continuant_pos A (by omega) n
  have hp : 0 ≤ A*F := Int.mul_nonneg (by omega) (by omega)
  have hg : 1 ≤ F + G := by
    cases n with
    | zero => change 1 ≤ F + 0; omega
    | succ n =>
      have h2 : 1 ≤ G := continuant_pos A (by omega) n
      omega
  have hs : A * F ≤ S := by
    change A * F ≤ (A+2)*F + 2*(G-1)
    have e : (A+2)*F = A*F + 2*F := by grind
    omega
  let e := (A * M - (D+1)) % 2
  have he : e ≤ 1 := by dsimp [e]; omega
  have debt : A*F*e ≤ A*F := by
    simpa using Int.mul_le_mul_of_nonneg_left he hp
  change (A^2 * F + 2*A*(G-1))*M + A*F*e ≤ S*(D+1)
  change (A^2 * F + 2*A*(G-1))*M ≤ S*D at relaxed
  rw [Int.mul_add, Int.mul_one]
  omega

private theorem half_three (A M D : Int) (hM : 0 ≤ M) (f : Nat → Int) :
    HalfOK 3 A M D f ↔ f 0 = M ∧ bounded M (f 1) ∧ bounded M (f 2) ∧ bounded M (f 3) ∧
      bounded D (A * f 1 + M - f 2) ∧ bounded D (A * f 2 + f 1 - f 3) := by
  constructor
  · rintro ⟨hz, h, o⟩
    have o0 := o 0 (by decide)
    change bounded D (A * f 1 + f 0 - f 2) at o0
    rw [hz] at o0
    exact ⟨hz, h 1 (by decide), h 2 (by decide), h 3 (by decide), o0, o 1 (by decide)⟩
  · rintro ⟨hz, h1, h2, h3, o0, o1⟩
    refine ⟨hz, ?_, ?_⟩
    · intro j hj
      have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · rw [hz]; exact ⟨by omega, Int.le_refl _⟩
      · exact h1
      · exact h2
      · exact h3
    · intro j hj
      have cases : j = 0 ∨ j = 1 := by omega
      rcases cases with rfl | rfl
      · change bounded D (A * f 1 + f 0 - f 2)
        rw [hz]; exact o0
      · exact o1

private def halfReadings (M u v w : Int) : Nat → Int
  | 0 => M
  | 1 => u
  | 2 => v
  | 3 => w
  | _ => 0

private theorem seven_iff_halves (A M D : Int) (hM : 0 ≤ M) :
    (∃ x : Readings, peak M x ∧ outputsBounded A D x ∧ (x.c = M ∨ x.c = -M)) ↔
      Feasible 3 A M D := by
  have positive (x : Readings) (h : peak M x) (o : outputsBounded A D x) (c : x.c = M) :
      Feasible 3 A M D := by
    rcases h with ⟨h3, h2, h1, _, k1, k2, k3⟩
    rcases o with ⟨o1, o2, o3, o4, o5⟩
    refine ⟨halfReadings M (-x.m1) x.m2 (-x.m3), halfReadings M x.p1 x.p2 x.p3,
      (half_three A M D hM _).2 ?_, (half_three A M D hM _).2 ?_, ?_⟩
    · simp only [halfReadings]
      simp only [bounded] at h1 h3 o1 o2 ⊢
      exact ⟨True.intro, by omega, h2, by omega, by grind, by grind⟩
    · simp only [halfReadings]
      rw [c] at o4
      exact ⟨True.intro, k1, k2, k3, o4, o5⟩
    · simp only [halfReadings, bounded] at o3 ⊢
      rw [c] at o3
      omega
  constructor
  · rintro ⟨x, hx, ho, hc | hc⟩
    · exact positive x hx ho hc
    · apply positive (flip x)
      · simp only [peak, bounded, flip] at hx ⊢
        omega
      · simp only [outputsBounded, bounded, flip] at ho ⊢
        grind
      · simp [flip, hc]
  · rintro ⟨l, r, hl, hr, hc⟩
    obtain ⟨_, l1, l2, l3, lo1, lo2⟩ := (half_three A M D hM l).1 hl
    obtain ⟨_, r1, r2, r3, ro1, ro2⟩ := (half_three A M D hM r).1 hr
    refine ⟨⟨-l 3, l 2, -l 1, M, r 1, r 2, r 3⟩, ?_, ?_, Or.inl rfl⟩
    · simp only [peak, bounded] at l1 l2 l3 r1 r2 r3 ⊢
      omega
    · simp only [outputsBounded, bounded] at lo1 lo2 hc ⊢
      exact ⟨by grind, by grind, by omega, ro1, ro2⟩

/-- Exact feasibility for the original seven readings, including either sign of the peak. -/
theorem seven_feasible_iff (A M D : Int) (hA : 3 ≤ A) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    (∃ x : Readings, peak M x ∧ outputsBounded A D x ∧ (x.c = M ∨ x.c = -M)) ↔
      (A^3 + 3*A - 2)*M + (A^2 + 1)*((A*M - D) % 2) ≤ (A^2 + 2*A + 3)*D := by
  rw [seven_iff_halves A M D hM, feasible_iff_terminal 2 A M D hA hM hD]
  have parity : 2 * first A M D = A*M - D + (A*M - D) % 2 := by
    unfold first
    omega
  have alg : 2 * (raw A M D 3 - M) =
      (A^3 + 3*A - 2)*M + (A^2 + 1)*((A*M-D) % 2) - (A^2 + 2*A + 3)*D := by
    simp only [raw, orbit]
    have prod := congrArg (fun z : Int => A^2 * z) parity
    grind
  change raw A M D 3 ≤ M ↔ _
  omega

/-- The rounded continuous bound accepts `D = 2`, but integer readings need `D = 3`. -/
theorem seven_rounding_gap : (34 : Int) ≤ 18 * 2 ∧
    ¬(∃ x : Readings, peak 1 x ∧ outputsBounded 3 2 x ∧ (x.c = 1 ∨ x.c = -1)) ∧
      (∃ x : Readings, peak 1 x ∧ outputsBounded 3 3 x ∧ (x.c = 1 ∨ x.c = -1)) := by
  rw [seven_feasible_iff 3 1 2 (by decide) (by decide) (by decide),
    seven_feasible_iff 3 1 3 (by decide) (by decide) (by decide)]
  decide

end LeanProofs.Research.SevenReadingStability
