import LeanProofs.Research.BoundedRunCompression.ResiduePair

namespace LeanProofs.Research.BoundedRunCompression

private def anchor (M : Nat) : List Edge := [⟨0, 1⟩, ⟨(M : Int) - 1, 1⟩]

private theorem anchor_cost (M : Nat) (hM : 0 < M) (t : Int) :
    (M - 1 ≤ cycleCost (anchor M) t) ∧
      (cycleCost (anchor M) t = M - 1 ↔ 0 ≤ t ∧ t < M) := by
  let d := ceilRuns (t - 0).natAbs 1 + (ceilRuns (t - ((M : Int) - 1)).natAbs 1 + 0)
  change (M - 1 ≤ d) ∧ (d = M - 1 ↔ _)
  dsimp [d]
  simp only [ceilRuns, Nat.add_sub_cancel, Nat.div_one, Int.sub_zero]
  let v := t - ((M : Int) - 1)
  change M - 1 ≤ t.natAbs + v.natAbs ∧
    (t.natAbs + v.natAbs = M - 1 ↔ 0 ≤ t ∧ t < M)
  by_cases ht : 0 ≤ t <;> by_cases hv : 0 ≤ v
  · have h₁ := Int.natAbs_of_nonneg ht
    have h₂ := Int.natAbs_of_nonneg hv
    dsimp [v] at *
    omega
  · have h₁ := Int.natAbs_of_nonneg ht
    have h₂ := Int.ofNat_natAbs_of_nonpos (show v ≤ 0 by omega)
    dsimp [v] at *
    omega
  · dsimp [v] at hv
    omega
  · have h₁ := Int.ofNat_natAbs_of_nonpos (show t ≤ 0 by omega)
    have h₂ := Int.ofNat_natAbs_of_nonpos (show v ≤ 0 by omega)
    dsimp [v] at *
    omega

private def pairs (gs : List Exclusion) (M : Nat) : List Edge :=
  gs.flatMap (·.edges M)

def compiledCycle (gs : List Exclusion) (M : Nat) : List Edge := anchor M ++ pairs gs M

def compiledBase (gs : List Exclusion) (M : Nat) : Nat :=
  M - 1 + total (gs.map (·.baseline M))

def violations (gs : List Exclusion) (t : Int) : Nat := total (gs.map (·.penalty t))

private theorem pairs_lower (gs : List Exclusion) (M : Nat)
    (hd : ∀ g ∈ gs, g.modulus ∣ M) (t : Int) :
    total (gs.map (·.baseline M)) + violations gs t ≤ cycleCost (pairs gs M) t := by
  induction gs with
  | nil => simp [pairs, cycleCost, violations, total]
  | cons g gs ih =>
    rw [pairs, List.flatMap_cons, cycleCost_append]
    have hl := g.cost_lower M (hd g (by simp)) t
    have ht := ih (fun a ha => hd a (by simp [ha]))
    simp only [List.map_cons, total, violations, pairs] at *
    omega

private theorem pairs_exact (gs : List Exclusion) (M : Nat)
    (hd : ∀ g ∈ gs, g.modulus ∣ M) (t : Int) (hl : 0 ≤ t) (hr : t < M) :
    cycleCost (pairs gs M) t = total (gs.map (·.baseline M)) + violations gs t := by
  induction gs with
  | nil => simp [pairs, cycleCost, violations, total]
  | cons g gs ih =>
    rw [pairs, List.flatMap_cons, cycleCost_append, g.cost_in_window M (hd g (by simp)) t hl hr]
    have ht := ih (fun a ha => hd a (by simp [ha]))
    rw [pairs] at ht
    rw [ht]
    simp only [List.map_cons, total, violations]
    omega

theorem violations_mod (gs : List Exclusion) (M : Nat)
    (hd : ∀ g ∈ gs, g.modulus ∣ M) (t : Int) :
    violations gs (t % (M : Int)) = violations gs t := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [violations, List.map_cons, total] at *
    rw [g.penalty_mod M (hd g (by simp)), ih (fun a ha => hd a (by simp [ha]))]

theorem compiled_cost (gs : List Exclusion) (M : Nat) (hM : 0 < M)
    (hd : ∀ g ∈ gs, g.modulus ∣ M) (t : Int) :
    compiledBase gs M + violations gs t ≤ cycleCost (compiledCycle gs M) t ∧
      (cycleCost (compiledCycle gs M) t = compiledBase gs M + violations gs t ↔
        0 ≤ t ∧ t < M) := by
  rw [compiledCycle, cycleCost_append, compiledBase]
  obtain ⟨ha, he⟩ := anchor_cost M hM t
  have hp := pairs_lower gs M hd t
  constructor
  · omega
  · constructor
    · intro h
      exact he.mp (by omega)
    · rintro ⟨hl, hr⟩
      rw [he.mpr ⟨hl, hr⟩, pairs_exact gs M hd t hl hr, Nat.add_assoc]

theorem compiled_caps (gs : List Exclusion) (M : Nat) :
    ∀ e ∈ compiledCycle gs M, 0 < e.cap := by
  intro e he
  simp only [compiledCycle, List.mem_append, anchor, List.mem_cons, List.not_mem_nil,
    or_false, pairs, List.mem_flatMap] at he
  rcases he with (rfl | rfl) | ⟨g, _, hg⟩
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · have := g.two_le
    simp only [Exclusion.edges, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact Nat.lt_of_lt_of_le (by decide) ‹2 ≤ g.modulus›

theorem compiled_simple (gs : List Exclusion) (M : Nat) (hg : gs ≠ []) :
    3 ≤ (compiledCycle gs M).length := by
  cases gs with
  | nil => contradiction
  | cons g gs => simp [compiledCycle, anchor, pairs, Exclusion.edges]

theorem compiled_budget_iff (gs : List Exclusion) (M K : Nat) (hM : 0 < M)
    (hd : ∀ g ∈ gs, g.modulus ∣ M) :
    CycleBudget (compiledCycle gs M) (compiledBase gs M + K) ↔
      ∃ t : Int, 0 ≤ t ∧ t < M ∧ violations gs t ≤ K := by
  rw [cycle_budget_iff _ _ (compiled_caps gs M)]
  constructor
  · rintro ⟨t, ht⟩
    have h := (compiled_cost gs M hM hd t).1
    exact ⟨t % (M : Int), Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), by
      rw [violations_mod gs M hd]; omega⟩
  · rintro ⟨t, hl, hr, ht⟩
    refine ⟨t, ?_⟩
    rw [(compiled_cost gs M hM hd t).2.mpr ⟨hl, hr⟩]
    omega

/-- The anchor excludes all outside minimizers, not just outside representatives of an
attained minimum. Thus the minimizing shifts are exactly the minimum-violation times in the window. -/
theorem compiled_minimizers_iff (gs : List Exclusion) (M : Nat) (hM : 0 < M)
    (hd : ∀ g ∈ gs, g.modulus ∣ M) (t : Int) :
    (∀ u : Int, cycleCost (compiledCycle gs M) t ≤ cycleCost (compiledCycle gs M) u) ↔
      0 ≤ t ∧ t < M ∧ ∀ u : Int, 0 ≤ u → u < M → violations gs t ≤ violations gs u := by
  obtain ⟨ht, he⟩ := compiled_cost gs M hM hd t
  constructor
  · intro h
    let r := t % (M : Int)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrM : r < M := Int.emod_lt_of_pos _ (by omega)
    have hr := (compiled_cost gs M hM hd r).2.mpr ⟨hr0, hrM⟩
    have hp : violations gs r = violations gs t := violations_mod gs M hd t
    have htr := h r
    rw [hr, hp] at htr
    have hzone := he.mp (by omega)
    refine ⟨hzone.1, hzone.2, ?_⟩
    intro u hu0 huM
    have htu := h u
    rw [he.mpr hzone, (compiled_cost gs M hM hd u).2.mpr ⟨hu0, huM⟩] at htu
    omega
  · rintro ⟨hl, hr, h⟩ u
    have hu := (compiled_cost gs M hM hd u).1
    have hp := h (u % (M : Int)) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
    rw [violations_mod gs M hd] at hp
    rw [he.mpr ⟨hl, hr⟩]
    omega

theorem compiled_baseline_shifts (gs : List Exclusion) (M : Nat) (hM : 0 < M)
    (hd : ∀ g ∈ gs, g.modulus ∣ M) (t : Int) :
    cycleCost (compiledCycle gs M) t ≤ compiledBase gs M ↔
      0 ≤ t ∧ t < M ∧ violations gs t = 0 := by
  obtain ⟨hl, he⟩ := compiled_cost gs M hM hd t
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := he.mp (by omega)
    exact ⟨h₁, h₂, by omega⟩
  · rintro ⟨h₁, h₂, hz⟩
    rw [he.mpr ⟨h₁, h₂⟩, hz, Nat.add_zero]
    exact Nat.le_refl _

end LeanProofs.Research.BoundedRunCompression
