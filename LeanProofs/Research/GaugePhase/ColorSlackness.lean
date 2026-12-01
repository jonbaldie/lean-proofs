import LeanProofs.Research.GaugePhase.ColorGameSums

namespace LeanProofs.GaugePhase

open Lean.Grind Std OrderedRing

private theorem expected_weight (μ : Lottery n) (w : Cells n → Rat) :
    sum μ (fun e => e.2 * weight w e.1) = total (fun i => Lottery.marginal μ i * w i) := by
  induction μ with
  | nil => simp [Lottery.marginal, sum, Rat.zero_mul, GameSum.zero]
  | cons e μ ih =>
    change e.2 * weight w e.1 + sum μ _ = total (fun i => (e.2 * e.1.loss i + Lottery.marginal μ i) * w i)
    have expand (i : Cells n) : (e.2 * e.1.loss i + Lottery.marginal μ i) * w i =
        e.2 * (e.1.loss i * w i) + Lottery.marginal μ i * w i := by grind only
    rw [ih]
    simp only [expand, GameSum.add, GameSum.scale, weight]

private theorem slack_sum (μ : Lottery n) (w : Cells n → Rat) (q : Rat) :
    sum μ (fun e => e.2 * (q - weight w e.1)) =
      q * Lottery.mass μ - sum μ (fun e => e.2 * weight w e.1) := by
  induction μ with
  | nil => simp [sum, Lottery.mass, Rat.mul_zero, Rat.sub_self]
  | cons e μ ih =>
    change e.2 * (q - weight w e.1) + sum μ _ = q * (e.2 + Lottery.mass μ) - (e.2 * weight w e.1 + sum μ _)
    rw [ih]
    grind only

theorem ColoringWitness.duality_gap {G : Graph n} (c : ColoringWitness G p) (w : WeightWitness G q) :
    sum c.lottery (fun e => e.2 * (q - weight w.weights e.1)) = q - p := by
  rw [slack_sum, expected_weight]
  simp only [c.mass, c.marginal, GameSum.scale, w.mass, Rat.mul_one]

private theorem nonnegative_sum {xs : List α} (f : α → Rat) (h : ∀ e ∈ xs, 0 ≤ f e) :
    0 ≤ sum xs f ∧ ∀ e ∈ xs, f e ≤ sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨ht, hle⟩ := ih (fun e he => h e (by simp [he]))
    change 0 ≤ f x + sum xs f ∧ _
    refine ⟨Rat.add_nonneg hx ht, ?_⟩
    intro e he
    change f e ≤ f x + sum xs f
    rcases List.mem_cons.mp he with rfl | he
    · grind only
    · have := hle e he
      grind only

private theorem slack_nonneg {G : Graph n} (c : ColoringWitness G p) (w : WeightWitness G q)
    (e : Pattern n × Rat) (he : e ∈ c.lottery) : 0 ≤ e.2 * (q - weight w.weights e.1) := by
  obtain ⟨hs, ha⟩ := c.valid e he
  have := w.bound e.1 hs
  exact mul_nonneg ha (by grind only)

theorem ColoringWitness.weak_duality {G : Graph n} (c : ColoringWitness G p) (w : WeightWitness G q) :
    p ≤ q := by
  have h := (nonnegative_sum _ (slack_nonneg c w)).1
  rw [c.duality_gap w] at h
  grind only

theorem ColoringWitness.weight_eq_of_pos {G : Graph n} (c : ColoringWitness G p) (w : WeightWitness G p)
    {e : Pattern n × Rat} (he : e ∈ c.lottery) (hpos : 0 < e.2) : weight w.weights e.1 = p := by
  have h := (nonnegative_sum _ (slack_nonneg c w)).2 e he
  rw [c.duality_gap w] at h
  have hle := w.bound e.1 (c.valid e he).1
  apply Classical.byContradiction
  intro hne
  have := mul_pos hpos (show 0 < p - weight w.weights e.1 by grind only)
  grind only

end LeanProofs.GaugePhase
