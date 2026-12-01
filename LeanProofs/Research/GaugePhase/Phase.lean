import LeanProofs.Research.GaugePhase.Bounds
import LeanProofs.Research.GaugePhase.Construction
import LeanProofs.Research.GaugePhase.ColorDual
import LeanProofs.Research.GaugePhase.ColorSlackness
import LeanProofs.Research.GaugePhase.Flow
import LeanProofs.Research.GaugePhase.Rounding

namespace LeanProofs.GaugePhase

/-- Soundness only needs the primal lottery, which can be checked independently
of an optimality certificate. -/
theorem fullPass_of_binaryPass {G : Graph n} {p α ρ : Rat} (C : ColoringWitness G p)
    (hα : α < 1) (hρ : 0 < ρ) (hr : ρ < 1) (phase : 1-α ≤ p*(2-ρ))
    (E : Elastic G m α ρ) (f : Displ m) (limit : Rat)
    (pass : BinaryPass G E f limit) : FullPass G E f limit := by
  intro x hx y
  obtain ⟨z,hz,hh,hxy⟩ := E.trial_dominated_at_half f y hx
  let a := fun i => E.sensitivity i f
  obtain ⟨s,hs,hw⟩ := rounding_gain C hz a
  have hn : 0 ≤ weight a (halves z) := by
    apply sum_nonneg
    intro i _
    have hsens : 0 ≤ a i := BoundsScalar.square_div_nonneg _ _ (E.scale_pos i)
    cases h : halves z i <;> simp [Pattern.loss, h, Rat.zero_mul, Rat.one_mul, hsens]
  have ha : 0 < 1-α := by grind
  have hb : 0 < 2-ρ := by grind
  have hbnd := half_bound E hα hρ hr f hz hh y
  have hsel (k : Rat) :
      total (fun i => if z i = k then a i else 0) =
        weight a (fun i => decide (z i = k)) := by
    apply total_congr
    intro i
    by_cases h : z i = k <;> simp [Pattern.loss, h, Rat.zero_mul, Rat.one_mul]
  rw [hsel 1, hsel (1/2)] at hbnd
  change E.trial f z y ≤ normSq E.metric f + weight a (ones z)/(1-α) +
    weight a (halves z)/(2-ρ) at hbnd
  have hf : weight a (halves z)/(2-ρ) ≤ p * weight a (halves z)/(1-α) := by
    apply Rat.le_of_mul_le_mul_right _ ha
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ha)]
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.mul_assoc, Rat.mul_comm (1-α), ← Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.mul_comm p (weight a (halves z)), Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left phase hn
  have hg : weight a (ones z)/(1-α) + p*weight a (halves z)/(1-α) ≤ weight a s/(1-α) := by
    apply Rat.le_of_mul_le_mul_right _ ha
    rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt ha), Rat.div_mul_cancel (Rat.ne_of_gt ha),
      Rat.div_mul_cancel (Rat.ne_of_gt ha)]
    exact hw
  obtain ⟨q,hq⟩ := (binary_exact E hα f hs).2
  have hp := pass s hs q
  rw [hq] at hp
  change normSq E.metric f + weight a s/(1-α) ≤ limit at hp
  grind

theorem half_feasible (G : Graph n) : G.Feasible (fun _ => 1/2) := by
  constructor
  · intro i
    change 0 ≤ (1/2 : Rat) ∧ (1/2 : Rat) ≤ 1
    decide +kernel
  · intro i j _
    change (1/2 : Rat) + 1/2 ≤ 1
    decide +kernel

/-- Below the boundary, even the exact maximum of the binary audit is too small. -/
theorem falsePass_of_strict_reverse {G : Graph n} {p α ρ : Rat} (C : ColoringWitness G p)
    (W : WeightWitness G p) (he : ∃ i j, G.adj i j = true)
    (hα : 0 < α) (hαρ : α ≤ ρ) (hρα : ρ ≤ 2*α) (hr : ρ < 1)
    (phase : p*(2-ρ) < 1-α) :
    ∃ m, ∃ E : Elastic G m α ρ, ∃ f : Displ m,
      BinaryPass G E f (normSq E.metric f + ρ*ρ*p/(1-α)) ∧
        ¬ FullPass G E f (normSq E.metric f + ρ*ρ*p/(1-α)) := by
  obtain ⟨T⟩ := balanced_flow C W he
  obtain ⟨m,E,f,_,hpattern,y,hy⟩ := sharp_geometry_of_flow W T.flow T.nonneg T.symmetric
    T.diagonal T.support T.degree hα hαρ hρα hr
  have ha : 0 < 1-α := by grind
  have hb : 0 < 2-ρ := by grind
  have hsquare : 0 < ρ*ρ := Rat.mul_pos (by grind) (by grind)
  refine ⟨m,E,f,?_,?_⟩
  · intro s hs q
    apply Rat.le_trans ((binary_exact E (by grind) f hs).1 q)
    rw [hpattern]
    have h := Rat.mul_le_mul_of_nonneg_left (W.bound s hs) (Rat.le_of_lt hsquare)
    have h' : ρ*ρ*weight W.weights s/(1-α) ≤ ρ*ρ*p/(1-α) := by
      apply Rat.le_of_mul_le_mul_right _ ha
      simpa only [Rat.div_mul_cancel (Rat.ne_of_gt ha)] using h
    grind
  · intro h
    have hh := h (fun _ => 1/2) (half_feasible G) y
    rw [hy] at hh
    have h' : ρ*ρ/(2-ρ) ≤ ρ*ρ*p/(1-α) := by grind
    have h'' := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt ha)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ha)] at h''
    have h''' := Rat.mul_le_mul_of_nonneg_right h'' (Rat.le_of_lt hb)
    rw [Rat.mul_assoc (ρ*ρ/(2-ρ)), Rat.mul_comm (1-α) (2-ρ), ← Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.mul_assoc (ρ*ρ)] at h'''
    have hbad := Rat.le_of_mul_le_mul_left h''' hsquare
    grind

def UniversalSound (G : Graph n) (α ρ : Rat) : Prop :=
  ∀ m (E : Elastic G m α ρ) (f : Displ m) (limit : Rat), BinaryPass G E f limit → FullPass G E f limit

/-- Equality belongs to the sound side of the sharp phase boundary. -/
theorem binary_audit_phase {G : Graph n} {p α ρ : Rat} (C : ColoringWitness G p)
    (W : WeightWitness G p) (he : ∃ i j, G.adj i j = true)
    (hα : 0 < α) (hαρ : α ≤ ρ) (hρα : ρ ≤ 2*α) (hr : ρ < 1) :
    UniversalSound G α ρ ↔ 1-α ≤ p*(2-ρ) := by
  constructor
  · intro H
    by_cases h : 1-α ≤ p*(2-ρ)
    · exact h
    exfalso
    have hh : p*(2-ρ) < 1-α := by grind
    obtain ⟨m,E,f,hb,hf⟩ := falsePass_of_strict_reverse C W he hα hαρ hρα hr hh
    exact hf (H m E f _ hb)
  · intro h m E f limit H
    exact fullPass_of_binaryPass C (by grind) (by grind) hr h E f limit H

theorem coloring_value_unique {G : Graph n} {p q : Rat}
    (C : ColoringWitness G p) (W : WeightWitness G p)
    (C' : ColoringWitness G q) (W' : WeightWitness G q) : p = q :=
  Rat.le_antisymm (C.weak_duality W') (C'.weak_duality W)

/-- Every graph with an edge has an optimal fractional-coloring certificate
for which the boundary is sharp throughout the stated parameter range. -/
theorem sharp_fractional_coloring_phase (G : Graph n) (he : ∃ i j, G.adj i j = true) :
    ∃ (p : Rat) (_ : ColoringWitness G p) (_ : WeightWitness G p),
      ∀ α ρ : Rat, 0 < α → α ≤ ρ → ρ ≤ 2*α → ρ < 1 →
        (UniversalSound G α ρ ↔ 1-α ≤ p*(2-ρ)) := by
  have hn : 0 < n := by
    obtain ⟨i,_,_⟩ := he
    exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨p, ⟨C⟩, ⟨W⟩⟩ := fractional_coloring_duality G hn
  exact ⟨p,C,W,fun _ _ => binary_audit_phase C W he⟩

end LeanProofs.GaugePhase
