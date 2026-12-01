import LeanProofs.Research.GaugePhase.Phase
import LeanProofs.Research.GaugePhase.ExampleData

namespace LeanProofs.GaugePhase.Example

/-- The same serviceability limit admits every binary case of the nonregular
split cycle but rejects a feasible fractional case. Both maxima are attained. -/
theorem split_cycle_false_pass :
    ∃ m, ∃ E : Elastic splitCycle m (1/4) (3/8), ∃ f : Displ m,
      BinaryPass splitCycle E f (9/20) ∧
      (∃ s, splitCycle.Independent s ∧ ∃ y, E.trial f s.loss y = 9/20) ∧
      FullPass splitCycle E f (6/13) ∧
      (∃ y, E.trial f (fun _ => 1/2) y = 6/13) ∧
      BinaryPass splitCycle E f (91/200) ∧ ¬ FullPass splitCycle E f (91/200) := by
  obtain ⟨m,E,f,hbase,hpattern,y,hy⟩ := sharp_geometry_of_flow splitDual splitFlow.flow
    splitFlow.nonneg splitFlow.symmetric splitFlow.diagonal splitFlow.support splitFlow.degree
    (α := 1/4) (ρ := 3/8) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have ha : (1/4 : Rat) < 1 := by decide +kernel
  have hρ : (0 : Rat) < 3/8 := by decide +kernel
  have hr : (3/8 : Rat) < 1 := by decide +kernel
  have hbin : ∀ s, normSq E.metric f + total (fun i => s.loss i * E.sensitivity i f) / (1-1/4) =
      3/8 + (3/16 : Rat) * weight splitPrice s := by
    intro s
    rw [hbase, hpattern]
    change _ = 3/8 + (3/16 : Rat) * weight splitDual.weights s
    have hc (a : Rat) : (3/8 : Rat) * (3/8) * a / (1-1/4) = (3/16 : Rat) * a := by
      have hc : (3/8 : Rat) * (3/8) * (1-1/4)⁻¹ = 3/16 := by decide +kernel
      grind only
    rw [hc]
  have hb : BinaryPass splitCycle E f (9/20) := by
    intro s hs q
    apply Rat.le_trans ((binary_exact E ha f hs).1 q)
    rw [hbin]
    have h : weight splitPrice s ≤ 2/5 := splitDual.bound s hs
    have hm := Rat.mul_le_mul_of_nonneg_left h (show (0 : Rat) ≤ 3/16 by decide +kernel)
    have hc : (3/8 : Rat) + (3/16)*(2/5) = 9/20 := by decide +kernel
    grind
  have hatt : ∃ s, splitCycle.Independent s ∧ ∃ y, E.trial f s.loss y = 9/20 := by
    obtain ⟨q,hq⟩ := (binary_exact E ha f split_sample_optimal.1).2
    refine ⟨sample 0,split_sample_optimal.1,q,?_⟩
    rw [hq, hbin, split_sample_optimal.2]
    decide +kernel
  have hhalf : E.trial f (fun _ => 1/2) y = 6/13 := by
    rw [hy, hbase]
    decide +kernel
  refine ⟨m,E,f,hb,hatt,?_,⟨y,hhalf⟩,?_,?_⟩
  · intro x hx q
    obtain ⟨z,hz,hh,hxq⟩ := E.trial_dominated_at_half f q hx
    apply Rat.le_trans hxq
    have h := half_bound E ha hρ hr f hz hh q
    have hsel (r : Rat) : total (fun i => if z i = r then E.sensitivity i f else 0) =
        (3/8)*(3/8)*weight splitPrice (fun i => decide (z i = r)) := by
      change _ = (3/8)*(3/8)*weight splitDual.weights _
      rw [← hpattern]
      apply total_congr
      intro i
      by_cases he : z i = r <;> simp [Pattern.loss, he, Rat.one_mul, Rat.zero_mul]
    rw [hsel 1, hsel (1/2), hbase] at h
    let u := weight splitPrice (ones z)
    let v := weight splitPrice (halves z)
    change E.trial f z q ≤ (3/8 : Rat) + ((3/8)*(3/8)*u)/(1-1/4) +
      ((3/8)*(3/8)*v)/(2-3/8) at h
    obtain ⟨s,hs,hw⟩ := rounding_gain splitColor hz splitPrice
    have hp : weight splitPrice s ≤ 2/5 := splitDual.bound s hs
    change u + (2/5 : Rat)*v ≤ weight splitPrice s at hw
    have hv : v ≤ 1 := by
      calc
        _ ≤ total splitPrice := total_le_total (fun i => by
          have hn : 0 ≤ splitPrice i := splitDual.nonnegative i
          cases he : halves z i <;> simp [Pattern.loss, he, Rat.one_mul, Rat.zero_mul, hn])
        _ = _ := splitDual.mass
    have scalar (a b c : Rat) (hab : a + (2/5 : Rat)*b ≤ c) (hc : c ≤ 2/5) (hb : b ≤ 1) :
        (3/8 : Rat) + ((3/8)*(3/8)*a)/(1-1/4) + ((3/8)*(3/8)*b)/(2-3/8) ≤ 6/13 := by
      have h₁ : (1-1/4 : Rat)⁻¹ = 4/3 := by decide +kernel
      have h₂ : (2-3/8 : Rat)⁻¹ = 8/13 := by decide +kernel
      grind only
    exact Rat.le_trans h (scalar u v _ hw hp hv)
  · intro s hs q
    exact Rat.le_trans (hb s hs q) (by decide +kernel)
  · intro hp
    have h := hp _ (half_feasible splitCycle) y
    rw [hhalf] at h
    exact (by decide +kernel : ¬ (6/13 : Rat) ≤ 91/200) h

end LeanProofs.GaugePhase.Example
