import Rigidity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace NestedQuantization
open Real Filter Topology MeasureTheory
noncomputable section

/-- Integrated distance from a uniformly distributed query to the nearer endpoint. -/
def cellDistortion (g : ℝ) := ∫ x in 0..g, min x (g-x)
def distortion (s : Multiset ℝ) := (s.map cellDistortion).sum

theorem cellDistortion_eq {g : ℝ} (hg : 0 ≤ g) : cellDistortion g = g^2/4 := by
  have hc : Continuous (fun x : ℝ => min x (g-x)) := by fun_prop
  unfold cellDistortion
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := g/2) (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
  have h₁ : (∫ x in 0..g/2, min x (g-x)) = ∫ x in 0..g/2, x := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by positivity)] at hx; exact min_eq_left (by linarith [hx.2])
  have h₂ : (∫ x in g/2..g, min x (g-x)) = ∫ x in g/2..g, g-x := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx; exact min_eq_right (by linarith [hx.1])
  rw [h₁,h₂,intervalIntegral.integral_sub (f := fun _ : ℝ => g) (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable ..)]
  simp [integral_id,intervalIntegral.integral_const]; ring

theorem distortion_eq (d : Design) (i : ℕ) : distortion (d.gaps i) = moment (d.gaps i)/4 := by
  have aux (s : Multiset ℝ) (hp : ∀ x ∈ s, 0 < x) : distortion s = moment s/4 := by
    induction s using Multiset.induction with
    | empty => simp [distortion,moment]
    | cons x s ih =>
      specialize ih (fun y hy => hp y (by simp [hy]))
      simp only [distortion,moment,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      rw [cellDistortion_eq (hp x (by simp)).le,ih]; ring
  exact aux _ (unit_mass d i).2

/-- Recurrent bounded excess over the harmonic integral-distortion benchmark forces
    convergence at every budget (not merely at the recurrent horizons). -/
theorem quantization_rigidity (d : Design) (h : ∃ B : ℝ, ∀ M : ℕ, ∃ N ≥ M,
    (∑ i ∈ Finset.range N, distortion (d.gaps i)) ≤ (C/4)*harmonic N+B) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*distortion (d.gaps n)) atTop (𝓝 (C/4)) := by
  obtain ⟨B,hB⟩ := h
  have hb : recurrentRegret d := by
    refine ⟨4*B,fun M => ?_⟩
    obtain ⟨N,hn,hcost⟩ := hB M
    refine ⟨N,hn,?_⟩; simp only [distortion_eq,← Finset.sum_div] at hcost; linarith
  simpa only [distortion_eq,mul_div_assoc] using (recurrent_regret_rigidity d hb).div_const 4

/-- Failure of the sharp pointwise limit forces excess to escape to positive infinity. -/
theorem excess_escapes (d : Design) (h : ¬ Tendsto (fun n : ℕ => ((n:ℝ)+1)*distortion (d.gaps n)) atTop (𝓝 (C/4))) :
    Tendsto (fun N => (∑ i ∈ Finset.range N, distortion (d.gaps i)) - (C/4)*harmonic N) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  by_contra! hn
  apply h; apply quantization_rigidity
  refine ⟨b,fun M => ?_⟩
  obtain ⟨N,hN,ht⟩ := frequently_atTop.mp hn M
  exact ⟨N,hN,by linarith⟩

end
end NestedQuantization
