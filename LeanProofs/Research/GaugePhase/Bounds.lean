import LeanProofs.Research.GaugePhase.BoundsGeometry
import LeanProofs.Research.GaugePhase.BoundsScalar

namespace LeanProofs.GaugePhase

open BoundsGeometry

variable {n m : Nat} {G : Graph n} {α ρ : Rat}

private def selected (s : Pattern n) (f : Cells n → Rat) : Rat :=
  total fun i => if s i then f i else 0

private theorem selected_congr (s : Pattern n) {f g : Cells n → Rat}
    (h : ∀ i, s i = true → f i = g i) : selected s f = selected s g := by
  apply total_congr
  intro i
  cases hi : s i with
  | false => rfl
  | true => simpa [hi] using h i hi

private theorem selected_le (s : Pattern n) {f g : Cells n → Rat}
    (h : ∀ i, s i = true → f i ≤ g i) : selected s f ≤ selected s g := by
  apply total_le
  intro i
  cases hi : s i with
  | false => change (0 : Rat) ≤ 0; decide
  | true => simpa [hi] using h i hi

private theorem selected_le_total (s : Pattern n) (f : Cells n → Rat) (h : ∀ i, 0 ≤ f i) :
    selected s f ≤ total f := by
  apply total_le
  intro i
  cases hi : s i with
  | false => simpa only [hi, Bool.false_eq_true, ite_false] using h i
  | true => simp

private theorem selected_add (s : Pattern n) (f g : Cells n → Rat) :
    selected s (fun i => f i + g i) = selected s f + selected s g := by
  unfold selected
  rw [← total_add]
  exact total_congr fun i => by cases s i <;> simp [Rat.add_zero]

private theorem selected_sub (s : Pattern n) (f g : Cells n → Rat) :
    selected s (fun i => f i - g i) = selected s f - selected s g := by
  unfold selected
  rw [← total_sub]
  exact total_congr fun i => by cases s i <;> simp [Rat.sub_self]

private theorem selected_mul (s : Pattern n) (k : Rat) (f : Cells n → Rat) :
    selected s (fun i => k * f i) = k * selected s f := by
  unfold selected
  rw [← total_mul]
  exact total_congr fun i => by cases s i <;> simp [Rat.mul_zero]

private theorem selected_div (s : Pattern n) (k : Rat) (f : Cells n → Rat) :
    selected s (fun i => f i / k) = selected s f / k := by
  unfold selected
  rw [← total_div]
  exact total_congr fun i => by cases s i <;> simp [Rat.div_def, Rat.zero_mul]

private theorem binary_loss (E : Elastic G m α ρ) (s : Pattern n) (y : Displ m) :
    E.lossEnergy s.loss y = selected s (fun i => E.sensitivity i y) := by
  apply total_congr
  intro i
  simp only [Pattern.loss]
  cases s i <;> simp [Rat.zero_mul, Rat.one_mul]

private theorem norm_synth_add (E : Elastic G m α ρ) {s : Pattern n} (hs : G.Independent s)
    (c : Cells n → Rat) (r : Displ m) :
    normSq E.metric (vadd (synth E s c) r) =
      normSq E.metric r + selected s (fun i =>
        2 * c i * dot E.metric (E.mode i) r + c i * (c i * (α * E.scale i))) := by
  have hnorm : normSq E.metric (synth E s c) =
      selected s (fun i => c i * (c i * (α * E.scale i))) := by
    unfold normSq
    rw [dot_synth]
    exact selected_congr s fun i hi => by rw [synth_on E hs c i hi]
  rw [norm_add, hnorm, dot_comm E.metric (synth E s c) r, dot_synth, selected_add]
  rw [show (total fun i => if s i then c i * dot E.metric (E.mode i) r else 0) =
    selected s (fun i => c i * dot E.metric (E.mode i) r) from rfl, ← selected_mul]
  have heq := selected_congr s (f := fun i => 2 * (c i * dot E.metric (E.mode i) r))
    (g := fun i => 2 * c i * dot E.metric (E.mode i) r) (fun _ _ => by grind)
  rw [heq]
  grind

private theorem trial_centered (E : Elastic G m α ρ) (f : Displ m) (x : Loss n)
    (y : Displ m) :
    E.trial f x y = normSq E.metric f - normSq E.metric (vsub y f) + E.lossEnergy x y := by
  rw [Elastic.trial, norm_sub, dot_comm E.metric y f]
  grind

private def fullCoeff (E : Elastic G m α ρ) (f : Displ m) (i : Cells n) : Rat :=
  (dot E.metric (E.mode i) f / (1 - α)) / E.scale i

private def fullCenter (E : Elastic G m α ρ) (s : Pattern n) (f : Displ m) : Displ m :=
  vadd f (synth E s (fullCoeff E f))

private theorem center_response (E : Elastic G m α ρ) (hα : α < 1)
    {s : Pattern n} (hs : G.Independent s) (f : Displ m) (i : Cells n)
    (hi : s i = true) :
    dot E.metric (E.mode i) (fullCenter E s f) = dot E.metric (E.mode i) f / (1 - α) := by
  have hk : 1 - α ≠ 0 := by grind
  have hscale : E.scale i ≠ 0 := Rat.ne_of_gt (E.scale_pos i)
  rw [fullCenter, dot_add, synth_on E hs (fullCoeff E f) i hi, fullCoeff]
  grind => ring

private theorem binary_at_offset (E : Elastic G m α ρ) (hα : α < 1)
    {s : Pattern n} (hs : G.Independent s) (f r : Displ m) :
    E.trial f s.loss (vadd (fullCenter E s f) r) =
      normSq E.metric f + E.lossEnergy s.loss f / (1 - α) -
        (normSq E.metric r - E.lossEnergy s.loss r) := by
  let c := fullCoeff E f
  have hy : vsub (vadd (fullCenter E s f) r) f = vadd (synth E s c) r := by
    funext j
    simp only [vsub, vadd, fullCenter, c]
    grind
  rw [trial_centered, hy, norm_synth_add E hs, binary_loss, binary_loss, binary_loss]
  have hsum :
      selected s (fun i => E.sensitivity i (vadd (fullCenter E s f) r)) -
        selected s (fun i =>
          2 * c i * dot E.metric (E.mode i) r + c i * (c i * (α * E.scale i))) =
      selected s (fun i => E.sensitivity i f) / (1 - α) +
        selected s (fun i => E.sensitivity i r) := by
    rw [← selected_sub, ← selected_div, ← selected_add]
    apply selected_congr s
    intro i hi
    have hscale : E.scale i ≠ 0 := Rat.ne_of_gt (E.scale_pos i)
    simp only [Elastic.sensitivity, dot_add, center_response E hα hs f i hi, c, fullCoeff]
    have h := BoundsScalar.full_square α (dot E.metric (E.mode i) f)
      (dot E.metric (E.mode i) r) (E.scale i) hα (E.scale_pos i)
    grind => ring
  grind

private theorem sensitivity_nonneg (E : Elastic G m α ρ) (i : Cells n) (y : Displ m) :
    0 ≤ E.sensitivity i y :=
  BoundsScalar.square_div_nonneg _ _ (E.scale_pos i)

private def adjustResidual (E : Elastic G m α ρ) (s : Pattern n) (r : Displ m) : Displ m :=
  vadd (synth E s (fun i => -(dot E.metric (E.mode i) r / E.scale i))) r

/-- Subtracting the full-cell response with coefficients divided by the modal scales
preserves the response of every mode orthogonal to the selected modes. The residual
energy comparison also holds when the leverage is zero. -/
private theorem residual_norm (E : Elastic G m α ρ) {s : Pattern n} (hs : G.Independent s)
    (r : Displ m) :
    normSq E.metric (adjustResidual E s r) =
      normSq E.metric r - (2 - α) * E.lossEnergy s.loss r := by
  rw [adjustResidual, norm_synth_add E hs, binary_loss, ← selected_mul]
  have hsum :
      selected s (fun i =>
        2 * (-(dot E.metric (E.mode i) r / E.scale i)) * dot E.metric (E.mode i) r +
          (-(dot E.metric (E.mode i) r / E.scale i)) *
            ((-(dot E.metric (E.mode i) r / E.scale i)) * (α * E.scale i))) =
      selected s (fun i => (α - 2) * E.sensitivity i r) := by
    apply selected_congr s
    intro i _
    have hscale : E.scale i ≠ 0 := Rat.ne_of_gt (E.scale_pos i)
    unfold Elastic.sensitivity
    grind => ring
  rw [hsum, selected_mul, selected_mul]
  grind

private theorem adjusted_norm_le (E : Elastic G m α ρ) (hα : α < 1)
    {s : Pattern n} (hs : G.Independent s) (r : Displ m) :
    normSq E.metric r - E.lossEnergy s.loss r ≥
      normSq E.metric (adjustResidual E s r) := by
  rw [residual_norm E hs r]
  have hnonneg : 0 ≤ E.lossEnergy s.loss r := by
    rw [binary_loss]
    change 0 ≤ total (fun i => if s i then E.sensitivity i r else 0)
    calc
      0 = total (fun _ : Cells n => 0) := total_zero.symm
      _ ≤ _ := total_le fun i => by cases s i <;> simp [sensitivity_nonneg]
  have hprod : 0 ≤ (1 - α) * E.lossEnergy s.loss r :=
    Rat.mul_nonneg (by grind) hnonneg
  grind

/-- Independent binary loss has an attained trial maximum for every load. -/
theorem binary_exact (E : Elastic G m α ρ) (hα : α < 1) (f : Displ m)
    {s : Pattern n} (hs : G.Independent s) :
    (∀ y, E.trial f s.loss y ≤
      normSq E.metric f + total (fun i => s.loss i * E.sensitivity i f) / (1 - α)) ∧
    ∃ y, E.trial f s.loss y =
      normSq E.metric f + total (fun i => s.loss i * E.sensitivity i f) / (1 - α) := by
  change (∀ y, E.trial f s.loss y ≤ normSq E.metric f + E.lossEnergy s.loss f / (1 - α)) ∧
    ∃ y, E.trial f s.loss y = normSq E.metric f + E.lossEnergy s.loss f / (1 - α)
  constructor
  · intro y
    let r := vsub y (fullCenter E s f)
    have hy : vadd (fullCenter E s f) r = y := by
      funext j
      simp only [r, vadd, vsub]
      grind
    rw [← hy, binary_at_offset E hα hs]
    have hb := adjusted_norm_le E hα hs r
    have hn := norm_nonneg E.metric (adjustResidual E s r) E.metric_nonneg
    grind
  · let r : Displ m := fun _ => 0
    refine ⟨fullCenter E s f, ?_⟩
    have hz : vadd (fullCenter E s f) r = fullCenter E s f := by
      funext j
      exact Rat.add_zero _
    rw [← hz, binary_at_offset E hα hs]
    have hdot (u : Displ m) : dot E.metric u r = 0 := by
      simpa [dot, r, Rat.mul_zero] using (total_zero (n := m))
    have hn : normSq E.metric r = 0 := hdot r
    have he : E.lossEnergy s.loss r = 0 := by
      simpa [Elastic.lossEnergy, Elastic.sensitivity, hdot, Rat.zero_mul, Rat.div_def, Rat.mul_zero] using (total_zero (n := n))
    grind


/-- A feasible half-integral loss has separate trial bounds for full and half cells. -/
theorem half_bound (E : Elastic G m α ρ) (hα : α < 1) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (f : Displ m) {x : Loss n} (hx : G.Feasible x)
    (hh : ∀ i, x i = 0 ∨ x i = 1 / 2 ∨ x i = 1) (y : Displ m) :
    E.trial f x y ≤ normSq E.metric f +
      total (fun i => if x i = 1 then E.sensitivity i f else 0) / (1 - α) +
      total (fun i => if x i = 1 / 2 then E.sensitivity i f else 0) / (2 - ρ) := by
  let s : Pattern n := fun i => decide (x i = 1)
  let t : Pattern n := fun i => decide (x i = 1 / 2)
  have hs : G.Independent s := by
    intro i j hadj hi hj
    have hi' : x i = 1 := of_decide_eq_true hi
    have hj' : x j = 1 := of_decide_eq_true hj
    have h := hx.2 i j hadj
    grind
  have horth (i : Cells n) (hi : t i = true) (c : Cells n → Rat) :
      dot E.metric (E.mode i) (synth E s c) = 0 := by
    have hi' : x i = 1 / 2 := of_decide_eq_true hi
    have hnot : s i = false := by
      simp [s, hi']
      grind
    have hnonadj (j : Cells n) (hj : s j = true) (_ : j ≠ i) : G.adj j i = false := by
      have hj' : x j = 1 := of_decide_eq_true hj
      cases hadj : G.adj j i with
      | false => rfl
      | true =>
        have h := hx.2 j i hadj
        grind
    simp only [synth_response E s c i hnonadj, hnot, Bool.false_eq_true, ite_false]
  have hloss :
      E.lossEnergy x y = E.lossEnergy s.loss y + selected t (fun i => E.sensitivity i y) / 2 := by
    rw [binary_loss, ← selected_div]
    unfold Elastic.lossEnergy selected
    rw [← total_add]
    apply total_congr
    intro i
    rcases hh i with hi | hi | hi <;>
      simp [s, t, hi, Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.div_def] <;>
      grind
  let r := vsub y (fullCenter E s f)
  let q := adjustResidual E s r
  have hy : vadd (fullCenter E s f) r = y := by
    funext j
    simp only [r, vadd, vsub]
    grind
  have hmode (i : Cells n) (hi : t i = true) :
      dot E.metric (E.mode i) y = dot E.metric (E.mode i) f + dot E.metric (E.mode i) q := by
    dsimp only [q, adjustResidual]
    rw [← hy, fullCenter, dot_add, dot_add, dot_add, horth i hi, horth i hi]
    grind
  have hreserve :
      selected t (fun i => E.sensitivity i q) ≤ ρ * normSq E.metric q :=
    Rat.le_trans (selected_le_total t _ (fun i => sensitivity_nonneg E i q)) (E.reserve q)
  have hweighted : selected t (fun i => E.sensitivity i q) / ρ ≤ normSq E.metric q := by
    have hρ₀ : ρ ≠ 0 := Rat.ne_of_gt hρ
    apply Rat.le_of_mul_le_mul_right _ hρ
    rw [Rat.div_mul_cancel hρ₀, Rat.mul_comm (normSq E.metric q) ρ]
    exact hreserve
  have hhalf : selected t (fun i => E.sensitivity i y) / 2 -
      selected t (fun i => E.sensitivity i q) / ρ ≤
        selected t (fun i => E.sensitivity i f) / (2 - ρ) := by
    rw [← selected_div, ← selected_div, ← selected_div, ← selected_sub]
    apply selected_le t
    intro i hi
    simp only [Elastic.sensitivity, hmode i hi]
    exact BoundsScalar.half_square ρ (dot E.metric (E.mode i) f)
      (dot E.metric (E.mode i) q) (E.scale i) hρ hρ' (E.scale_pos i)
  have hsplit : E.trial f x y = E.trial f s.loss y + selected t (fun i => E.sensitivity i y) / 2 := by
    rw [Elastic.trial, hloss, Elastic.trial]
    grind
  have hbinary := binary_at_offset E hα hs f r
  rw [hy] at hbinary
  have hq : normSq E.metric q ≤ normSq E.metric r - E.lossEnergy s.loss r :=
    adjusted_norm_le E hα hs r
  have hfull : E.lossEnergy s.loss f =
      total (fun i => if x i = 1 then E.sensitivity i f else 0) := by
    rw [binary_loss]
    unfold selected
    exact total_congr fun i => by simp [s]
  have hhalfTotal : selected t (fun i => E.sensitivity i f) =
      total (fun i => if x i = 1 / 2 then E.sensitivity i f else 0) := by
    unfold selected
    exact total_congr fun i => by simp [t]
  rw [hsplit, hbinary, ← hfull, ← hhalfTotal]
  grind

end LeanProofs.GaugePhase
