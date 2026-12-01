import LeanProofs.Research.GaugePhase.ConstructionIncidence
import LeanProofs.Research.GaugePhase.ConstructionReserve

namespace LeanProofs.GaugePhase

open Construction

private theorem dot_scale_right (D u v : Displ m) (c : Rat) :
    dot D u (vmul c v) = c * dot D u v := by
  unfold dot vmul
  rw [← total_mul]
  apply congrArg total
  funext k
  grind only

private theorem norm_scale (D v : Displ m) (c : Rat) :
    normSq D (vmul c v) = (c*c) * normSq D v := by
  unfold normSq dot vmul
  rw [← total_mul]
  apply congrArg total
  funext k
  grind only

private theorem half_attained {G : Graph n} (w : WeightWitness G p)
    (E : Elastic G m α ρ) (f : Displ m) (hr : ρ < 1)
    (hf : normSq E.metric f = ρ)
    (hs : ∀ i, E.sensitivity i f = ρ*ρ*w.weights i) :
    ∃ y, E.trial f (fun _ => 1/2) y = normSq E.metric f + ρ*ρ/(2-ρ) := by
  let c := 2 / (2-ρ)
  refine ⟨vmul c f, ?_⟩
  have hg (i : Fin n) : E.sensitivity i (vmul c f) = (c*c)*(ρ*ρ*w.weights i) := by
    rw [← hs i]
    simp only [Elastic.sensitivity, dot_scale_right, Rat.div_def]
    grind only
  have hl : E.lossEnergy (fun _ => 1/2) (vmul c f) = (1/2)*(c*c)*(ρ*ρ) := by
    unfold Elastic.lossEnergy
    calc
      _ = total (fun i => ((1/2)*(c*c)*(ρ*ρ))*w.weights i) := by
        apply congrArg total
        funext i
        rw [hg]
        grind only
      _ = _ := by rw [total_mul, w.mass, Rat.mul_one]
  rw [Elastic.trial, dot_scale_right, norm_scale, hl]
  change 2 * (c * normSq E.metric f) - (c*c)*normSq E.metric f + _ = _
  rw [hf]
  have hne : 2-ρ ≠ 0 := by grind
  have hc : c*(2-ρ) = 2 := Rat.div_mul_cancel hne
  have hinv := Rat.mul_inv_cancel (2-ρ) hne
  grind only [Rat.div_def]

/-- A balanced edge flow realizes both the prescribed binary sensitivities and the
exact all-half gain on a single rational graph-local elastic layout. Each orientation
receives half the shared edge mass. A vertex of weight zero has its own private
channel of mass `α` and scale one, so its mode retains leverage under zero load. -/
theorem sharp_geometry_of_flow {G : Graph n} {p α ρ : Rat}
    (w : WeightWitness G p) (t : Fin n → Fin n → Rat)
    (ht : ∀ i j, 0 ≤ t i j) (hsymm : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 0) (hsupp : ∀ i j, G.adj i j = false → t i j = 0)
    (hdeg : ∀ i, total (t i) = w.weights i)
    (hα : 0 < α) (hαρ : α ≤ ρ) (hρα : ρ ≤ 2*α) (hr : ρ < 1) :
    ∃ m, ∃ E : Elastic G m α ρ, ∃ f : Displ m,
      normSq E.metric f = ρ ∧
      (∀ s : Pattern n, total (fun i => s.loss i * E.sensitivity i f) =
        ρ*ρ * weight w.weights s) ∧
      (∃ y, E.trial f (fun _ => 1/2) y = normSq E.metric f + ρ*ρ/(2-ρ)) := by
  let b := (ρ-α)/2
  let B (i j : Fin n) := b * t i j
  let A (i : Fin n) := if w.weights i = 0 then α else (2*α-ρ)*w.weights i
  let d (i : Fin n) := if w.weights i = 0 then 1 else w.weights i
  have hBrow (i) : total (B i) = b * w.weights i := by
    change total (fun j => b * t i j) = _
    rw [total_mul, hdeg]
  have hb : 0 ≤ b := by dsimp [b]; grind only [Rat.div_def]
  have hA (i) : 0 ≤ A i := by
    unfold A
    split
    · exact Rat.le_of_lt hα
    · exact Rat.mul_nonneg (by grind) (w.nonnegative i)
  have hB (i j) : 0 ≤ B i j := Rat.mul_nonneg hb (ht i j)
  have hS (i j) : B i j = B j i := by simp only [B, hsymm i j]
  have hD (i) : B i i = 0 := by simp only [B, hdiag, Rat.mul_zero]
  have hd (i) : 0 < d i := by
    unfold d
    split
    · decide
    · have := w.nonnegative i; grind
  have hlev (i) : A i + 2 * total (B i) = α * d i := by
    rw [hBrow]
    by_cases h : w.weights i = 0 <;> simp only [A, d, h, ite_true, ite_false, b] <;>
      grind only [Rat.div_def]
  have hbudget (i) : A i + 4 * total (B i) ≤ ρ * d i := by
    rw [hBrow]
    by_cases h : w.weights i = 0 <;> simp only [A, d, h, ite_true, ite_false, b] <;>
      grind only [Rat.div_def]
  let E : Elastic G (dim n) α ρ := {
    metric := metric A B
    metric_nonneg := by
      apply coord_cases
      · intro i; simpa only [metric, pack_private] using hA i
      · intro i j; simpa only [metric, pack_edge] using hB i j
    mode := mode
    scale := d
    scale_pos := hd
    leverage := fun i => (norm_mode A B hS hD i).trans (hlev i)
    orthogonal := by
      intro i j hij h
      have hz : B i j = 0 := by simp only [B, hsupp i j h, Rat.mul_zero]
      exact orthogonal_mode A B i j hij hz ((hS j i).trans hz)
    reserve := by
      intro q
      simp only [dot_mode, norm_coords]
      exact reserve_bound A B d ρ hA hB hS hd (by grind) hbudget _ _
  }
  let u (i : Fin n) : Rat := if w.weights i = 0 then 0 else 1
  let f : Displ (dim n) := pack u (fun _ _ => 2)
  have hpriv (i) : A i * u i = (2*α-ρ)*w.weights i := by
    by_cases h : w.weights i = 0 <;> simp only [A, u, h, ite_true, ite_false] <;> grind only
  have hprivSq (i) : A i * u i * u i = (2*α-ρ)*w.weights i := by
    rw [hpriv]
    by_cases h : w.weights i = 0 <;> simp only [u, h, ite_true, ite_false] <;> grind only
  have hedge (i) (c : Rat) : total (fun j => B i j * c) = c * (b * w.weights i) := by
    simpa only [Rat.mul_comm c (B i _), hBrow] using total_mul c (B i)
  have hload (i) : dot E.metric (E.mode i) f = ρ * w.weights i := by
    change dot (metric A B) (mode i) (pack u (fun _ _ => 2)) = _
    rw [dot_mode]
    simp only [pack_private, pack_edge, hpriv]
    rw [show (fun j => B j i * 2) = (fun j => B i j * 2) by
      funext j; rw [hS j i], hedge]
    dsimp [b]
    grind only [Rat.div_def]
  have hs (i) : E.sensitivity i f = ρ*ρ*w.weights i := by
    unfold Elastic.sensitivity
    rw [hload]
    change _ / d i = _
    by_cases h : w.weights i = 0
    · simp only [d, h, ite_true, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
    · simp only [d, h, ite_false, Rat.div_def]
      have := Rat.mul_inv_cancel (w.weights i) h
      grind only
  have hf : normSq E.metric f = ρ := by
    change normSq (metric A B) (pack u (fun _ _ => 2)) = _
    rw [norm_pack]
    simp only [hprivSq]
    have hedgeSq (i) : total (fun j => B i j * 2 * 2) = 4*b*w.weights i := by
      calc
        _ = total (fun j => B i j * 4) := by
          apply congrArg total; funext j; grind only
        _ = _ := by rw [hedge]; grind only
    simp only [hedgeSq, total_mul, w.mass, Rat.mul_one]
    dsimp [b]
    grind only [Rat.div_def]
  refine ⟨dim n, E, f, hf, ?_, half_attained w E f hr hf hs⟩
  intro s
  unfold weight
  rw [← total_mul]
  apply congrArg total
  funext i
  rw [hs]
  grind only

end LeanProofs.GaugePhase
