import LeanProofs.Research.GaugePhase.Sums

namespace LeanProofs.GaugePhase

def Graph.neighbors (G : Graph n) (s : Pattern n) : Pattern n :=
  fun j => decide (∃ i, s i = true ∧ G.adj i j = true)

theorem Graph.neighbors_iff {G : Graph n} {s : Pattern n} {j : Cells n} :
    G.neighbors s j = true ↔ ∃ i, s i = true ∧ G.adj i j = true := by
  simp [Graph.neighbors]

theorem ColoringWitness.expect_weight {G : Graph n} {p : Rat} (C : ColoringWitness G p)
    (a : Cells n → Rat) : sum C.lottery (fun e => e.2 * weight a e.1) = p * total a := by
  unfold weight
  calc
    _ = sum C.lottery (fun e => total fun i => (e.2 * e.1.loss i) * a i) := by
      apply sum_congr
      intro e _
      rw [← total_scale]
      apply total_congr
      intro i
      exact (Rat.mul_assoc _ _ _).symm
    _ = total (fun i => sum C.lottery fun e => (e.2 * e.1.loss i) * a i) := sum_swap _ _ _
    _ = total (fun i => p * a i) := by
      apply total_congr
      intro i
      rw [sum_right_scale, ← Lottery.marginal, C.marginal]
    _ = _ := total_scale _ _

theorem ColoringWitness.p_le_half {G : Graph n} {p : Rat} (C : ColoringWitness G p)
    (he : ∃ i j, G.adj i j = true) : p ≤ 1/2 := by
  obtain ⟨i,j,hij⟩ := he
  have h : sum C.lottery (fun e => e.2 * e.1.loss i + e.2 * e.1.loss j) ≤
      sum C.lottery Prod.snd := sum_le_sum (fun e he => by
    obtain ⟨hi,h0⟩ := C.valid e he
    cases h1 : e.1 i <;> cases h2 : e.1 j
    · simpa [Pattern.loss, h1, h2, Rat.mul_zero, Rat.add_zero] using h0
    · simp [Pattern.loss, h1, h2, Rat.mul_zero, Rat.mul_one, Rat.zero_add]
    · simp [Pattern.loss, h1, h2, Rat.mul_zero, Rat.mul_one, Rat.add_zero]
    · exact False.elim (hi i j hij h1 h2))
  rw [sum_add, ← Lottery.marginal, ← Lottery.marginal, C.marginal, C.marginal,
    ← Lottery.mass, C.mass] at h
  grind

private def switch (G : Graph n) (s t : Pattern n) : Pattern n :=
  fun i => s i || (t i && !(G.neighbors s i))

private theorem switch_independent {G : Graph n} {s t : Pattern n}
    (hs : G.Independent s) (ht : G.Independent t) : G.Independent (switch G s t) := by
  intro i j hij hi hj
  simp only [switch, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
  rcases hi with hi | ⟨hi, hi'⟩ <;> rcases hj with hj | ⟨hj, hj'⟩
  · exact hs i j hij hi hj
  · have := Graph.neighbors_iff.mpr ⟨i, hi, hij⟩
    grind
  · have := Graph.neighbors_iff.mpr ⟨j, hj, (G.symm j i).trans hij⟩
    grind
  · exact ht i j hij hi hj

private theorem switch_weight {G : Graph n} {s t : Pattern n} (hs : G.Independent s)
    (w : Cells n → Rat) : weight w (switch G s t) =
      weight w s + weight w t - weight (fun i => (s.loss i + (G.neighbors s).loss i) * w i) t := by
  unfold weight
  rw [← total_add, ← total_sub]
  apply total_congr
  intro i
  have hdis : s i = true → G.neighbors s i = true → False := by
    intro hs' hn
    obtain ⟨j,hj,hji⟩ := Graph.neighbors_iff.mp hn
    exact hs j i hji hj hs'
  cases hsi : s i <;> cases hti : t i <;> cases hni : G.neighbors s i <;>
    simp [switch, Pattern.loss, hsi, hti, hni] at * <;> grind

/-- Optimal fractional-coloring prices satisfy a stronger neighborhood inequality
than the edge-cone feasibility condition. The proof exchanges an independent set
into every member of the optimal lottery and averages the resulting losses. -/
theorem optimal_weight_neighbors {G : Graph n} {p : Rat} (C : ColoringWitness G p)
    (W : WeightWitness G p) {s : Pattern n} (hs : G.Independent s) :
    (1-p) * weight W.weights s ≤ p * weight W.weights (G.neighbors s) := by
  let a : Cells n → Rat := fun i => (s.loss i + (G.neighbors s).loss i) * W.weights i
  have he := C.expect_weight W.weights
  rw [W.mass, Rat.mul_one] at he
  have ha := C.expect_weight a
  have hd : total a = weight W.weights s + weight W.weights (G.neighbors s) := by
    unfold a weight
    rw [← total_add]
    apply total_congr
    intro i
    grind
  have h : sum C.lottery (fun e => e.2 * weight W.weights (switch G s e.1)) ≤ p := by
    calc
      _ ≤ sum C.lottery (fun e => e.2 * p) := by
        apply sum_le_sum
        intro e he
        obtain ⟨hi,h0⟩ := C.valid e he
        exact Rat.mul_le_mul_of_nonneg_left (W.bound _ (switch_independent hs hi)) h0
      _ = _ := by rw [sum_right_scale, ← Lottery.mass, C.mass, Rat.one_mul]
  have hx : sum C.lottery (fun e => e.2 * weight W.weights (switch G s e.1)) =
      weight W.weights s + p - p * (weight W.weights s + weight W.weights (G.neighbors s)) := by
    calc
      _ = sum C.lottery (fun e => e.2 * weight W.weights s + e.2 * weight W.weights e.1 -
          e.2 * weight a e.1) := by
        apply sum_congr
        intro e _
        rw [switch_weight hs]
        dsimp [a]
        grind
      _ = _ := by rw [sum_sub, sum_add, sum_right_scale, ← Lottery.mass, C.mass,
        Rat.one_mul, he, ha, hd]
  rw [hx] at h
  grind

/-- The strongest exchange inequality implies weighted Hall, including overlapping
sets, by removing the part already in its own neighborhood. -/
theorem optimal_weight_hall {G : Graph n} {p : Rat} (C : ColoringWitness G p)
    (W : WeightWitness G p) (he : ∃ i j, G.adj i j = true) (s : Pattern n) :
    weight W.weights s ≤ weight W.weights (G.neighbors s) := by
  let N := G.neighbors s
  let a : Pattern n := fun i => s i && !(N i)
  let b : Pattern n := fun i => N i && !(s i)
  have ha : G.Independent a := by
    intro i j hij hai haj
    simp only [a, Bool.and_eq_true, Bool.not_eq_true'] at hai haj
    have hn : N j = true := Graph.neighbors_iff.mpr ⟨i,hai.1,hij⟩
    grind
  have hsub (i : Cells n) (hi : G.neighbors a i = true) : b i = true := by
    obtain ⟨j,hj,hji⟩ := Graph.neighbors_iff.mp hi
    simp only [a, Bool.and_eq_true, Bool.not_eq_true'] at hj
    obtain ⟨hjs,hjn⟩ := hj
    have hiN : N i = true := Graph.neighbors_iff.mpr ⟨j,hjs,hji⟩
    have his : s i = false := by
      cases h : s i
      · rfl
      · have hjN : N j = true := Graph.neighbors_iff.mpr ⟨i,h,(G.symm i j).trans hji⟩
        simp [hjN] at hjn
    simp [b, hiN, his]
  have hb : weight W.weights (G.neighbors a) ≤ weight W.weights b := by
    apply total_le_total
    intro i
    cases h : G.neighbors a i
    · cases h' : b i <;> simp [Pattern.loss, h, h', Rat.zero_mul, Rat.one_mul, W.nonnegative]
    · simp [Pattern.loss, h, hsub i h]
  have hw : 0 ≤ weight W.weights a := by
    apply total_nonneg
    intro i
    cases h : a i <;> simp [Pattern.loss, h, Rat.zero_mul, Rat.one_mul, W.nonnegative]
  have hp := C.p_le_half he
  have hp1 : 0 < 1-p := by grind
  have hq := optimal_weight_neighbors C W ha
  have haa : weight W.weights a ≤ weight W.weights (G.neighbors a) := by
    have hn : 0 ≤ weight W.weights (G.neighbors a) := by
      apply total_nonneg
      intro i
      cases h : G.neighbors a i <;> simp [Pattern.loss, h, Rat.zero_mul, Rat.one_mul, W.nonnegative]
    apply Rat.le_of_mul_le_mul_left _ hp1
    exact Rat.le_trans hq (Rat.mul_le_mul_of_nonneg_right (show p ≤ 1-p by grind) hn)
  have hdiff : weight W.weights s - weight W.weights N =
      weight W.weights a - weight W.weights b := by
    unfold weight
    simp only [← total_sub]
    apply total_congr
    intro i
    cases h : s i <;> cases h' : N i <;> simp [a, b, Pattern.loss, h, h'] <;> grind
  have := Rat.le_trans haa hb
  grind

end LeanProofs.GaugePhase
