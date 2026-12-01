import LeanProofs.Research.GaugePhase.ColorMatrix
import LeanProofs.Research.GaugePhase.ColorThinning

namespace LeanProofs.GaugePhase

private def patterns : (n : Nat) → List (Pattern n)
  | 0 => [Fin.elim0]
  | n + 1 => [false, true].flatMap fun b =>
      (patterns n).map fun s => Fin.cases (motive := fun _ => Bool) b s

private theorem mem_patterns (s : Pattern n) : s ∈ patterns n := by
  induction n with
  | zero =>
    have he : s = Fin.elim0 := funext fun i => i.elim0
    simp [patterns, he]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨s 0, by cases s 0 <;> simp, List.mem_map.mpr ?_⟩
    refine ⟨fun i => s i.succ, ih _, funext ?_⟩
    exact Fin.cases rfl (fun _ => rfl)

private def independentPatterns (G : Graph n) : List (Pattern n) :=
  (patterns n).filter fun s => decide (∀ i j, G.adj i j = true → s i = true → s j = true → False)

private theorem mem_independentPatterns (G : Graph n) (s : Pattern n) :
    s ∈ independentPatterns G ↔ G.Independent s := by
  simp [independentPatterns, mem_patterns, Graph.Independent]

private theorem empty_independent (G : Graph n) : G.Independent (fun _ => false) := by
  intro _ _ _ h
  cases h

private theorem empty_weight (w : Cells n → Rat) : weight w (fun _ => false) = 0 := by
  simpa only [weight, Pattern.loss, Bool.false_eq_true, ↓reduceIte, Rat.zero_mul] using GameSum.zero n

/-- Every nonempty finite graph admits matching rational coloring and weight witnesses. -/
theorem fractional_coloring_duality (G : Graph n) (hn : 0 < n) :
    ∃ p, Nonempty (ColoringWitness G p) ∧ Nonempty (WeightWitness G p) := by
  let rows := independentPatterns G
  have he : (fun _ => false) ∈ rows := (mem_independentPatterns G _).mpr (empty_independent G)
  have hm : 0 < rows.length := List.length_pos_iff.mpr (List.ne_nil_of_mem he)
  let s (k : Fin rows.length) := rows[k]
  obtain ⟨p, x, y, hx, hmass, hlower, hy, htotal, hbound⟩ :=
    rational_minimax hm hn (fun k j => (s k).loss j)
  have hb (t : Pattern n) (ht : G.Independent t) : weight y t ≤ p := by
    obtain ⟨k, hk, h⟩ := List.mem_iff_getElem.mp ((mem_independentPatterns G t).mpr ht)
    exact h ▸ hbound ⟨k, hk⟩
  have hp : 0 ≤ p := empty_weight y ▸ hb _ (empty_independent G)
  let μ : Lottery n := (List.finRange rows.length).map fun k => (s k, x k)
  refine ⟨p, coloringWitness_of_marginal_ge (μ := μ) ?_ ?_ hp ?_, ⟨⟨y, hy, htotal, hb⟩⟩⟩
  · intro e he
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
    exact ⟨(mem_independentPatterns G _).mp (List.getElem_mem k.isLt), hx k⟩
  · simpa only [Lottery.mass, μ, sum, total, List.map_map, Function.comp_def] using hmass
  · intro j
    simpa only [Lottery.marginal, μ, sum, total, List.map_map, Function.comp_def] using hlower j

end LeanProofs.GaugePhase
