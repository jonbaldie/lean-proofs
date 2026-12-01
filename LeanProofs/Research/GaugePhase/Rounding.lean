import LeanProofs.Research.GaugePhase.Balance
import LeanProofs.Research.GaugePhase.Half
import LeanProofs.Research.GaugePhase.Model

namespace LeanProofs.GaugePhase

def ones (x : Loss n) : Pattern n := fun i => decide (x i = 1)

def halves (x : Loss n) : Pattern n := fun i => decide (x i = 1/2)

def rounded (x : Loss n) (s : Pattern n) : Pattern n := fun i => ones x i || (halves x i && s i)

theorem Pattern.feasible_of_independent {G : Graph n} {s : Pattern n} (hs : G.Independent s) :
    G.Feasible s.loss := by
  constructor
  · intro i
    cases h : s i <;> simp [Pattern.loss, h] <;> grind
  · intro i j h
    cases hi : s i <;> cases hj : s j <;>
      simp only [Pattern.loss, hi, hj, Bool.false_eq_true, ↓reduceIte]
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (hs i j h hi hj)

theorem rounded_independent {G : Graph n} {x : Loss n} (hx : G.Feasible x)
    {s : Pattern n} (hs : G.Independent s) : G.Independent (rounded x s) := by
  intro i j hij hi hj
  have h := hx.2 i j hij
  simp only [rounded, Bool.or_eq_true, Bool.and_eq_true, ones, halves, decide_eq_true_eq] at hi hj
  rcases hi with hi | ⟨hi, hi'⟩ <;> rcases hj with hj | ⟨hj, hj'⟩
  · grind
  · rw [hi,hj] at h
    exact (by decide +kernel : ¬ (1 : Rat) + 1/2 ≤ 1) h
  · rw [hi,hj] at h
    exact (by decide +kernel : ¬ (1/2 : Rat) + 1 ≤ 1) h
  · exact hs i j hij hi' hj'

theorem rounded_weight (x : Loss n) (s : Pattern n) (a : Cells n → Rat) :
    weight a (rounded x s) = weight a (ones x) +
      weight (fun i => (halves x).loss i * a i) s := by
  unfold weight
  rw [← total_add]
  apply total_congr
  intro i
  by_cases h1 : x i = 1 <;> by_cases hh : x i = 1/2 <;> cases hi : s i <;>
    simp [rounded, ones, halves, Pattern.loss, h1, hh, hi] <;> grind

/-- The same fractional coloring lottery works for every choice of sensitivities. -/
theorem rounding_gain {G : Graph n} {p : Rat} (C : ColoringWitness G p)
    {x : Loss n} (hx : G.Feasible x) (a : Cells n → Rat) :
    ∃ s, G.Independent s ∧ weight a (ones x) + p * weight a (halves x) ≤ weight a s := by
  let b : Cells n → Rat := fun i => (halves x).loss i * a i
  have hne : C.lottery ≠ [] := by
    intro he
    have hn := C.mass
    rw [Lottery.mass, he, sum_nil] at hn
    grind
  let e := C.lottery.maxOn (fun z => weight b z.1) hne
  have he : e ∈ C.lottery := List.maxOn_mem
  have hm (a' : Pattern n × Rat) (ha' : a' ∈ C.lottery) : weight b a'.1 ≤ weight b e.1 :=
    List.le_apply_maxOn_of_mem (f := fun z : Pattern n × Rat => weight b z.1) ha'
  refine ⟨rounded x e.1, rounded_independent hx (C.valid e he).1, ?_⟩
  rw [rounded_weight]
  have hw : p * total b ≤ weight b e.1 := by
    rw [← C.expect_weight b]
    calc
      _ ≤ sum C.lottery (fun z => z.2 * weight b e.1) :=
        sum_le_sum (fun z hz => Rat.mul_le_mul_of_nonneg_left (hm z hz) (C.valid z hz).2)
      _ = _ := by rw [sum_right_scale, ← Lottery.mass, C.mass, Rat.one_mul]
  change p * weight a (halves x) ≤ weight b e.1 at hw
  change weight a (ones x) + p * weight a (halves x) ≤ weight a (ones x) + weight b e.1
  grind

theorem Elastic.trial_affine {G : Graph n} (E : Elastic G m α ρ) (f y : Displ m)
    (x v : Loss n) (t : Rat) :
    E.trial f (LaminatedGauge.move x v t) y = E.trial f x y + t * E.lossEnergy v y := by
  unfold Elastic.trial Elastic.lossEnergy
  have h : total (fun i => LaminatedGauge.move x v t i * E.sensitivity i y) =
      total (fun i => x i * E.sensitivity i y) + t * total (fun i => v i * E.sensitivity i y) := by
    rw [← total_scale, ← total_add]
    apply total_congr
    intro i
    simp only [LaminatedGauge.move]
    grind
  rw [h]
  grind

theorem Elastic.trial_dominated_at_half {G : Graph n} (E : Elastic G m α ρ) (f y : Displ m)
    {x : Loss n} (hx : G.Feasible x) :
    ∃ z, G.Feasible z ∧ HalfIntegral z ∧ E.trial f x y ≤ E.trial f z y :=
  affine_dominates_half G (fun z => E.trial f z y) (fun v => E.lossEnergy v y)
    (E.trial_affine f y) hx

end LeanProofs.GaugePhase
