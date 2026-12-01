import LeanProofs.Research.GaugePhase.Graph

namespace LeanProofs.GaugePhase

open Lean.Grind Std OrderedRing Field.IsOrdered

private def eraseCell (s : Pattern n) (i : Cells n) : Pattern n :=
  fun j => if j = i then false else s j

private theorem independent_erase {G : Graph n} {s : Pattern n} (hs : G.Independent s)
    (i : Cells n) : G.Independent (eraseCell s i) := by
  intro j k edge hj hk
  exact hs j k edge (by grind [eraseCell]) (by grind [eraseCell])

private def thinCell (i : Cells n) (keep : Rat) : Lottery n → Lottery n
  | [] => []
  | (s, a) :: rest =>
    (s, keep * a) :: (eraseCell s i, (1 - keep) * a) :: thinCell i keep rest

private abbrev Valid (G : Graph n) (μ : Lottery n) :=
  ∀ e ∈ μ, G.Independent e.1 ∧ 0 ≤ e.2

private theorem thin_valid {G : Graph n} {μ : Lottery n} (hμ : Valid G μ)
    (i : Cells n) {r : Rat} (hr : 0 ≤ r) (hr' : r ≤ 1) : Valid G (thinCell i r μ) := by
  induction μ with
  | nil => simp [thinCell, Valid]
  | cons e μ ih =>
    obtain ⟨hs, ha⟩ := hμ e (by simp)
    intro x hx
    simp only [thinCell, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨hs, mul_nonneg hr ha⟩
    · exact ⟨independent_erase hs i, mul_nonneg (by grind) ha⟩
    · exact ih (fun y hy => hμ y (by simp [hy])) x hx

private theorem thin_mass (μ : Lottery n) (i : Cells n) (r : Rat) :
    (thinCell i r μ).mass = μ.mass := by
  induction μ with
  | nil => rfl
  | cons e μ ih =>
    change r * e.2 + ((1 - r) * e.2 + (thinCell i r μ).mass) = e.2 + Lottery.mass μ
    rw [ih]
    grind

private theorem thin_marginal (μ : Lottery n) (i j : Cells n) (r : Rat) :
    (thinCell i r μ).marginal j = if j = i then r * μ.marginal j else μ.marginal j := by
  induction μ with
  | nil => simp [thinCell, Lottery.marginal, sum, Rat.mul_zero]
  | cons e μ ih =>
    change (r * e.2) * e.1.loss j + (((1 - r) * e.2) * (eraseCell e.1 i).loss j +
      (thinCell i r μ).marginal j) = if j = i then r * (e.2 * e.1.loss j + Lottery.marginal μ j)
        else e.2 * e.1.loss j + Lottery.marginal μ j
    rw [ih]
    by_cases h : j = i
    · simp [h, Pattern.loss, eraseCell, Rat.mul_zero]
      grind
    · simp [h, Pattern.loss, eraseCell]
      grind

private theorem thin_to {G : Graph n} {μ : Lottery n} (valid : Valid G μ) (i : Cells n)
    {q : Rat} (hq : 0 ≤ q) (hle : q ≤ μ.marginal i) :
    ∃ ν : Lottery n, Valid G ν ∧ ν.mass = μ.mass ∧
      ∀ j, ν.marginal j = if j = i then q else μ.marginal j := by
  by_cases he : q = μ.marginal i
  · exact ⟨μ, valid, rfl, fun j => by split <;> grind⟩
  have hpos : 0 < μ.marginal i := by grind
  let r := q / μ.marginal i
  have hmul : r * μ.marginal i = q := Rat.div_mul_cancel (Rat.ne_of_gt hpos)
  have hr : 0 ≤ r := (mul_le_mul_iff_of_pos_right hpos).mp (by simpa [hmul, Rat.zero_mul] using hq)
  have hr' : r ≤ 1 := (mul_le_mul_iff_of_pos_right hpos).mp (by simpa [hmul, Rat.one_mul] using hle)
  refine ⟨thinCell i r μ, thin_valid valid i hr hr', thin_mass μ i r, fun j => ?_⟩
  rw [thin_marginal]
  split <;> grind

private theorem thin_cells {G : Graph n} {μ : Lottery n} (valid : Valid G μ)
    (q : Loss n) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ μ.marginal i) (cells : List (Cells n)) :
    ∃ ν : Lottery n, Valid G ν ∧ ν.mass = μ.mass ∧
      ∀ j, ν.marginal j = if j ∈ cells then q j else μ.marginal j := by
  induction cells with
  | nil => exact ⟨μ, valid, rfl, by simp⟩
  | cons i cells ih =>
    obtain ⟨ν, hv, hm, hν⟩ := ih
    have hle : q i ≤ ν.marginal i := by rw [hν]; split <;> grind
    obtain ⟨ν', hv', hm', hν'⟩ := thin_to hv i (hq i).1 hle
    refine ⟨ν', hv', hm'.trans hm, fun j => ?_⟩
    rw [hν', hν]
    by_cases h : j = i <;> simp [h]

/-- Any coordinatewise smaller nonnegative marginal vector is attained at the same mass. -/
theorem Lottery.exists_of_marginal_le {G : Graph n} {μ : Lottery n}
    (valid : ∀ e ∈ μ, G.Independent e.1 ∧ 0 ≤ e.2)
    (q : Loss n) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ μ.marginal i) :
    ∃ ν : Lottery n, (∀ e ∈ ν, G.Independent e.1 ∧ 0 ≤ e.2) ∧
      ν.mass = μ.mass ∧ ∀ i, ν.marginal i = q i := by
  obtain ⟨ν, hv, hm, hν⟩ := thin_cells valid q hq (List.finRange n)
  exact ⟨ν, hv, hm, fun i => by simpa using hν i⟩

theorem coloringWitness_of_marginal_ge {G : Graph n} {μ : Lottery n} {p : Rat}
    (valid : ∀ e ∈ μ, G.Independent e.1 ∧ 0 ≤ e.2) (mass : μ.mass = 1)
    (hp : 0 ≤ p) (lower : ∀ i, p ≤ μ.marginal i) : Nonempty (ColoringWitness G p) := by
  obtain ⟨ν, hv, hm, hν⟩ := Lottery.exists_of_marginal_le valid (fun _ => p)
    (fun i => ⟨hp, lower i⟩)
  exact ⟨⟨ν, hv, hm.trans mass, hν⟩⟩

end LeanProofs.GaugePhase
