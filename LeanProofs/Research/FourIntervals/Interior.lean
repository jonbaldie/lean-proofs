import LeanProofs.Research.FourIntervals.Continuity

namespace FourIntervals.Interior

open Lean.Grind Std

abbrev Point (K : Type u) := Fin 7 → K
abbrev Path (K : Type u) := K → Point K

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

def pointExcess (p : Point K) : K := excess (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)

def UnitTime (t : K) : Prop := 0 ≤ t ∧ t ≤ 1

/-- Epsilon-delta continuity on the closed unit interval in all seven coordinates. -/
def PathContinuous (p : Path K) : Prop :=
  ∀ t, UnitTime t → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ s, UnitTime s → Within δ s t → ∀ i, Within ε (p s i) (p t i)

private def smaller (x y : K) : K := if x ≤ y then x else y

/-- At endpoints the time bound vanishes. Inside it and the excess bound are positive. -/
def shift (p : Point K) (t : K) : K :=
  smaller (smaller t (1-t)) (pointExcess p * (1680 : K)⁻¹)

def inwardPath (p : Path K) (t : K) (i : Fin 7) : K := p t i + shift (p t) t

private theorem smaller_le (a b : K) : smaller a b ≤ a ∧ smaller a b ≤ b := by
  unfold smaller; split <;> grind

omit [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem smaller_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < smaller a b := by
  unfold smaller; split <;> assumption

private theorem smaller_near {e a b c d : K} (ha : Within e a c) (hb : Within e b d) :
    Within e (smaller a b) (smaller c d) := by
  rcases ha with ⟨_, _⟩; rcases hb with ⟨_, _⟩
  simp only [smaller, Within]; split <;> split <;> grind

omit [DecidableLE K] in
private theorem divisor_pos : 0 < (1680 : K) := by grind
omit [DecidableLE K] in
private theorem reciprocal_pos : 0 < (1680 : K)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr divisor_pos

omit [DecidableLE K] in
private theorem cancel (x : K) : x * (1680 : K)⁻¹ * 1680 = x := by
  rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt divisor_pos), Semiring.mul_one]

private theorem margin_near (p q : Point K) (e : K) (he : 0 ≤ e)
    (h : ∀ i, Within e (p i) (q i)) :
    Within e (pointExcess p * (1680 : K)⁻¹) (pointExcess q * (1680 : K)⁻¹) := by
  obtain ⟨h₁, h₂⟩ := excess_lipschitz p q e he h
  change pointExcess p ≤ pointExcess q + 840*e at h₁
  change pointExcess q ≤ pointExcess p + 840*e at h₂
  have hrec := Std.le_of_lt (reciprocal_pos (K := K))
  have m₁ := OrderedRing.mul_le_mul_of_nonneg_right h₁ hrec
  have m₂ := OrderedRing.mul_le_mul_of_nonneg_right h₂ hrec
  have id := cancel (840*e)
  constructor <;> grind only

omit [DecidableLE K] in
private theorem positive_half {ε : K} (hε : 0 < ε) : ∃ e : K, 0 < e ∧ e+e = ε := by
  let e := ε * (2 : K)⁻¹
  have htwo : (0 : K) < 2 := by grind
  refine ⟨e, OrderedRing.mul_pos hε (Field.IsOrdered.inv_pos_iff.mpr htwo), ?_⟩
  calc
    _ = e*2 := by grind
    _ = ε := by rw [show e = _ from rfl, Semiring.mul_assoc,
      Field.inv_mul_cancel (Preorder.ne_of_gt htwo), Semiring.mul_one]

omit [DecidableLE K] in
/-- The closed-box radius convention is equivalent to using open boxes in both spaces. -/
theorem pathContinuous_iff_open_boxes (p : Path K) :
    PathContinuous p ↔
    ∀ t, UnitTime t → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ s, UnitTime s →
      t-δ < s → s < t+δ → ∀ i, p t i - ε < p s i ∧ p s i < p t i + ε := by
  constructor
  · intro h t ht ε hε
    obtain ⟨e,he,hhalf⟩ := positive_half hε
    obtain ⟨δ,hδ,hh⟩ := h t ht e he
    refine ⟨δ,hδ,?_⟩
    intro s hs h₁ h₂ i
    obtain ⟨a,b⟩ := hh s hs (by constructor <;> grind only) i
    constructor <;> grind only
  · intro h t ht ε hε
    obtain ⟨δ,hδ,hh⟩ := h t ht ε hε
    obtain ⟨d,hd,hhalf⟩ := positive_half hδ
    refine ⟨d,hd,?_⟩
    intro s hs h' i
    obtain ⟨a,b⟩ := h'
    obtain ⟨u,v⟩ := hh s hs (by grind only) (by grind only) i
    constructor <;> grind only

private theorem shifted_continuous (p : Path K) (hc : PathContinuous p) :
    PathContinuous (inwardPath p) := by
  intro t ht ε hε
  obtain ⟨e,he,de⟩ := positive_half hε
  obtain ⟨δ, hδ, hh⟩ := hc t ht e he
  refine ⟨smaller δ e, smaller_pos hδ he, ?_⟩
  intro s hs ht'
  obtain ⟨u,v⟩ := smaller_le δ e
  obtain ⟨h₁,h₂⟩ := ht'
  have hδ' : Within δ s t := by constructor <;> grind only
  have ht₁ : Within e s t := by constructor <;> grind only
  have ht₂ : Within e (1-s) (1-t) := by constructor <;> grind only
  have hp := hh s hs hδ'
  have hF := margin_near (p s) (p t) e (Std.le_of_lt he) hp
  have hS := smaller_near (smaller_near ht₁ ht₂) hF
  change Within e (shift (p s) s) (shift (p t) t) at hS
  obtain ⟨a,b⟩ := hS
  intro i
  obtain ⟨c,d⟩ := hp i
  unfold inwardPath
  constructor <;> grind only

private theorem geometry (p : Point K) (t : K) (ht : UnitTime t) (hF : 0 < pointExcess p) :
    0 ≤ shift p t ∧ shift p t ≤ pointExcess p * (1680 : K)⁻¹ ∧
      (0 < t → t < 1 → 0 < shift p t) := by
  obtain ⟨ht₁,ht₂⟩ := ht
  have hm := OrderedRing.mul_pos hF reciprocal_pos
  refine ⟨?_, (smaller_le _ _).2, fun t₁ t₂ => smaller_pos (smaller_pos t₁ (by grind)) hm⟩
  unfold shift smaller
  split <;> split <;> grind

/-- A continuous dominant path with strictly positive endpoints has a continuous
strictly positive dominant replacement with the same endpoints. -/
theorem inward_path (p : Path K) (hc : PathContinuous p)
    (h : ∀ t, UnitTime t → (∀ i, 0 ≤ p t i) ∧ 0 < pointExcess (p t))
    (h₀ : ∀ i, 0 < p 0 i) (h₁ : ∀ i, 0 < p 1 i) :
    PathContinuous (inwardPath p) ∧ inwardPath p 0 = p 0 ∧ inwardPath p 1 = p 1 ∧
      ∀ t, UnitTime t → (∀ i, 0 < inwardPath p t i) ∧ 0 < pointExcess (inwardPath p t) := by
  have fix (t : K) (ht : UnitTime t) (hf : t = 0 ∨ t = 1) : inwardPath p t = p t := by
    have ⟨hn,_,_⟩ := geometry (p t) t ht (h t ht).2
    have ⟨hu,_⟩ := smaller_le (smaller t (1-t)) (pointExcess (p t) * (1680 : K)⁻¹)
    change shift (p t) t ≤ _ at hu
    have ⟨ha,hb⟩ := smaller_le t (1-t)
    funext i; unfold inwardPath
    rcases hf with ha | hb <;> grind only
  have f₀ := fix 0 ⟨Std.le_refl _, by grind⟩ (Or.inl rfl)
  have f₁ := fix 1 ⟨by grind, Std.le_refl _⟩ (Or.inr rfl)
  refine ⟨shifted_continuous p hc, f₀, f₁, ?_⟩
  intro t ht
  obtain ⟨hn,hF⟩ := h t ht
  obtain ⟨hs,hcap,hint⟩ := geometry (p t) t ht hF
  constructor
  · intro i
    by_cases a : t = 0
    · simpa only [a, f₀] using h₀ i
    by_cases b : t = 1
    · simpa only [b, f₁] using h₁ i
    have hh := hint (by obtain ⟨_,_⟩ := ht; grind) (by obtain ⟨_,_⟩ := ht; grind)
    have := hn i
    unfold inwardPath; grind only
  · apply positive_nearby (p t) (inwardPath p t) (shift (p t) t) hs
    · intro i; unfold inwardPath; constructor <;> grind only
    · change 840 * shift (p t) t < pointExcess (p t)
      have hm := OrderedRing.mul_pos hF reciprocal_pos
      have id := cancel (pointExcess (p t))
      grind only

end FourIntervals.Interior
