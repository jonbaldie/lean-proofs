import Std

namespace PellCubic.Loss

private theorem sumNonneg (l : List Int) (nonneg : ∀ t ∈ l, 0 ≤ t) :
    0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := nonneg x (by simp)
    have hs := ih (fun t ht => nonneg t (by simp [ht]))
    simp only [List.sum_cons]
    omega

private theorem squareBudget (l : List Int) (nonneg : ∀ t ∈ l, 0 ≤ t) :
    (l.map (fun t => t^2)).sum ≤ l.sum^2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := nonneg x (by simp)
    have hn : ∀ t ∈ xs, 0 ≤ t := fun t ht => nonneg t (by simp [ht])
    have hi := ih hn
    have hm := Int.mul_nonneg hx (sumNonneg xs hn)
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem squareLeSum (l : List Int) (x : Int) (hx : x ∈ l) :
    x^2 ≤ (l.map (fun t => t^2)).sum := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    have hn : 0 ≤ (ys.map (fun t => t^2)).sum := by
      apply sumNonneg
      intro z hz
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
      exact Int.sq_nonneg t
    rcases hx with rfl | hm
    · omega
    · have := ih hm
      have := Int.sq_nonneg y
      omega

private theorem centralTerms (l : List Int) (h : Int) (range : ∀ t ∈ l, 0 ≤ t ∧ t ≤ h) :
    (l.map (fun t => t^3)).sum ≤ h^2*l.sum ∧
      ((l.map (fun t => t^3)).sum = h^2*l.sum → ∀ t ∈ l, t = 0 ∨ t = h) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxh⟩ := range x (by simp)
    have ⟨hs, eqs⟩ := ih (fun t ht => range t (by simp [ht]))
    have hm := Int.mul_nonneg (Int.mul_nonneg hx (show 0 ≤ h-x by omega))
      (show 0 ≤ h+x by omega)
    have hterm : x^3 ≤ h^2*x := by grind
    simp only [List.map_cons, List.sum_cons, List.mem_cons, Int.mul_add]
    constructor
    · omega
    · intro eq t ht
      rcases ht with htx | ht
      · subst t
        by_cases h₀ : x = 0
        · exact Or.inl h₀
        · right
          by_cases heq : x = h
          · exact heq
          · have hpos := Int.mul_pos (Int.mul_pos (show 0 < x by omega)
                (show 0 < h-x by omega)) (show 0 < h+x by omega)
            grind
      · exact eqs (by omega) t ht

/-- Equal second moments couple the two sides of the central root. -/
theorem center (p n : List Int) (h : Int) (hh : 0 < h)
    (hp : ∀ t ∈ p, 0 ≤ t) (hn : ∀ t ∈ n, 0 ≤ t)
    (budget : p.sum + n.sum = 2*h)
    (balance : (p.map (fun t => t^2)).sum = (n.map (fun t => t^2)).sum) :
    (p.map (fun t => t^3)).sum + (n.map (fun t => t^3)).sum ≤ 2*h^3 ∧
    ((p.map (fun t => t^3)).sum + (n.map (fun t => t^3)).sum = 2*h^3 →
      ∀ t ∈ p ++ n, t = 0 ∨ t = h) := by
  have squareMono (x y : Int) (hx : 0 ≤ x) (hxy : x ≤ y) : x^2 ≤ y^2 := by
    have := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
    grind
  have hb : (p.map (fun t => t^2)).sum ≤ h^2 := by
    by_cases hsmall : p.sum ≤ h
    · exact Int.le_trans (squareBudget p hp) (squareMono _ _ (sumNonneg p hp) hsmall)
    · rw [balance]
      exact Int.le_trans (squareBudget n hn) (squareMono _ _ (sumNonneg n hn) (by omega))
  have ofSquare (t : Int) (ht : t^2 ≤ h^2) : t ≤ h := by
    by_cases hsmall : t ≤ h
    · exact hsmall
    · have := Int.mul_pos (show 0 < t-h by omega) (show 0 < t+h by omega)
      grind
  have ⟨pbound, peq⟩ := centralTerms p h (fun t ht =>
    ⟨hp t ht, ofSquare t (Int.le_trans (squareLeSum p t ht) hb)⟩)
  have ⟨nbound, neq⟩ := centralTerms n h (fun t ht =>
    ⟨hn t ht, ofSquare t (Int.le_trans (squareLeSum n t ht) (balance ▸ hb))⟩)
  have hsum : h^2*p.sum + h^2*n.sum = 2*h^3 := by
    rw [← Int.mul_add, budget]
    grind
  constructor
  · omega
  · intro eq t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact peq (by omega) t ht
    · exact neq (by omega) t ht

/-- In one outer region the largest saving concentrates the whole budget in one edit. -/
theorem outer (l : List Int) (h r : Int) (hh : 0 < h) (hr : h < r)
    (nonneg : ∀ t ∈ l, 0 ≤ t) (budget : l.sum = h) :
    (l.map (fun t => 3*r*t^2-t^3)).sum ≤ 3*r*h^2-h^3 ∧
    ((l.map (fun t => 3*r*t^2-t^3)).sum = 3*r*h^2-h^3 →
      ∀ t ∈ l, t = 0 ∨ t = h) := by
  subst h
  clear hh
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := nonneg x (by simp)
    have hn : ∀ t ∈ xs, 0 ≤ t := fun t ht => nonneg t (by simp [ht])
    have hs := sumNonneg xs hn
    simp only [List.sum_cons] at hr
    have ⟨hsmall, heq⟩ := ih hn (by omega)
    have hfactor : 0 < 2*r-x-xs.sum := by omega
    have he : 0 ≤ 3*x*xs.sum*(2*r-x-xs.sum) := by
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) hs) (by omega)
    have hid : 3*r*(x+xs.sum)^2-(x+xs.sum)^3 =
        (3*r*x^2-x^3) + (3*r*xs.sum^2-xs.sum^3) + 3*x*xs.sum*(2*r-x-xs.sum) := by grind
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    constructor
    · omega
    · intro eq t ht
      have hz : x = 0 ∨ xs.sum = 0 := by
        by_cases hx' : x = 0
        · exact Or.inl hx'
        · by_cases hs' : xs.sum = 0
          · exact Or.inr hs'
          · have := Int.mul_pos (Int.mul_pos (show 0 < 3*x by omega)
                (show 0 < xs.sum by omega)) hfactor
            omega
      have hit := heq (by omega)
      rcases ht with rfl | ht
      · omega
      · have := hit t ht
        omega

end PellCubic.Loss
