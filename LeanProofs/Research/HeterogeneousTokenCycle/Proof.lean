import Lean

namespace LeanProofs.Research.HeterogeneousTokenCycle

structure State where
  first : Nat
  second : Nat
  deriving DecidableEq, Repr

inductive Step (p q : Nat) : State → State → Prop where
  | first (a b : Nat) : Step p q ⟨a + p, b⟩ ⟨a, b + 1⟩
  | second (a b : Nat) : Step p q ⟨a, b + q⟩ ⟨a + 1, b⟩

inductive Reach (p q : Nat) : State → State → Prop where
  | refl (s) : Reach p q s s
  | tail {s t u} : Reach p q s t → Step p q t u → Reach p q s u

def Stable (p q : Nat) (s : State) : Prop := s.first < p ∧ s.second < q

def weight (p : Nat) (s : State) : Nat := s.first + p * s.second

def key (p q : Nat) (s : State) : Nat :=
  if weight p s = 0 then 0 else (weight p s - 1) % (p * q - 1) + 1

theorem step_decreases {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {s t : State} (h : Step p q s t) : t.first + t.second < s.first + s.second := by
  cases h <;> simp_all <;> omega

theorem exists_terminal (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (s : State) :
    ∃ t, Reach p q s t ∧ Stable p q t := by
  have aux : ∀ n, ∀ s : State, s.first + s.second = n →
      ∃ t, Reach p q s t ∧ Stable p q t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ⟨a, b⟩ hn
      by_cases ha : a < p
      · by_cases hb : b < q
        · exact ⟨⟨a, b⟩, .refl _, ha, hb⟩
        · have hs : Step p q ⟨a, b⟩ ⟨a + 1, b - q⟩ := by
            have : b - q + q = b := Nat.sub_add_cancel (by omega)
            simpa only [this] using (Step.second (p := p) (q := q) a (b - q))
          have hd := step_decreases hp hq hs
          obtain ⟨t, ht, hst⟩ := ih ((a + 1) + (b - q)) (by simpa [hn] using hd) ⟨a + 1, b - q⟩ rfl
          have prepend : ∀ {x y z}, Step p q x y → Reach p q y z → Reach p q x z := by
            intro x y z hxy hyz
            induction hyz with
            | refl => exact .tail (.refl _) hxy
            | tail _ hstep ih => exact .tail ih hstep
          exact ⟨t, prepend hs ht, hst⟩
      · have hs : Step p q ⟨a, b⟩ ⟨a - p, b + 1⟩ := by
          have : a - p + p = a := Nat.sub_add_cancel (by omega)
          simpa only [this] using (Step.first (p := p) (q := q) (a - p) b)
        have hd := step_decreases hp hq hs
        obtain ⟨t, ht, hst⟩ := ih ((a - p) + (b + 1)) (by simpa [hn] using hd) ⟨a - p, b + 1⟩ rfl
        have prepend : ∀ {x y z}, Step p q x y → Reach p q y z → Reach p q x z := by
          intro x y z hxy hyz
          induction hyz with
          | refl => exact .tail (.refl _) hxy
          | tail _ hstep ih => exact .tail ih hstep
        exact ⟨t, prepend hs ht, hst⟩
  exact aux _ s rfl

theorem modulus_pos {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) : 0 < p * q - 1 := by
  have : 4 ≤ p * q := Nat.le_trans (by decide) (Nat.mul_le_mul hp hq)
  omega

theorem step_key {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {s t : State} (h : Step p q s t) : key p q s = key p q t := by
  have hm := modulus_pos hp hq
  cases h with
  | first a b =>
    have hw : weight p ⟨a + p, b⟩ = weight p ⟨a, b + 1⟩ := by
      simp only [weight, Nat.mul_add, Nat.mul_one]
      omega
    exact congrArg (fun w => if w = 0 then 0 else (w - 1) % (p * q - 1) + 1) hw
  | second a b =>
    change (if a + p * (b + q) = 0 then 0 else (a + p * (b + q) - 1) % (p * q - 1) + 1) =
      (if a + 1 + p * b = 0 then 0 else (a + 1 + p * b - 1) % (p * q - 1) + 1)
    have hw : a + p * (b + q) = (a + 1 + p * b) + (p * q - 1) := by
      have : 1 ≤ p * q := by omega
      simp only [Nat.mul_add]
      omega
    rw [hw]
    have ht : 0 < a + 1 + p * b := by omega
    have ht2 : a + 1 + p * b + (p * q - 1) ≠ 0 := by omega
    simp only [Nat.ne_of_gt ht, ht2, ↓reduceIte]
    have hsub : a + 1 + p * b + (p * q - 1) - 1 =
        (a + 1 + p * b - 1) + (p * q - 1) := by omega
    rw [hsub]
    simp [Nat.add_mod]

theorem reach_key {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {s t : State} (h : Reach p q s t) : key p q s = key p q t := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (step_key hp hq hs)

theorem stable_weight_bound {p q : Nat} (s : State) (h : Stable p q s) :
    weight p s ≤ p * q - 1 := by
  rcases s with ⟨a, b⟩
  simp only [Stable] at h
  simp only [weight]
  have hmul : p * (b + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem stable_key {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (s : State) (h : Stable p q s) : key p q s = weight p s := by
  have hm := modulus_pos hp hq
  have hb := stable_weight_bound s h
  unfold key
  split
  · rename_i hz
    exact hz.symm
  · rename_i hz
    have hw : 0 < weight p s := Nat.pos_of_ne_zero hz
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem weight_injective_stable {p q : Nat} (_hp : 2 ≤ p)
    {s t : State} (hs : Stable p q s) (ht : Stable p q t)
    (h : weight p s = weight p t) : s = t := by
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  simp only [Stable] at hs ht
  simp only [weight] at h
  have hb : b = d := by
    by_cases hne : b = d
    · exact hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm : p * (b + 1) ≤ p * d := Nat.mul_le_mul_left p hlt
      simp only [Nat.mul_add, Nat.mul_one] at hm
      omega
    · have hm : p * (d + 1) ≤ p * b := Nat.mul_le_mul_left p hgt
      simp only [Nat.mul_add, Nat.mul_one] at hm
      omega
  subst d
  have : a = c := by omega
  subst c
  rfl

theorem terminal_unique {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {s t u : State} (ht : Reach p q s t) (hu : Reach p q s u)
    (hst : Stable p q t) (hsu : Stable p q u) : t = u := by
  apply weight_injective_stable hp hst hsu
  rw [← stable_key hp hq t hst, ← stable_key hp hq u hsu]
  exact (reach_key hp hq ht).symm.trans (reach_key hp hq hu)

theorem classification {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (s u : State) :
    (∃ t, Reach p q s t ∧ Reach p q u t ∧ Stable p q t) ↔ key p q s = key p q u := by
  constructor
  · rintro ⟨t, hs, hu, _⟩
    exact (reach_key hp hq hs).trans (reach_key hp hq hu).symm
  · intro h
    obtain ⟨t, hs, hst⟩ := exists_terminal p q hp hq s
    obtain ⟨v, hu, hsv⟩ := exists_terminal p q hp hq u
    have he : t = v := by
      apply weight_injective_stable hp hst hsv
      rw [← stable_key hp hq t hst, ← stable_key hp hq v hsv]
      exact (reach_key hp hq hs).symm.trans (h.trans (reach_key hp hq hu))
    subst v
    exact ⟨t, hs, hu, hst⟩

theorem step_preserves_positive {p q : Nat} {s t : State} (h : Step p q s t) :
    0 < t.first + t.second := by
  cases h <;> simp <;> omega

theorem reach_preserves_positive {p q : Nat} {s t : State}
    (h : Reach p q s t) (hs : 0 < s.first + s.second) :
    0 < t.first + t.second := by
  cases h with
  | refl => exact hs
  | tail _ ht => exact step_preserves_positive ht

theorem stable_iff_no_step (p q : Nat) (s : State) :
    Stable p q s ↔ ¬ ∃ t, Step p q s t := by
  rcases s with ⟨a, b⟩
  constructor
  · intro h ⟨t, ht⟩
    cases ht <;> simp_all [Stable] <;> omega
  · intro h
    have ha : a < p := by
      by_cases hp : a < p
      · exact hp
      · have he : a - p + p = a := Nat.sub_add_cancel (by omega)
        have hs : Step p q ⟨a, b⟩ ⟨a - p, b + 1⟩ := by
          simpa only [he] using (Step.first (p := p) (q := q) (a - p) b)
        exact False.elim (h ⟨_, hs⟩)
    have hb : b < q := by
      by_cases hq : b < q
      · exact hq
      · have he : b - q + q = b := Nat.sub_add_cancel (by omega)
        have hs : Step p q ⟨a, b⟩ ⟨a + 1, b - q⟩ := by
          simpa only [he] using (Step.second (p := p) (q := q) a (b - q))
        exact False.elim (h ⟨_, hs⟩)
    exact ⟨ha, hb⟩

example : Reach 3 4 ⟨8, 3⟩ ⟨0, 2⟩ := by
  apply Reach.tail (t := ⟨3, 1⟩)
  · apply Reach.tail (t := ⟨2, 5⟩)
    · apply Reach.tail (t := ⟨5, 4⟩)
      · exact Reach.tail (.refl _) (Step.first 5 3)
      · exact Step.first 2 4
    · exact Step.second 2 1
  · exact Step.first 0 1

end LeanProofs.Research.HeterogeneousTokenCycle
