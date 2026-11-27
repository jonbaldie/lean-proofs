import LeanProofs.Research.ButterflyRewiring.Basic

namespace ButterflyRewiring

def LabelStep (q : Nat) (x y : List Kind) : Prop := x.Perm y ∧ removed x y ≤ q

private theorem selfCost (a : Kind) : a.cost a = 0 := by cases a <;> rfl

private theorem reverseCost (a b : Kind) : b.cost a = a.cost b := by
  cases a <;> cases b <;> rfl

private theorem smallCost (a b : Kind) : a.cost b ≤ 2 := by
  cases a <;> cases b <;> decide

private theorem removedPrefix (p x y : List Kind) :
    removed (p ++ x) (p ++ y) = removed x y := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [removed, selfCost, ih]

private theorem removedSelf (p : List Kind) : removed p p = 0 := by
  simpa [removed] using removedPrefix p [] []

private theorem permFromSwaps {q : Nat} {P : List Kind → Prop}
    (stable : ∀ {x y}, List.Perm x y → P x → P y)
    (swap : ∀ p a b s, P (p ++ a :: b :: s) →
      Path (LabelStep q) (p ++ a :: b :: s) (p ++ b :: a :: s))
    {x y : List Kind} (h : x.Perm y) (hx : P x) : Path (LabelStep q) x y := by
  suffices H : ∀ p, P (p ++ x) → Path (LabelStep q) (p ++ x) (p ++ y) by
    exact H [] hx
  clear hx
  induction h with
  | nil => exact fun p _ => .refl _
  | cons a _ ih =>
      intro p hp
      simpa using ih (p ++ [a]) (by simpa using hp)
  | swap a b s => exact fun p hp => swap p b a s hp
  | trans h₁ _ ih₁ ih₂ =>
      intro p hp
      exact (ih₁ p hp).trans (ih₂ p (stable (h₁.append_left p) hp))

private theorem swapWithin (q : Nat) (p : List Kind) (a b : Kind) (s : List Kind)
    (hc : 2 * a.cost b ≤ q) :
    Path (LabelStep q) (p ++ a :: b :: s) (p ++ b :: a :: s) := by
  refine (Path.refl _).tail ⟨(List.Perm.swap b a s).append_left p, ?_⟩
  rw [removedPrefix]
  change a.cost b + (b.cost a + removed s s) ≤ q
  rw [reverseCost a b, removedSelf]
  omega

theorem perm_four {x y : List Kind} (h : x.Perm y) : Path (LabelStep 4) x y := by
  apply permFromSwaps (P := fun _ => True) (fun _ _ => trivial) _ h trivial
  intro p a b s _
  exact swapWithin 4 p a b s (by have := smallCost a b; omega)

/-- Every disjoint pair of types in the word has an occupied intermediate type
sharing a left vertex with each. -/
def HasPivots (x : List Kind) : Prop :=
  ∀ a ∈ x, ∀ b ∈ x, 1 < a.cost b → ∃ c ∈ x, a.cost c ≤ 1 ∧ b.cost c ≤ 1

private theorem shortCost {a b : Kind} : a.cost b ≤ 1 ↔ a.opposite ≠ b := by
  cases a <;> cases b <;> decide

private theorem twiceOpposite (a : Kind) : a.opposite.opposite = a := by
  cases a <;> rfl

theorem hasPivots_of_mixed {x : List Kind} {e f : Kind} (he : e ∈ x) (hf : f ∈ x)
    (hne : e ≠ f) (hop : e.opposite ≠ f) : HasPivots x := by
  intro a _ b _ hab
  have hb : a.opposite = b := by
    by_cases h : a.opposite = b
    · exact h
    · have := shortCost.mpr h
      omega
  subst b
  by_cases hae : a = e
  · subst e
    exact ⟨f, hf, shortCost.mpr hop, shortCost.mpr (by simpa [twiceOpposite] using hne)⟩
  by_cases hbe : a.opposite = e
  · subst e
    exact ⟨f, hf, shortCost.mpr hne, shortCost.mpr hop⟩
  exact ⟨e, he, shortCost.mpr hbe, shortCost.mpr (by simpa [twiceOpposite] using hae)⟩

private def slots (p m n s : List Kind) (a b c : Kind) : List Kind :=
  p ++ a :: (m ++ b :: (n ++ c :: s))

private theorem slotsCost (p m n s : List Kind) (a b c d e f : Kind) :
    removed (slots p m n s a b c) (slots p m n s d e f) =
      a.cost d + (b.cost e + c.cost f) := by
  simp [slots, removedPrefix, removed, removedSelf]

private theorem slotsPerm (p m n s : List Kind) {a b c d e f : Kind}
    (h : [a,b,c].Perm [d,e,f]) : (slots p m n s a b c).Perm (slots p m n s d e f) := by
  apply List.perm_iff_count.mpr
  intro k
  have hh := List.perm_iff_count.mp h k
  simp only [slots, List.count_append, List.count_cons, List.count_nil] at *
  omega

private theorem swapWithPivotLast (p m n s : List Kind) (a b c : Kind)
    (ha : a.cost c ≤ 1) (hb : b.cost c ≤ 1) :
    Path (LabelStep 2) (slots p m n s a b c) (slots p m n s b a c) := by
  have ca := reverseCost a c
  have cb := reverseCost b c
  refine (((Path.refl _).tail (y := slots p m n s a b c)
    (z := slots p m n s c b a) ?_).tail (z := slots p m n s b c a) ?_).tail ?_
  all_goals
    constructor
    · apply slotsPerm
      apply List.perm_iff_count.mpr
      intro k
      simp only [List.count_cons, List.count_nil]
      omega
    · rw [slotsCost]
      simp only [selfCost]
      omega

private theorem swapWithPivotFirst (p m n s : List Kind) (a b c : Kind)
    (ha : a.cost c ≤ 1) (hb : b.cost c ≤ 1) :
    Path (LabelStep 2) (slots p m n s c a b) (slots p m n s c b a) := by
  have ca := reverseCost a c
  have cb := reverseCost b c
  refine (((Path.refl _).tail (y := slots p m n s c a b)
    (z := slots p m n s a c b) ?_).tail (z := slots p m n s a b c) ?_).tail ?_
  all_goals
    constructor
    · apply slotsPerm
      apply List.perm_iff_count.mpr
      intro k
      simp only [List.count_cons, List.count_nil]
      omega
    · rw [slotsCost]
      simp only [selfCost]
      omega

theorem perm_two {x y : List Kind} (h : x.Perm y) (hp : HasPivots x) :
    Path (LabelStep 2) x y := by
  apply permFromSwaps (P := HasPivots) _ _ h hp
  · intro x y h hx a ha b hb hab
    obtain ⟨c,hc,hac,hbc⟩ := hx a (h.mem_iff.mpr ha) b (h.mem_iff.mpr hb) hab
    exact ⟨c,h.mem_iff.mp hc,hac,hbc⟩
  · intro p a b s hp
    by_cases hab : a.cost b ≤ 1
    · exact swapWithin 2 p a b s (by omega)
    obtain ⟨c,hc,hac,hbc⟩ := hp a (by simp) b (by simp) (by omega)
    have hca : c ≠ a := by intro e; subst c; rw [reverseCost a b] at hbc; omega
    have hcb : c ≠ b := by intro e; subst c; omega
    simp only [List.mem_append, List.mem_cons, hca, hcb, false_or] at hc
    rcases hc with hp | hs
    · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hp
      simpa [slots] using swapWithPivotFirst l r [] s a b c hac hbc
    · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hs
      simpa [slots] using swapWithPivotLast p [] l r a b c hac hbc

private theorem costZero {a b : Kind} : a.cost b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem eq_of_removed_zero {x y : List Kind} (hlen : x.length = y.length)
    (h : removed x y = 0) : x = y := by
  induction x generalizing y with
  | nil => simpa using hlen.symm
  | cons a x ih =>
      cases y with
      | nil => simp at hlen
      | cons b y =>
          change a.cost b + removed x y = 0 at h
          have h₁ := costZero.mp (show a.cost b = 0 by omega)
          rw [h₁, ih (by simpa using hlen) (by omega)]

theorem eq_of_perm_removed_le_one {x y : List Kind} (hp : x.Perm y)
    (h : removed x y ≤ 1) : x = y := by
  induction x generalizing y with
  | nil => simpa using hp
  | cons a x ih =>
      cases y with
      | nil => simp at hp
      | cons b y =>
          change a.cost b + removed x y ≤ 1 at h
          by_cases hab : a = b
          · subst b
            rw [ih (List.Perm.cons_inv hp) (by omega)]
          · have hc : a.cost b ≠ 0 := fun e => hab (costZero.mp e)
            have ht := eq_of_removed_zero (by simpa using hp.length_eq) (show removed x y = 0 by omega)
            subst y
            have hh := List.perm_iff_count.mp hp a
            simp [Ne.symm hab] at hh

end ButterflyRewiring
