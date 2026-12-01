import LeanProofs.Research.MarginReversal.Proof

namespace LeanProofs.Research.MarginReversal

/-- A fixed assignment of distinct list positions, even when capacities coincide. -/
inductive Assignment : List Nat → List Nat → List Nat → Prop
  | nil : Assignment [] [] []
  | left : Assignment xs a b → Assignment (x :: xs) (x :: a) b
  | right : Assignment xs a b → Assignment (x :: xs) a (x :: b)

namespace Assignment

theorem sums (h : Assignment xs a b) : a.sum + b.sum = xs.sum := by
  induction h with
  | nil => rfl
  | left _ ih => simp only [List.sum_cons]; omega
  | right _ ih => simp only [List.sum_cons]; omega

theorem lengths (h : Assignment xs a b) : a.length + b.length = xs.length := by
  induction h with
  | nil => rfl
  | left _ ih => simp only [List.length_cons]; omega
  | right _ ih => simp only [List.length_cons]; omega

theorem swap (h : Assignment xs a b) : Assignment xs b a := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

theorem allLeft (xs : List Nat) : Assignment xs xs [] := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .left ih

theorem allRight (xs : List Nat) : Assignment xs [] xs := (allLeft xs).swap

theorem sublists (h : Assignment xs a b) : a.Sublist xs ∧ b.Sublist xs := by
  induction h with
  | nil => exact ⟨.slnil, .slnil⟩
  | left _ ih => exact ⟨.cons_cons _ ih.1, .cons _ ih.2⟩
  | right _ ih => exact ⟨.cons _ ih.1, .cons_cons _ ih.2⟩

end Assignment

/-- For descending capacities, the largest gap between consecutive subset sums. -/
def subsetGap : List Nat → Nat
  | [] => 0
  | x :: xs => max (x - xs.sum) (subsetGap xs)

private theorem roundHalf (xs : List Nat) (u : Nat) (hu : u ≤ 2 * xs.sum) :
    ∃ a b, Assignment xs a b ∧ 2 * b.sum ≤ u + subsetGap xs ∧
      u ≤ 2 * b.sum + subsetGap xs := by
  induction xs generalizing u with
  | nil => exact ⟨[], [], .nil, by simp, by simpa [subsetGap] using hu⟩
  | cons x xs ih =>
    have hg : subsetGap xs ≤ subsetGap (x :: xs) := Nat.le_max_right ..
    have hx : x - xs.sum ≤ subsetGap (x :: xs) := Nat.le_max_left ..
    simp only [List.sum_cons] at hu
    by_cases hlow : u ≤ 2 * xs.sum
    · obtain ⟨a, b, hab, hl, hh⟩ := ih u hlow
      exact ⟨x :: a, b, .left hab, by omega, by omega⟩
    by_cases hhigh : 2 * x ≤ u
    · obtain ⟨a, b, hab, hl, hh⟩ := ih (u - 2 * x) (by omega)
      exact ⟨a, x :: b, .right hab, by simp only [List.sum_cons]; omega,
        by simp only [List.sum_cons]; omega⟩
    by_cases hmid : u ≤ xs.sum + x
    · exact ⟨[x], xs, .left (Assignment.allRight xs), by omega, by omega⟩
    · exact ⟨xs, [x], .right (Assignment.allLeft xs), by simp; omega, by simp; omega⟩

/-- Twice the continuous relaxation. `before` is the retained sum of positions
already passed over for the second team's largest item. -/
def envelope : Nat → List Nat → Nat
  | _, [] => 0
  | before, x :: xs =>
    max (min (2 * xs.sum) (before + xs.sum)) (envelope (before + x) xs)

private theorem envelopeUpper (h : Assignment xs a b) (before r : Nat)
    (ha : r ≤ before + a.sum) (hb : r ≤ b.tail.sum) : 2 * r ≤ envelope before xs := by
  induction h generalizing before with
  | nil => simp at hb; simp [envelope, hb]
  | @left xs a b x h ih =>
    simp only [List.sum_cons] at ha
    exact Nat.le_trans (ih (before + x) (by omega) hb) (Nat.le_max_right ..)
  | right h ih =>
    simp only [List.tail_cons] at hb
    have he := h.sums
    apply Nat.le_trans _ (Nat.le_max_left ..)
    exact Nat.le_min.mpr ⟨by omega, by omega⟩

private theorem envelopeLower (xs : List Nat) (before : Nat) :
    ∃ a b, Assignment xs a b ∧
      envelope before xs ≤ 2 * min (before + a.sum) b.tail.sum + subsetGap xs := by
  induction xs generalizing before with
  | nil => exact ⟨[], [], .nil, by simp [envelope]⟩
  | cons x xs ih =>
    let u := min (2 * xs.sum) (before + xs.sum)
    have hg : subsetGap xs ≤ subsetGap (x :: xs) := Nat.le_max_right ..
    by_cases hmax : envelope (before + x) xs ≤ u
    · obtain ⟨a, b, hab, hl, hh⟩ := roundHalf xs u (Nat.min_le_left ..)
      have hs := hab.sums
      have hu : u ≤ before + xs.sum := Nat.min_le_right ..
      refine ⟨a, x :: b, .right hab, ?_⟩
      change max u (envelope (before + x) xs) ≤
        2 * min (before + a.sum) b.sum + subsetGap (x :: xs)
      rw [Nat.max_eq_left hmax]
      omega
    · obtain ⟨a, b, hab, h⟩ := ih (before + x)
      refine ⟨x :: a, b, .left hab, ?_⟩
      change max u (envelope (before + x) xs) ≤
        2 * min (before + (x :: a).sum) b.tail.sum + subsetGap (x :: xs)
      rw [Nat.max_eq_right (by omega : u ≤ envelope (before + x) xs)]
      simp only [List.sum_cons]
      omega

/-- On a descending list, `tail.sum` is the capacity left by the worst
single deletion on that side. The first position may be assigned to either side. -/
def TrimFeasible (xs : List Nat) (r : Nat) : Prop :=
  ∃ a b, Assignment xs a b ∧ r ≤ a.tail.sum ∧ r ≤ b.tail.sum

/-- A sharp additive certificate, in doubled units, for the guaranteed balanced
extras. For deletion semantics, see `trimFeasible_iff_delete`. -/
theorem one_deletion_envelope (m : Nat) (xs : List Nat) :
    (∀ r, TrimFeasible (m :: xs) r → 2 * r ≤ envelope 0 xs) ∧
    (∃ r, TrimFeasible (m :: xs) r ∧ envelope 0 xs ≤ 2 * r + subsetGap xs) := by
  constructor
  · rintro r ⟨a, b, hab, ha, hb⟩
    cases hab with
    | left h => exact envelopeUpper h 0 r (by simpa using ha) hb
    | right h => exact envelopeUpper h.swap 0 r (by simpa using hb) ha
  · obtain ⟨a, b, hab, h⟩ := envelopeLower xs 0
    exact ⟨min a.sum b.tail.sum,
      ⟨m :: a, b, .left hab, Nat.min_le_left .., Nat.min_le_right ..⟩, by simpa using h⟩

theorem one_deletion_envelope_sharp (d : Nat) :
    envelope 0 [d, d] = d ∧ subsetGap [d, d] = d ∧
      ∀ r, TrimFeasible [d, d, d] r → r = 0 := by
  refine ⟨by simp [envelope]; omega, by simp [subsetGap], ?_⟩
  rintro r ⟨a, b, hab, ha, hb⟩
  have hn := hab.lengths
  have hl (ys : List Nat) (hr : 0 < ys.tail.sum) : 2 ≤ ys.length := by
    cases ys with
    | nil => simp at hr
    | cons y ys =>
      cases ys with
      | nil => simp at hr
      | cons z zs => simp
  by_cases h : r = 0
  · exact h
  have := hl a (by omega)
  have := hl b (by omega)
  simp at hn
  omega

end LeanProofs.Research.MarginReversal
