import LeanProofs.Research.MarginReversal.Deletion

namespace LeanProofs.Research.MarginReversal

inductive RemoveOne : List Nat → List Nat → Prop
  | here : RemoveOne (x :: xs) xs
  | there : RemoveOne xs ys → RemoveOne (x :: xs) (x :: ys)

namespace RemoveOne

theorem removed (h : RemoveOne xs ys) : ∃ x ∈ xs, xs.sum = x + ys.sum := by
  induction h with
  | here => exact ⟨_, by simp, rfl⟩
  | there _ ih =>
    obtain ⟨x, hx, hsum⟩ := ih
    exact ⟨x, by simp [hx], by simp only [List.sum_cons]; omega⟩

theorem retained (h : RemoveOne xs ys) (hs : xs.Pairwise (· ≥ ·)) :
    xs.tail.sum ≤ ys.sum := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    obtain ⟨v, hv, hsum⟩ := h.removed
    have hvx : v ≤ x := by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp hs).1 _ hv
    simp only [List.tail_cons]
    simp only [List.sum_cons] at hsum
    omega

end RemoveOne

/-- Allocate extras to the designated team at each position. The other team
receives no extras, and the reciprocal margin is `1 / (c + 1)`. -/
inductive SideTrials : List Nat → Nat → Prop
  | nil : SideTrials [] 0
  | cons : Rate (c + 1) x 0 → SideTrials cs s → SideTrials (c :: cs) (x + s)

theorem side_rate (c x : Nat) : Rate (c + 1) x 0 ↔ x ≤ c := by
  rw [local_rate _ _ _ (by omega)]
  simp [Local]

theorem side_rate_other (c x : Nat) : Rate (c + 1) 0 x ↔ x ≤ c := by
  rw [local_rate _ _ _ (by omega)]
  simp [Local]

theorem side_trials_iff (cs : List Nat) (r : Nat) : SideTrials cs r ↔ r ≤ cs.sum := by
  constructor
  · intro h
    induction h with
    | nil => exact Nat.le_refl _
    | cons h _ ih =>
      have := (side_rate ..).mp h
      simp only [List.sum_cons]
      omega
  · induction cs generalizing r with
    | nil => intro h; simp at h; subst r; exact .nil
    | cons c cs ih =>
      intro h
      let x := min r c
      have hx := Nat.min_le_right r c
      have hxr := Nat.min_le_left r c
      have rest : r - x ≤ cs.sum := by
        simp only [List.sum_cons] at h
        dsimp [x]
        omega
      have ht := SideTrials.cons ((side_rate c x).mpr hx) (ih (r - x) rest)
      rwa [show x + (r - x) = r by omega] at ht

def DeletionGuarantee (a b : List Nat) (r : Nat) : Prop :=
  (∀ a', RemoveOne a a' → SideTrials a' r ∧ SideTrials b r) ∧
  (∀ b', RemoveOne b b' → SideTrials a r ∧ SideTrials b' r)

private theorem trim_of_guarantee (h : DeletionGuarantee a b r)
    (hne : a ≠ [] ∨ b ≠ []) : r ≤ a.tail.sum ∧ r ≤ b.tail.sum := by
  unfold DeletionGuarantee at h
  simp only [side_trials_iff] at h
  cases a with
  | nil =>
    cases b with
    | nil => simp at hne
    | cons y ys => simpa using h.2 ys .here
  | cons x xs =>
    cases b with
    | nil => simpa using h.1 xs .here
    | cons y ys => exact ⟨(h.1 xs .here).1, (h.2 ys .here).2⟩

theorem trimFeasible_iff_delete (xs : List Nat) (r : Nat)
    (hs : xs.Pairwise (· ≥ ·)) (hne : xs ≠ []) :
    TrimFeasible xs r ↔ ∃ a b, Assignment xs a b ∧ DeletionGuarantee a b r := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    have hfull (cs : List Nat) : cs.tail.sum ≤ cs.sum := by
      cases cs <;> simp
    obtain ⟨has, hbs⟩ := hab.sublists
    refine ⟨a, b, hab, ?_⟩
    simp only [DeletionGuarantee, side_trials_iff]
    exact ⟨fun _ hd => ⟨Nat.le_trans ha (hd.retained (hs.sublist has)),
        Nat.le_trans hb (hfull b)⟩,
      fun _ hd => ⟨Nat.le_trans ha (hfull a), Nat.le_trans hb (hd.retained (hs.sublist hbs))⟩⟩
  · rintro ⟨a, b, hab, hd⟩
    have habne : a ≠ [] ∨ b ≠ [] := by
      cases hab with
      | nil => contradiction
      | left _ => exact Or.inl (by simp)
      | right _ => exact Or.inr (by simp)
    exact ⟨a, b, hab, trim_of_guarantee hd habne⟩

/-- The common total is `xs.length - 1 + r`. The saturated win counts
are `xs.length - 1` and `r` in every deletion scenario. -/
def RobustReversal (xs : List Nat) (r g : Nat) : Prop :=
  (∃ a b, Assignment xs a b ∧ DeletionGuarantee a b r) ∧ xs.length - 1 + g ≤ r

theorem robust_reversal_iff (xs : List Nat) (r g : Nat)
    (hs : xs.Pairwise (· ≥ ·)) (hne : xs ≠ []) :
    RobustReversal xs r g ↔ TrimFeasible xs r ∧ xs.length - 1 + g ≤ r := by
  unfold RobustReversal
  rw [trimFeasible_iff_delete xs r hs hne]

theorem robust_reversal_certificate (m : Nat) (xs : List Nat) (r g : Nat)
    (hs : (m :: xs).Pairwise (· ≥ ·)) :
    (RobustReversal (m :: xs) r g → 2 * r ≤ envelope 0 xs) ∧
    (xs.length + g ≤ r → 2 * r + subsetGap xs ≤ envelope 0 xs + 1 →
      RobustReversal (m :: xs) r g) := by
  have equiv := robust_reversal_iff (m :: xs) r g hs (by simp)
  obtain ⟨upper, t, ht, hlower⟩ := one_deletion_envelope m xs
  constructor
  · intro h
    exact upper r (equiv.mp h).1
  · intro hgap h
    have hrt : r ≤ t := by omega
    obtain ⟨a, b, hab, ha, hb⟩ := ht
    exact equiv.mpr ⟨⟨a, b, hab, Nat.le_trans hrt ha, Nat.le_trans hrt hb⟩, by simpa using hgap⟩

theorem descending_ten_example :
    RobustReversal [10,9,8,7,6,5,4,3,2,1] 19 10 ∧
      ∀ r g, RobustReversal [10,9,8,7,6,5,4,3,2,1] r g → r ≤ 19 := by
  have cert := robust_reversal_certificate 10 [9,8,7,6,5,4,3,2,1]
  have hs : ([10,9,8,7,6,5,4,3,2,1] : List Nat).Pairwise (· ≥ ·) := by decide
  refine ⟨(cert 19 10 hs).2 (by decide) (by decide), ?_⟩
  intro r g h
  have hu := (cert r g hs).1 h
  have hn : envelope 0 [9,8,7,6,5,4,3,2,1] = 38 := by decide
  omega

end LeanProofs.Research.MarginReversal
