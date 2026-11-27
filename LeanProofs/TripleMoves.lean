namespace LeanProofs.TripleMoves

/-- The sum of each entry times its zero-based position. -/
def moment : List Int → Int
  | [] => 0
  | _ :: xs => moment xs + xs.sum

inductive Move : List Int → List Int → Prop where
  | head (a b c t : Int) (xs : List Int) :
      Move (a :: b :: c :: xs) ((a + t) :: (b - 2 * t) :: (c + t) :: xs)
  | under (a : Int) : Move xs ys → Move (a :: xs) (a :: ys)

inductive Reachable : List Int → List Int → Prop where
  | refl (xs : List Int) : Reachable xs xs
  | step : Move xs ys → Reachable ys zs → Reachable xs zs

private theorem Reachable.under (a : Int) (h : Reachable xs ys) :
    Reachable (a :: xs) (a :: ys) := by
  induction h with
  | refl => exact .refl _
  | step hmove _ ih => exact .step (.under a hmove) ih

private theorem move_preserves (h : Move xs ys) :
    xs.length = ys.length ∧ xs.sum = ys.sum ∧ moment xs = moment ys := by
  induction h with
  | head =>
    simp only [List.length_cons, List.sum_cons, moment, true_and]
    constructor <;> omega
  | under _ _ ih =>
    obtain ⟨hl, hs, hm⟩ := ih
    simp [moment, hl, hs, hm]

private theorem reachable_preserves (h : Reachable xs ys) :
    xs.length = ys.length ∧ xs.sum = ys.sum ∧ moment xs = moment ys := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step hmove _ ih =>
    obtain ⟨hl, hs, hm⟩ := move_preserves hmove
    exact ⟨hl.trans ih.1, hs.trans ih.2.1, hm.trans ih.2.2⟩

private theorem reachable_of_equal (xs ys : List Int)
    (hl : xs.length = ys.length) (hs : xs.sum = ys.sum) (hm : moment xs = moment ys) :
    Reachable xs ys := by
  match xs, ys with
  | [], [] => exact .refl _
  | [a], [d] =>
    simp at hs
    subst d
    exact .refl _
  | [a, b], [d, e] =>
    simp [moment] at hs hm
    subst e
    have : a = d := by omega
    subst d
    exact .refl _
  | a :: b :: c :: xs, d :: e :: f :: ys =>
    let t := d - a
    have head_eq : a + t = d := by dsimp [t]; omega
    have hmove : Move (a :: b :: c :: xs) (d :: (b - 2 * t) :: (c + t) :: xs) := by
      rw [← head_eq]
      exact .head a b c t xs
    obtain ⟨hl', hs', hm'⟩ := move_preserves hmove
    have tail_length : ((b - 2 * t) :: (c + t) :: xs).length = (e :: f :: ys).length := by
      simpa using hl'.symm.trans hl
    have tail_sum : ((b - 2 * t) :: (c + t) :: xs).sum = (e :: f :: ys).sum :=
      Int.add_left_cancel (hs'.symm.trans hs)
    have tail_moment : moment ((b - 2 * t) :: (c + t) :: xs) = moment (e :: f :: ys) := by
      have h := hm'.symm.trans hm
      change moment ((b - 2 * t) :: (c + t) :: xs) + ((b - 2 * t) :: (c + t) :: xs).sum =
        moment (e :: f :: ys) + (e :: f :: ys).sum at h
      omega
    exact .step hmove (.under d (reachable_of_equal _ _ tail_length tail_sum tail_moment))
  | [], _ :: _ | _ :: _, []
  | [_], _ :: _ :: _ | _ :: _ :: _, [_]
  | [_, _], _ :: _ :: _ :: _ | _ :: _ :: _ :: _, [_, _] => simp at hl
termination_by xs.length

/-- Length, sum, and first moment completely classify reachability by triple moves. -/
theorem reachable_iff (xs ys : List Int) :
    Reachable xs ys ↔ xs.length = ys.length ∧ xs.sum = ys.sum ∧ moment xs = moment ys :=
  ⟨reachable_preserves, fun ⟨hl, hs, hm⟩ => reachable_of_equal xs ys hl hs hm⟩

/-- A nonzero transfer between neighbors preserves length and sum, but is not reachable. -/
theorem adjacent_transfer_counterexample (pre post : List Int) (a b t : Int) (ht : t ≠ 0) :
    let xs := pre ++ a :: b :: post
    let ys := pre ++ (a - t) :: (b + t) :: post
    xs.length = ys.length ∧ xs.sum = ys.sum ∧ ¬ Reachable xs ys := by
  have invariants :
      let xs := pre ++ a :: b :: post
      let ys := pre ++ (a - t) :: (b + t) :: post
      xs.length = ys.length ∧ xs.sum = ys.sum ∧ moment ys = moment xs + t := by
    induction pre with
    | nil =>
      simp only [List.nil_append, List.length_cons, List.sum_cons, moment, true_and]
      constructor <;> omega
    | cons c pre ih =>
      obtain ⟨hl, hs, hm⟩ := ih
      simp only [List.cons_append, List.length_cons, List.sum_cons, moment]
      exact ⟨congrArg Nat.succ hl, congrArg (c + ·) hs, by omega⟩
  obtain ⟨hl, hs, hm⟩ := invariants
  refine ⟨hl, hs, ?_⟩
  intro h
  have hmoment := ((reachable_iff _ _).mp h).2.2
  exact ht (by omega)

end LeanProofs.TripleMoves
