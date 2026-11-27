import Std

namespace GaussianMidpoint

def dyadic (n : Nat) : Rat := (1 / 2 : Rat) ^ n

theorem dyadic_pos (n : Nat) : 0 < dyadic n :=
  Rat.pow_pos (by grind : 0 < (1 / 2 : Rat))

theorem dyadic_add (a b : Nat) : dyadic (a+b) = dyadic a * dyadic b := by
  exact Lean.Grind.Semiring.pow_add _ _ _

theorem dyadic_antitone {a b : Nat} (h : a ≤ b) : dyadic b ≤ dyadic a := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp := dyadic_pos n
    rw [Nat.succ_eq_add_one, dyadic_add]
    have hone : dyadic 1 = 1 / 2 := by simp [dyadic]
    rw [hone]
    grind

theorem dyadic_cancel (n : Nat) : dyadic (2*n) * (4 : Rat)^n = 1 := by
  induction n with
  | zero => simp [dyadic]
  | succ n ih =>
    rw [Nat.mul_succ, dyadic_add, Rat.pow_succ]
    have ht : dyadic 2 = 1 / 4 := by unfold dyadic; grind [Rat.pow_succ]
    rw [ht]
    grind

private def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun a => (words alphabet n).map (a :: ·)

private theorem mem_words {alphabet : List α} {xs : List α}
    (h : ∀ x ∈ xs, x ∈ alphabet) : xs ∈ words alphabet xs.length := by
  induction xs with
  | nil => simp [words]
  | cons a xs ih =>
    apply List.mem_flatMap_of_mem (h a (by simp))
    exact List.mem_map.mpr ⟨xs, ih (fun x hx => h x (by simp [hx])), rfl⟩

private theorem sum_scale (xs : List α) (f : α → Rat) (a : Rat) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Rat.mul_add]

private theorem sum_words (alphabet : List α) (cost : α → Nat) (n : Nat) :
    ((words alphabet n).map (fun xs => dyadic ((xs.map cost).sum))).sum =
      ((alphabet.map (fun x => dyadic (cost x))).sum)^n := by
  induction n with
  | zero => simp [words, dyadic, Rat.add_zero]
  | succ n ih =>
    rw [words, Rat.pow_succ, ← ih]
    clear ih
    generalize words alphabet n = rest
    induction alphabet with
    | nil => simp
    | cons a alphabet ih' =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
        List.map_cons, List.sum_cons, Function.comp_def, dyadic_add] at ih' ⊢
      rw [sum_scale, ih']
      grind

private def interval : Nat → List Int
  | 0 => [0]
  | n + 1 => Int.ofNat (n+1) :: Int.negSucc n :: interval n

private theorem mem_interval (z : Int) (n : Nat) (h : z.natAbs ≤ n) : z ∈ interval n := by
  induction n with
  | zero =>
    have : z = 0 := by omega
    simp [this, interval]
  | succ n ih =>
    by_cases small : z.natAbs ≤ n
    · simp [interval, ih small]
    · have : z = Int.ofNat (n+1) ∨ z = Int.negSucc n := by
        cases z <;> simp_all <;> omega
      simpa only [interval, List.mem_cons] using this.elim Or.inl (fun h => Or.inr (Or.inl h))

private theorem sum_interval (n : Nat) :
    ((interval n).map (fun z => dyadic z.natAbs)).sum + 2 * dyadic n = 3 := by
  induction n with
  | zero => simp [interval, dyadic, Rat.add_zero]; grind
  | succ n ih =>
    simp only [interval, List.map_cons, List.sum_cons, Int.natAbs_ofNat', Int.natAbs_negSucc]
    simp only [Nat.succ_eq_add_one, dyadic_add]
    have hone : dyadic 1 = 1 / 2 := by simp [dyadic]
    rw [hone]
    grind

private theorem sum_nonneg (xs : List α) (f : α → Rat) (h : ∀ x, 0 ≤ f x) :
    0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x
    grind

private theorem sum_subset [DecidableEq α] (small big : List α) (f : α → Rat)
    (h : ∀ x, 0 ≤ f x) (hd : small.Nodup) (hs : small ⊆ big) :
    (small.map f).sum ≤ (big.map f).sum := by
  induction small generalizing big with
  | nil => exact sum_nonneg big f h
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hd
    have he : xs ⊆ big.erase x := by
      intro a ha
      apply (List.mem_erase_of_ne (by intro e; subst a; exact hx ha)).mpr
      exact hs (by simp [ha])
    have hb := (List.perm_cons_erase (hs (by simp : x ∈ x :: xs))).map f
    have heq : (big.map f).sum = ((x :: big.erase x).map f).sum :=
      hb.foldr_eq' (f := (· + ·)) (by intros; grind) 0
    have := ih (big.erase x) hd he
    simp only [List.map_cons, List.sum_cons] at heq ⊢
    grind

private theorem pow_mono_rat {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

private theorem four_pow_mul (d m : Nat) : ((4 : Rat)^d)^m = (4 : Rat)^(d*m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Rat.pow_succ, Nat.mul_succ, Lean.Grind.Semiring.pow_add, ih]

private theorem flatten_cost (xs : List (List Int)) :
    (xs.flatten.map Int.natAbs).sum = (xs.map (fun p => (p.map Int.natAbs).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatten_cons, List.map_append, List.sum_append_nat, List.map_cons, List.sum_cons, ih]

private theorem entry_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem geometric_mass_bound (rows : List (List (List Int))) (m d : Nat) (hd : rows.Nodup)
    (hm : ∀ r ∈ rows, r.length = m) (hw : ∀ r ∈ rows, ∀ p ∈ r, p.length = d) :
    (rows.map (fun r => dyadic ((r.flatten.map Int.natAbs).sum))).sum ≤ (4 : Rat)^(d*m) := by
  let coords := rows.flatten.flatten.map Int.natAbs
  let alphabet := interval coords.sum
  let points := words alphabet d
  have hs : rows ⊆ words points m := by
    intro r hr
    rw [← hm r hr]
    apply mem_words
    intro p hp
    dsimp [points]
    rw [← hw r hr p hp]
    apply mem_words
    intro z hz
    apply mem_interval
    have hz' : z ∈ rows.flatten.flatten :=
      List.mem_flatten.mpr ⟨p, List.mem_flatten.mpr ⟨r, hr, hp⟩, hz⟩
    exact entry_le_sum (List.mem_map.mpr ⟨z, hz', rfl⟩)
  simp only [flatten_cost]
  let cost (p : List Int) := (p.map Int.natAbs).sum
  let weight (r : List (List Int)) := dyadic ((r.map cost).sum)
  have hs' := sum_subset rows (words points m) weight
    (fun _ => Rat.le_of_lt (dyadic_pos _)) hd hs
  change (rows.map weight).sum ≤ _
  apply Rat.le_trans hs'
  dsimp only [weight]
  rw [sum_words, ← four_pow_mul]
  apply pow_mono_rat _ _ m
  · exact sum_nonneg _ _ (fun _ => Rat.le_of_lt (dyadic_pos _))
  · dsimp only [points, cost]
    rw [sum_words]
    apply pow_mono_rat _ _ d
    · exact sum_nonneg _ _ (fun _ => Rat.le_of_lt (dyadic_pos _))
    · have he := sum_interval coords.sum
      have hp := dyadic_pos coords.sum
      dsimp only [alphabet]
      grind

end GaussianMidpoint
