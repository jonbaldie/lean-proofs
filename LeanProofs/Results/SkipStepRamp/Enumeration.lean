import LeanProofs.Results.SkipStepRamp.Proof

namespace LeanProofs.Results.SkipStepRamp

private def near (r a b : Nat) : Prop := a ≤ b + r ∧ b ≤ a + r

private def next (a b : Nat) : List Nat :=
  let lo := max (a - 1) (b - 2)
  let hi := min (a + 1) (b + 2)
  List.range' lo (hi + 1 - lo)

private theorem mem_next {a b c : Nat} :
    c ∈ next a b ↔ near 2 b c ∧ near 1 a c := by
  simp only [next, List.mem_range'_1, near]
  omega

private def finishes (a b : Nat) : List Nat → Prop
  | [] => b = 0
  | c :: cs => near 2 b c ∧ near 1 a c ∧ finishes b c cs

private def suffixes : Nat → Nat → Nat → List (List Nat)
  | 0, _, b => if b = 0 then [[]] else []
  | n + 1, a, b => (next a b).flatMap fun c => (suffixes n b c).map (c :: ·)

private theorem mem_suffixes {n a b : Nat} {xs : List Nat} :
    xs ∈ suffixes n a b ↔ xs.length = n ∧ finishes a b xs := by
  induction n generalizing a b xs with
  | zero => cases xs <;> by_cases h : b = 0 <;> simp [suffixes, finishes, h]
  | succ n ih =>
    cases xs <;> simp [suffixes, List.mem_flatMap, finishes, mem_next, ih, and_assoc,
      and_comm]

private theorem nodup_suffixes (n a b : Nat) : (suffixes n a b).Nodup := by
  induction n generalizing a b with
  | zero => by_cases h : b = 0 <;> simp [suffixes, h]
  | succ n ih =>
    rw [suffixes, List.Nodup, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro c hc
      simpa [List.pairwise_map, List.Nodup] using ih b c
    · have h : (next a b).Nodup := List.nodup_range'
      apply h.imp
      intro c d hcd xs hx ys hy
      obtain ⟨xs', _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ys', _, rfl⟩ := List.mem_map.mp hy
      simp [hcd]

def heights (xs : List Nat) (i : Nat) : Nat := ((0 :: xs)[i]?).getD 0

private theorem finishes_indices (a b : Nat) (xs : List Nat) :
    finishes a b xs ↔
      ((b :: xs)[xs.length]?).getD 0 = 0 ∧
      (∀ i, i + 1 ≤ xs.length →
        near 2 (((b :: xs)[i]?).getD 0) (((b :: xs)[i + 1]?).getD 0)) ∧
      (∀ i, i + 1 ≤ xs.length →
        near 1 (((a :: b :: xs)[i]?).getD 0) (((b :: xs)[i + 1]?).getD 0)) := by
  induction xs generalizing a b with
  | nil => simp [finishes]
  | cons c cs ih =>
    simp only [finishes, ih, List.length_cons, List.getElem?_cons_succ]
    constructor
    · rintro ⟨hb, ha, hend, h1, h2⟩
      refine ⟨hend, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hb
        | succ i => exact h1 i (by omega)
      · intro i hi
        cases i with
        | zero => exact ha
        | succ i => exact h2 i (by omega)
    · rintro ⟨hend, h1, h2⟩
      exact ⟨h1 0 (by omega), h2 0 (by omega), hend,
        fun i hi => h1 (i + 1) (by omega), fun i hi => h2 (i + 1) (by omega)⟩

private theorem finishes_ramp (xs : List Nat) :
    finishes 1 0 xs ↔ Admissible xs.length (heights xs) := by
  rw [finishes_indices]
  simp only [Admissible, heights, List.getElem?_cons_zero, Option.getD_some, true_and]
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  constructor
  · intro h2 i hi
    exact h2 (i + 1) (by omega)
  · intro h2 i hi
    cases i with
    | zero =>
      have hb := h1 0 hi
      simp only [near, List.getElem?_cons_zero, Option.getD_some] at hb ⊢
      omega
    | succ i => exact h2 i (by omega)

def ramps (n : Nat) : List (List Nat) := suffixes n 1 0

theorem mem_ramps {n : Nat} {xs : List Nat} :
    xs ∈ ramps n ↔ xs.length = n ∧ Admissible n (heights xs) := by
  rw [ramps, mem_suffixes, finishes_ramp]
  exact and_congr_right fun h => by rw [h]

theorem nodup_ramps (n : Nat) : (ramps n).Nodup := nodup_suffixes n 1 0

theorem ramp_representation {n : Nat} {x : Nat → Nat} (hx : Admissible n x) :
    ∃ xs ∈ ramps n, ∀ i ≤ n, heights xs i = x i := by
  let xs := (List.range' 1 n).map x
  have len : xs.length = n := by simp [xs]
  have agrees : ∀ i ≤ n, heights xs i = x i := by
    intro i hi
    cases i with
    | zero => exact hx.1.symm
    | succ i =>
      have h : i < n := by omega
      simp [heights, xs, List.getElem?_range' h, Nat.add_comm]
  refine ⟨xs, mem_ramps.mpr ⟨len, ?_⟩, agrees⟩
  rcases hx with ⟨h0, hn, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [agrees 0 (by omega), h0]
  · rw [agrees n (by omega), hn]
  · intro i hi
    rw [agrees i (by omega), agrees (i + 1) hi]
    exact h1 i hi
  · intro i hi
    rw [agrees i (by omega), agrees (i + 2) hi]
    exact h2 i hi

private def landing (u : Nat → Nat) (q b c : Nat) : Nat :=
  (if b + 2 = c ∨ c + 2 = b then q else 1) * u c

def pathWeight (u : Nat → Nat) (q : Nat) (b : Nat) : List Nat → Nat
  | [] => 1
  | c :: cs => landing u q b c * pathWeight u q c cs

private def count (u : Nat → Nat) (q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, b => if b = 0 then 1 else 0
  | n + 1, a, b => ((next a b).map fun c => landing u q b c * count u q n b c).sum

private theorem weighted_append (u : Nat → Nat) (q b : Nat) (xs ys : List (List Nat)) :
    ((xs ++ ys).map (pathWeight u q b)).sum =
      (xs.map (pathWeight u q b)).sum + (ys.map (pathWeight u q b)).sum := by
  simp

private theorem weighted_prefix (u : Nat → Nat) (q b c : Nat) (ys : List (List Nat)) :
    ((ys.map (c :: ·)).map (pathWeight u q b)).sum =
      landing u q b c * (ys.map (pathWeight u q c)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, pathWeight, Nat.mul_add]
    rw [ih]

private theorem weighted_suffixes (u : Nat → Nat) (q n a b : Nat) :
    ((suffixes n a b).map (pathWeight u q b)).sum = count u q n a b := by
  induction n generalizing a b with
  | zero => by_cases h : b = 0 <;> simp [suffixes, count, pathWeight, h]
  | succ n ih =>
    rw [suffixes, count]
    generalize next a b = cs
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      rw [List.flatMap_cons, weighted_append, weighted_prefix, ih, ihcs]
      rfl

private def down (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => f h

private theorem next_a (h : Nat) : next (h + 2) h = [h + 1, h + 2] := by
  have hlo : max (h + 2 - 1) (h - 2) = h + 1 := by omega
  have hhi : min (h + 2 + 1) (h + 2) = h + 2 := by omega
  rw [next, hlo, hhi, show h + 2 + 1 - (h + 1) = 2 by omega]
  rfl

private theorem next_b (h : Nat) : next (h + 1) h = [h, h + 1, h + 2] := by
  have hlo : max (h + 1 - 1) (h - 2) = h := by omega
  have hhi : min (h + 1 + 1) (h + 2) = h + 2 := by omega
  rw [next, hlo, hhi, show h + 2 + 1 - h = 3 by omega]
  rfl

private theorem next_c (h : Nat) : next (h + 1) (h + 1) = [h, h + 1, h + 2] := by
  have hlo : max (h + 1 - 1) (h + 1 - 2) = h := by omega
  have hhi : min (h + 1 + 1) (h + 1 + 2) = h + 2 := by omega
  rw [next, hlo, hhi, show h + 2 + 1 - h = 3 by omega]
  rfl

private theorem next_d (h : Nat) : next (h + 1) (h + 2) = [h, h + 1, h + 2] := by
  have hlo : max (h + 1 - 1) (h + 2 - 2) = h := by omega
  have hhi : min (h + 1 + 1) (h + 2 + 2) = h + 2 := by omega
  rw [next, hlo, hhi, show h + 2 + 1 - h = 3 by omega]
  rfl

private theorem next_e (h : Nat) : next h (h + 2) = [h, h + 1] := by
  have hlo : max (h - 1) (h + 2 - 2) = h := by omega
  have hhi : min (h + 1) (h + 2 + 2) = h + 1 := by omega
  rw [next, hlo, hhi, show h + 1 + 1 - h = 2 by omega]
  rfl

private theorem count_a (u : Nat → Nat) (q n h : Nat) :
    count u q (n + 1) (h + 2) h =
      u (h + 1) * count u q n h (h + 1) + q * u (h + 2) * count u q n h (h + 2) := by
  have h1 : h + 1 + 2 ≠ h := by omega
  simp [count, next_a, landing, h1]

private theorem count_b (u : Nat → Nat) (q n h : Nat) :
    count u q (n + 1) (h + 1) h =
      count u q (n + 1) (h + 2) h + u h * count u q n h h := by
  simp [count, next_a, next_b, landing, Nat.add_comm]

private theorem count_c (u : Nat → Nat) (q n h : Nat) :
    count u q (n + 1) h h = down (fun j => u j * count u q n (j + 1) j) h +
      u h * count u q n h h + u (h + 1) * count u q n h (h + 1) := by
  rcases h with _ | h
  · simp [count, next, landing, down, List.range'_succ, Nat.add_comm]
  · simp [count, next_c, landing, down, Nat.add_assoc]

private theorem count_d (u : Nat → Nat) (q n h : Nat) :
    count u q (n + 1) h (h + 1) = down (fun j => q * u j * count u q n (j + 2) j) h +
      u h * count u q n (h + 1) h + u (h + 1) * count u q n (h + 1) (h + 1) := by
  rcases h with _ | h
  · simp [count, next, landing, down, List.range'_succ, Nat.add_comm]
  · simp [count, next_d, landing, down, Nat.add_assoc]

private theorem count_e (u : Nat → Nat) (q n h : Nat) :
    count u q (n + 1) h (h + 2) =
      q * u h * count u q n (h + 2) h + u (h + 1) * count u q n (h + 2) (h + 1) := by
  simp [count, next_e, landing]

abbrev Strip := Nat → Nat × Nat

private def bValue (u : Nat → Nat) (f g : Strip) (h : Nat) : Nat :=
  (f h).1 + u h * (g h).2

private def dValue (u : Nat → Nat) (q : Nat) (f g : Strip) (h : Nat) : Nat :=
  down (fun j => q * u j * (f j).1) h + u h * bValue u f g h + u (h + 1) * (f (h + 1)).2

private def eValue (u : Nat → Nat) (q : Nat) (f g : Strip) (h : Nat) : Nat :=
  q * u h * (f h).1 + u (h + 1) * bValue u f g (h + 1)

def reduced (u : Nat → Nat) (q : Nat) : Nat → Strip × Strip × Strip
  | 0 => (fun h => if h = 0 then (1, 1) else (0, 0), fun _ => (0, 0), fun _ => (0, 0))
  | n + 1 =>
    let (f, g, k) := reduced u q n
    let d h := u (h + 1) * dValue u q g k h
    (fun h => (d h + q * u (h + 2) * eValue u q g k h,
      down (fun j => u j * bValue u f g j) h + u h * (f h).2 + d h), f, g)

private def layer (u : Nat → Nat) (q : Nat) : Nat → Strip
  | 0 => fun _ => (0, 0)
  | n + 1 => fun h => (count u q n (h + 2) h, count u q n h h)

private theorem b_layer (u : Nat → Nat) (q n h : Nat) :
    bValue u (layer u q (n + 1)) (layer u q n) h = count u q n (h + 1) h := by
  cases n with
  | zero => simp [bValue, layer, count]
  | succ n => rw [count_b]; rfl

private theorem d_layer (u : Nat → Nat) (q n h : Nat) :
    dValue u q (layer u q n) (layer u q (n - 1)) h = count u q n h (h + 1) := by
  cases n with
  | zero => cases h <;> simp [dValue, bValue, down, layer, count]
  | succ n =>
    rw [count_d]
    simp only [dValue, Nat.add_sub_cancel, b_layer]
    rfl

private theorem e_layer (u : Nat → Nat) (q n h : Nat) :
    eValue u q (layer u q n) (layer u q (n - 1)) h = count u q n h (h + 2) := by
  cases n with
  | zero => simp [eValue, bValue, layer, count]
  | succ n =>
    rw [count_e]
    simp only [eValue, Nat.add_sub_cancel, b_layer]
    rfl

private theorem reduced_layer (u : Nat → Nat) (q n : Nat) :
    reduced u q n = (layer u q (n + 1), layer u q n, layer u q (n - 1)) := by
  induction n with
  | zero =>
    simp only [reduced, layer, count, Nat.sub_eq_zero_of_le (by decide : 0 ≤ 1)]
    congr 1
    funext h
    split <;> rfl
  | succ n ih =>
    simp only [reduced, ih, Nat.add_sub_cancel, d_layer, e_layer, b_layer]
    congr 1
    funext h
    show (u (h + 1) * count u q n h (h + 1) + q * u (h + 2) * count u q n h (h + 2),
      down (fun j => u j * count u q n (j + 1) j) h + u h * (layer u q (n + 1) h).2 +
        u (h + 1) * count u q n h (h + 1)) = layer u q (n + 1 + 1) h
    simp only [layer, count_a, count_c]

def rampPartition (u : Nat → Nat) (q n : Nat) : Nat :=
  let (f, g, _) := reduced u q n
  bValue u f g 0

/-- Exact weighted count with two height-indexed fields per length and two earlier layers. -/
theorem weighted_ramp_count (u : Nat → Nat) (q n : Nat) :
    ((ramps n).map (pathWeight u q 0)).sum = rampPartition u q n := by
  rw [ramps, weighted_suffixes, rampPartition, reduced_layer]
  exact (b_layer u q n 0).symm

private theorem pathWeight_unit (b : Nat) (xs : List Nat) :
    pathWeight (fun _ => 1) 1 b xs = 1 := by
  induction xs generalizing b with
  | nil => rfl
  | cons c cs ih => simp [pathWeight, landing, ih]

theorem ramp_count (n : Nat) : (ramps n).length = rampPartition (fun _ => 1) 1 n := by
  rw [← weighted_ramp_count]
  generalize ramps n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pathWeight_unit, ih, Nat.add_comm]

private def below (H : Nat) (xs : List Nat) : Bool := xs.all fun h => decide (h ≤ H)

private theorem pathWeight_ceiling (u : Nat → Nat) (q H b : Nat) (xs : List Nat) :
    pathWeight (fun h => if h ≤ H then u h else 0) q b xs =
      if below H xs then pathWeight u q b xs else 0 := by
  induction xs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    have step : below H (c :: cs) = (decide (c ≤ H) && below H cs) := rfl
    rw [pathWeight, pathWeight, ih, step]
    by_cases hc : c ≤ H <;> cases below H cs <;> simp [landing, hc]

/-- The same recurrence counts ceiling-constrained ramps by zeroing the excluded heights. -/
theorem weighted_ramp_count_with_ceiling (u : Nat → Nat) (q H n : Nat) :
    (((ramps n).filter fun xs => xs.all fun h => decide (h ≤ H)).map (pathWeight u q 0)).sum =
      rampPartition (fun h => if h ≤ H then u h else 0) q n := by
  rw [← weighted_ramp_count]
  change (((ramps n).filter (below H)).map (pathWeight u q 0)).sum = _
  generalize ramps n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : below H x <;> simp [hx, ih, pathWeight_ceiling]

example : rampPartition (fun _ => 1) 2 4 = 40 := by decide

example : rampPartition (fun h => if h ≤ 1 then 1 else 0) 2 4 = 8 := by decide

end LeanProofs.Results.SkipStepRamp
