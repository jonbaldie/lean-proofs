import LeanProofs.Research.RollSpectrum.GuardCells
import LeanProofs.Research.RollSpectrum.LocalObservers

namespace RollSpectrum.ThirdOrder

open Substitution (siteSum siteSum_cells siteSum_congr substitute_at_cell
  substitute_at_cyclic_cell div_of_lt mod_of_lt)

/-- Count starts with all three marked samples, wrapping at the declared period. -/
def tripleCount (period : Nat) (sample : Nat → α) (i j : Nat) (marked : α → Bool) : Nat :=
  siteSum period fun t =>
    bif marked (sample t) && marked (sample ((t + i) % period)) &&
      marked (sample ((t + j) % period)) then 1 else 0

private theorem siteSum_one_offset (d r : Nat) (hr : r < d) (value : Nat) :
    siteSum d (fun t => if t = r then value else 0) = value := by
  induction d with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ d ih =>
    by_cases h : d = r
    · subst r
      have zeroPrefix : siteSum d (fun t => if t = d then value else 0) = 0 := by
        have zeros (m : Nat) (hm : m ≤ d) :
            siteSum m (fun t => if t = d then value else 0) = 0 := by
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [siteSum, ih (Nat.le_of_succ_le hm), ite_eq_right (Nat.ne_of_lt hm), Nat.add_zero]
        exact zeros d (Nat.le_refl d)
      rw [siteSum, zeroPrefix, ite_eq_left rfl, Nat.zero_add]
    · have hl : r < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) (Ne.symm h)
      rw [siteSum, ih hl, ite_eq_right h, Nat.add_zero]

/-- At block-multiple lags, each contributing triple starts at the unique marked offset. -/
theorem tripleCount_substitute {period d offset : Nat} (hoffset : offset < d)
    (w : Nat → Bool) (profile : Bool → Nat → α) (marked : α → Bool)
    (hmarked : ∀ b r, r < d → marked (profile b r) = (b && decide (r = offset)))
    (i j : Nat) :
    tripleCount (period * d) (Substitution.substitute d profile w) (i * d) (j * d) marked =
      tripleCount period w i j id := by
  unfold tripleCount
  rw [siteSum_cells]
  apply siteSum_congr
  intro q hq
  let value := bif w q && w ((q + i) % period) && w ((q + j) % period) then 1 else 0
  change _ = value
  rw [← siteSum_one_offset d offset hoffset value]
  apply siteSum_congr
  intro r hr
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le offset) hoffset
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le q) hq
  have hdiv := div_of_lt d r hd hr
  have hmod := mod_of_lt d r hd hr
  have start := substitute_at_cell hd profile w q r
  rw [hdiv, Nat.add_zero, hmod] at start
  have shifted (a : Nat) :
      Substitution.substitute d profile w ((q * d + r + a * d) % (period * d)) =
        profile (w ((q + a) % period)) r := by
    have index : q * d + r + a * d = (q + a) * d + r := by
      rw [Nat.mul_comm (q + a) d, Nat.mul_add, Nat.mul_comm d q, Nat.mul_comm d a,
        Nat.add_right_comm]
    rw [index, substitute_at_cyclic_cell hd profile w hn, hdiv, Nat.add_zero, hmod]
  rw [start, shifted i, shifted j, hmarked _ _ hr, hmarked _ _ hr, hmarked _ _ hr]
  by_cases h : r = offset
  · rw [ite_eq_left h, decide_eq_true h, Bool.and_true, Bool.and_true, Bool.and_true]
  · rw [ite_eq_right h, decide_eq_false h, Bool.and_false, Bool.and_false, Bool.and_false]
    rfl

open Cells GuardCells Torsion

/-- The offset of the R cell in the active guarded macro. -/
def rOffset (k n : Nat) : Nat := 4 * k + 2 * n

private theorem rOffset_lt (k n : Nat) : rOffset k n < guardedStride k n := by
  exact Nat.lt_succ_of_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right n (Nat.le.step (Nat.le.step ((Nat.le.refl : 2 ≤ 2))))) (4 * k))

def isR (cell : Cell) : Bool := decide (cell = .r)

private def RFree : List Cell → Prop
  | [] => True
  | a :: rest => isR a = false ∧ RFree rest

private theorem rFree_append (xs ys : List Cell) (hx : RFree xs) (hy : RFree ys) :
    RFree (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih => exact ⟨hx.1, ih hx.2⟩

private theorem rFree_replicate (a : Cell) (ha : isR a = false) (m : Nat) :
    RFree (List.replicate m a) ∧ (List.replicate m a).length = m := by
  induction m with
  | zero => exact ⟨True.intro, rfl⟩
  | succ m ih =>
    rw [List.replicate_succ]
    exact ⟨⟨ha, ih.1⟩, congrArg Nat.succ ih.2⟩

private theorem rFree_pairs (a b : Cell) (ha : isR a = false) (hb : isR b = false) (n : Nat) :
    RFree (List.replicate n [a, b]).flatten ∧ (List.replicate n [a, b]).flatten.length = 2 * n := by
  induction n with
  | zero => exact ⟨True.intro, rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact ⟨⟨ha, hb, ih.1⟩, congrArg (fun x => x + 2) ih.2⟩

private theorem rFree_drop (xs : List Cell) (hx : RFree xs) (i : Nat) :
    isR ((xs.drop i).headD .j) = false := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a xs ih =>
    cases i with
    | zero => exact hx.1
    | succ i => exact ih hx.2 i

private theorem single_r_drop (xs ys : List Cell) (hx : RFree xs) (hy : RFree ys) (i : Nat) :
    isR (((xs ++ .r :: ys).drop i).headD .j) = decide (i = xs.length) := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => exact rFree_drop ys hy i
  | cons a xs ih =>
    cases i with
    | zero => exact hx.1
    | succ i => exact ih hx.2 i

private theorem append_assoc_cells (xs ys zs : List Cell) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons a) ih

/-- The physical R test succeeds exactly at the active macro's aligned offset. -/
theorem guardedProfile_r (k n : Nat) (b : Bool) (r : Nat) :
    isR (guardedProfile k n b r) = (b && decide (r = rOffset k n)) := by
  have prefixJ := rFree_replicate .j rfl (4 * k)
  cases b with
  | false =>
    exact rFree_drop _ (rFree_append _ _ prefixJ.1 (rFree_replicate .j rfl (4 * n + 1)).1) r
  | true =>
    let left := List.replicate (4 * k) Cell.j ++ (List.replicate n [Cell.j, Cell.c]).flatten
    let right := (List.replicate n [Cell.c, Cell.j]).flatten
    have jc := rFree_pairs .j .c rfl rfl n
    have cj := rFree_pairs .c .j rfl rfl n
    have len : left.length = rOffset k n := by
      unfold left rOffset
      rw [Substitution.length_append, prefixJ.2, jc.2]
    have layout : guardedMacroWord k n true = left ++ .r :: right := by
      unfold guardedMacroWord Cells.macroWord left right
      rw [append_assoc_cells, ← append_assoc_cells]
      rfl
    unfold guardedProfile
    rw [layout, Bool.true_and, ← len]
    exact single_r_drop left right (rFree_append _ _ prefixJ.1 jc.1) cj.1 r

/-- At every physical block phase, R occurs exactly when that coarse site is active. -/
theorem guardedRealize_r_phase (k n : Nat) (word : List Bool) (q r : Nat)
    (hr : r < guardedStride k n) :
    isR (periodicStream Cell.j (guardedRealize k n word) (q * guardedStride k n + r)) =
      (periodicStream false word q && decide (r = rOffset k n)) := by
  have hd := guardedStride_pos k n
  rw [guardedRealize_stream, substitute_at_cell hd, div_of_lt _ _ hd hr, Nat.add_zero,
    mod_of_lt _ _ hd hr, guardedProfile_r]

/-- This count reads the actual guarded schedule, with its list length as the period. -/
def physicalRTriple (k n : Nat) (word : List Bool) (i j : Nat) : Nat :=
  let cells := guardedRealize k n word
  tripleCount cells.length (periodicStream Cell.j cells) i j isR

/-- The marker statistic on the physical schedule equals its coarse active-site statistic. -/
theorem physicalRTriple_eq (k n : Nat) (word : List Bool) (i j : Nat) :
    physicalRTriple k n word (i * guardedStride k n) (j * guardedStride k n) =
      tripleCount word.length (periodicStream false word) i j id := by
  dsimp only [physicalRTriple]
  rw [guardedRealize_length]
  refine Eq.trans ?_ (tripleCount_substitute (rOffset_lt k n) _ _ _ (fun b r _ => guardedProfile_r k n b r) i j)
  unfold tripleCount
  apply siteSum_congr
  intro t _
  rw [guardedRealize_stream, guardedRealize_stream, guardedRealize_stream]

theorem elliptic_coarse_triple : tripleCount 8 (periodicStream false ellipticWord) 1 2 id = 1 := rfl

theorem hyperbolic_coarse_triple : tripleCount 8 (periodicStream false hyperbolicWord) 1 2 id = 0 := rfl

/-- The same guarded pair has one and zero R triples at the first two positive block lags. -/
theorem witness_physical_r_counts (k n : Nat) :
    let d := guardedStride k n
    physicalRTriple k n ellipticWord d (2 * d) = 1 ∧
      physicalRTriple k n hyperbolicWord d (2 * d) = 0 := by
  let d := guardedStride k n
  change physicalRTriple k n ellipticWord d (2 * d) = 1 ∧
    physicalRTriple k n hyperbolicWord d (2 * d) = 0
  constructor
  · exact ((congrArg (fun lag => physicalRTriple k n ellipticWord lag (2 * d))
      (Nat.one_mul d).symm).trans (physicalRTriple_eq k n ellipticWord 1 2)).trans
        elliptic_coarse_triple
  · exact ((congrArg (fun lag => physicalRTriple k n hyperbolicWord lag (2 * d))
      (Nat.one_mul d).symm).trans (physicalRTriple_eq k n hyperbolicWord 1 2)).trans
        hyperbolic_coarse_triple

open LocalObservers (observerPairCount substitute_observerPairCount_eq)

private theorem observerPairCount_congr {period k₁ k₂ lag : Nat} {u v : Nat → α}
    (h : ∀ t, u t = v t) (f : List α → β) (g : List α → δ) (p : β → δ → Bool) :
    observerPairCount period u k₁ k₂ lag f g p =
      observerPairCount period v k₁ k₂ lag f g p := by
  rw [funext h]

/-- Arbitrary functions of two guarded windows have the same joint counts at every lag. -/
theorem witness_observer_counts (k n k₁ k₂ : Nat) (h₁ : k₁ ≤ 4 * k) (h₂ : k₂ ≤ 4 * k)
    (lag : Nat) (f : List Cell → β) (g : List Cell → δ) (p : β → δ → Bool) :
    let period := 8 * guardedStride k n
    observerPairCount period (periodicStream Cell.j (guardedRealize k n ellipticWord))
      k₁ k₂ lag f g p =
    observerPairCount period (periodicStream Cell.j (guardedRealize k n hyperbolicWord))
      k₁ k₂ lag f g p := by
  dsimp only
  rw [observerPairCount_congr (guardedRealize_stream k n ellipticWord) f g p,
    observerPairCount_congr (guardedRealize_stream k n hyperbolicWord) f g p]
  exact substitute_observerPairCount_eq (guardedStride_pos k n) (guardedPrefix_le_stride k n)
    h₁ h₂ witness_pairCountsEq (guardedProfile k n)
    (fun r hr => guardedProfile_eq_of_lt k n false true hr) lag f g p

/-- The same physical schedules agree for two observers and separate at three R samples. -/
theorem witness_observers_and_r_counts (k n k₁ k₂ : Nat)
    (h₁ : k₁ ≤ 4 * k) (h₂ : k₂ ≤ 4 * k) :
    let d := guardedStride k n
    let u := guardedRealize k n ellipticWord
    let v := guardedRealize k n hyperbolicWord
    u.length = 8 * d ∧ v.length = 8 * d ∧
      (∀ lag (f : List Cell → β) (g : List Cell → δ) (p : β → δ → Bool),
        observerPairCount (8 * d) (periodicStream Cell.j u) k₁ k₂ lag f g p =
          observerPairCount (8 * d) (periodicStream Cell.j v) k₁ k₂ lag f g p) ∧
      physicalRTriple k n ellipticWord d (2 * d) = 1 ∧
      physicalRTriple k n hyperbolicWord d (2 * d) = 0 :=
  ⟨guardedRealize_length k n ellipticWord, guardedRealize_length k n hyperbolicWord,
    witness_observer_counts k n k₁ k₂ h₁ h₂,
    witness_physical_r_counts k n⟩

end RollSpectrum.ThirdOrder
