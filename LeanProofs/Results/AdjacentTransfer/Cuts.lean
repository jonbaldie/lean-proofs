import LeanProofs.Results.AdjacentTransfer.Preview

namespace LeanProofs.AdjacentTransfer

def partialSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => partialSum f k + f k

def diff (x : Nat → Int) (t : Nat) : Int := x (t + 1) - x t

def lastCaps (b : Nat → Nat) (n t : Nat) : Nat := if t + 1 < n then b t else 0

def requests (F : Nat → Int) (b : Nat → Nat) (n t : Nat) : Request :=
  ⟨partialSum F (t + 1), lastCaps b n t⟩

/-- `a (t+1)` is the signed amplitude at triple site `t`. The adjacent contribution is `r t`. -/
def CutPlan (F : Nat → Int) (b : Nat → Nat) (a r : Nat → Int) (n : Nat) : Prop :=
  a 0 = 0 ∧ a n = 0 ∧ ∀ t < n, (a (t + 1)).natAbs ≤ lastCaps b n t ∧
    F t = diff a t + r t

private theorem abs_le_iff (x : Int) (b : Nat) : x.natAbs ≤ b ↔ -(b : Int) ≤ x ∧ x ≤ b := by
  by_cases h : 0 ≤ x
  · have := Int.natAbs_of_nonneg h
    omega
  · have := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    omega

/-- Exact integral cut-plan encoding, including both boundary conditions and every unit cost. -/
theorem fits_iff_cut_plan (F : Nat → Int) (b : Nat → Nat) (n : Nat) (x : Nat → Int) :
    Fits (requests F b n) x n ↔
      ∃ a r, CutPlan F b a r n ∧
        (∀ t ≤ n, x t = partialSum F t - a t) ∧
        (∀ t < n, r t = diff x t) := by
  constructor
  · intro hx
    let a := fun t => partialSum F t - x t
    refine ⟨a, diff x, ⟨by simp [a, partialSum, hx.1], ?_, ?_⟩, ?_, fun _ _ => rfl⟩
    · cases n with
      | zero => simp [a, partialSum, hx.1]
      | succ n =>
        have ht := hx.2 n (by omega)
        simp [requests, Request.allows, Request.lo, Request.hi, lastCaps] at ht
        dsimp [a]; omega
    · intro t ht
      have hcap := hx.2 t ht
      change partialSum F (t + 1) - (lastCaps b n t : Int) ≤ x (t + 1) ∧
        x (t + 1) ≤ partialSum F (t + 1) + (lastCaps b n t : Int) at hcap
      refine ⟨(abs_le_iff _ _).2 ?_, ?_⟩
      · dsimp [a]; omega
      · simp only [a, diff, partialSum]; omega
    · intro t _
      dsimp [a]; omega
  · rintro ⟨a, r, ha, hx, _⟩
    refine ⟨?_, fun t ht => ?_⟩
    · simp [hx 0 (by omega), partialSum, ha.1]
    · have hcap := (abs_le_iff _ _).1 (ha.2.2 t ht).1
      change partialSum F (t + 1) - (lastCaps b n t : Int) ≤ x (t + 1) ∧
        x (t + 1) ≤ partialSum F (t + 1) + (lastCaps b n t : Int)
      rw [hx _ (by omega)]
      omega

theorem cut_cost_eq (w : Nat → Nat) (x : Nat → Int) (r : Nat → Int) (n : Nat)
    (hr : ∀ t < n, r t = diff x t) :
    (cost w x n : Int) = partialSum (fun t => (w t * (r t).natAbs : Nat)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [cost, partialSum, ih fun t ht => hr t (by omega), hr n (by omega), diff]

private theorem prefix_diff (x : Nat → Int) (n : Nat) : partialSum (diff x) n = x n - x 0 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp only [partialSum, ih, diff]; omega

/-- The unbounded middle stencil does not change the signed total of the paid repairs. -/
theorem paid_total_eq (F a r : Nat → Int) (b : Nat → Nat) (n : Nat)
    (hp : CutPlan F b a r n) : partialSum r n = partialSum F n := by
  have h : ∀ k ≤ n, partialSum F k = partialSum (diff a) k + partialSum r k := by
    intro k hk
    induction k with
    | zero => simp [partialSum]
    | succ k ih =>
      have he := (hp.2.2 k (by omega)).2
      simp only [partialSum, ih (by omega), he]; omega
  have hb := h n (by omega)
  rw [prefix_diff, hp.1, hp.2.1] at hb
  omega

private def edgeValue (F : Nat → Int) (n t : Nat) : Int :=
  if t = 0 ∨ n < t then 0 else F (t - 1)

def rowOfCuts (F : Nat → Int) (n : Nat) : Nat → Int := diff (edgeValue F n)

/-- Every finite cut trace comes from a signed row of total zero. -/
theorem row_of_cuts (F : Nat → Int) (n : Nat) :
    partialSum (rowOfCuts F n) (n+1) = 0 ∧
      ∀ t < n, partialSum (rowOfCuts F n) (t+1) = F t := by
  constructor
  · simp [rowOfCuts, prefix_diff, edgeValue, show n < n + 1 by omega]
  · intro t ht
    simp [rowOfCuts, prefix_diff, edgeValue, show ¬n < t + 1 by omega]

def impulse (i : Nat) (a : Int) (t : Nat) : Int := if t = i then a else 0

private theorem partialSum_add (f g : Nat → Int) (n : Nat) :
    partialSum (fun t => f t + g t) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [partialSum, ih]; omega

private theorem partialSum_impulse (i : Nat) (a : Int) (n : Nat) :
    partialSum (impulse i a) n = if i < n then a else 0 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, ih]
    rcases Nat.lt_trichotomy i n with h | h | h
    · simp [impulse, h, show i < n+1 by omega, show n ≠ i by omega]
    · subst i; simp [impulse]
    · simp [impulse, show ¬i < n by omega, show ¬i < n+1 by omega, show n ≠ i by omega]

def adjacentStencil (i : Nat) (a : Int) (t : Nat) : Int := impulse i a t + impulse (i+1) (-a) t

def tripleStencil (i : Nat) (a : Int) (t : Nat) : Int :=
  impulse i a t + impulse (i+1) (-2*a) t + impulse (i+2) a t

theorem adjacent_stencil_cut (i t : Nat) (a : Int) :
    partialSum (adjacentStencil i a) (t+1) = impulse i a t := by
  unfold adjacentStencil
  rw [partialSum_add, partialSum_impulse, partialSum_impulse]
  rcases Nat.lt_trichotomy t i with h | h | h
  · simp [impulse, show ¬i < t+1 by omega, show ¬i+1 < t+1 by omega, show t ≠ i by omega]
  · subst t; simp [impulse]
  · simp [impulse, show i < t+1 by omega, show i+1 < t+1 by omega, show t ≠ i by omega] <;> omega

theorem triple_stencil_cut (i t : Nat) (a : Int) :
    partialSum (tripleStencil i a) (t+1) = diff (impulse (i+1) a) t := by
  unfold tripleStencil
  rw [partialSum_add, partialSum_add, partialSum_impulse, partialSum_impulse, partialSum_impulse]
  simp only [diff, impulse]
  split <;> split <;> split <;> split <;> split <;> omega

end LeanProofs.AdjacentTransfer
