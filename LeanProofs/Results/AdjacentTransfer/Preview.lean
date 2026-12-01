import LeanProofs.Results.AdjacentTransfer.Proof
import Init.Omega

namespace LeanProofs.AdjacentTransfer

structure Request where
  center : Int
  radius : Nat
  deriving DecidableEq

def Request.lo (r : Request) : Int := r.center - (r.radius : Int)
def Request.hi (r : Request) : Int := r.center + (r.radius : Int)

def Request.allows (r : Request) (x : Int) : Prop := r.lo ≤ x ∧ x ≤ r.hi

def Fits (req : Nat → Request) (x : Nat → Int) (n : Nat) : Prop :=
  x 0 = 0 ∧ ∀ t < n, (req t).allows (x (t + 1))

def cost (w : Nat → Nat) (x : Nat → Int) : Nat → Nat
  | 0 => 0
  | t + 1 => cost w x t + w t * (x (t + 1) - x t).natAbs

abbrev Policy := (Nat → Request) → Nat → Int

def Preview (A : Policy) (h n : Nat) : Prop :=
  ∀ t < n, ∀ req req', (∀ k < n, (req k).radius = (req' k).radius) →
    (∀ k < n, k ≤ t + h → req k = req' k) → A req (t + 1) = A req' (t + 1)

def Valid (A : Policy) (n : Nat) : Prop :=
  ∀ req, (req (n - 1)).radius = 0 → Fits req (A req) n

def Competitive (A : Policy) (w : Nat → Nat) (p q n : Nat) : Prop :=
  ∀ req, (req (n - 1)).radius = 0 → ∀ x, Fits req x n →
    q * cost w (A req) n ≤ p * cost w x n

def WindowBound (w : Nat → Nat) (h p q n : Nat) : Prop :=
  ∀ j i, j ≤ i → i < n → ∃ k, max j (i - h) ≤ k ∧ k ≤ i ∧ q * w k ≤ p * w j

private theorem step_le_cost (w : Nat → Nat) (x : Nat → Int) (t n : Nat) (ht : t < n) :
    w t * (x (t + 1) - x t).natAbs ≤ cost w x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cost]
    by_cases h : t = n
    · subst t; omega
    · have := ih (by omega); omega

private theorem eq_of_cost_zero (w : Nat → Nat) (x : Nat → Int) (n : Nat)
    (hw : ∀ t < n, 0 < w t) (hx : x 0 = 0) (hc : cost w x n = 0) :
    ∀ t ≤ n, x t = 0 := by
  intro t ht
  induction t with
  | zero => exact hx
  | succ t ih =>
    have hb := step_le_cost w x t n (by omega)
    have h := (Nat.mul_eq_zero.mp (show w t * (x (t + 1) - x t).natAbs = 0 by omega))
    have he := Int.natAbs_eq_zero.mp (h.resolve_left (Nat.ne_of_gt (hw t (by omega))))
    have := ih (by omega)
    omega

theorem path_change_exists (x : Nat → Int) (a b : Nat) (hab : a ≤ b)
    (hne : x a ≠ x b) : ∃ k, a ≤ k ∧ k < b ∧ x (k + 1) ≠ x k := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    exact False.elim (hne (congrArg x ha))
  | succ b ih =>
    by_cases he : x (b + 1) = x b
    · have hlt : a ≤ b := by
        by_cases h : a ≤ b
        · exact h
        · have ha : a = b + 1 := by omega
          exact False.elim (hne (congrArg x ha))
      obtain ⟨k, ha, hk, hc⟩ := ih hlt (by omega)
      exact ⟨k, ha, by omega, hc⟩
    · by_cases hb : a ≤ b
      · exact ⟨b, hb, by omega, he⟩
      · have ha : a = b + 1 := by omega
        exact False.elim (hne (congrArg x ha))

private def testReq (j i : Nat) (z : Int) (t : Nat) : Request :=
  if i ≤ t then ⟨z, 0⟩ else if j ≤ t then ⟨0, 1⟩ else ⟨0, 0⟩

private def jump (j : Nat) (t : Nat) : Int := if j < t then 1 else 0

private theorem cost_jump (w : Nat → Nat) (j n : Nat) :
    cost w (jump j) n = if j < n then w j else 0 := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost, ih]
    rcases Nat.lt_trichotomy j n with h | h | h
    · simp [jump, h, Nat.lt_succ_of_lt h]
    · subst j; simp [jump]
    · simp [jump, show ¬j < n by omega, show ¬j < n + 1 by omega]

private theorem cost_zero (w : Nat → Nat) (n : Nat) : cost w (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cost, ih]

/-- Even public capacities and two possible traces force every price-window lower bound. -/
theorem window_bound_necessary (A : Policy) (w : Nat → Nat) (h p q n : Nat) (hq : 0 < q)
    (hw : ∀ t < n, 0 < w t) (hv : Valid A n) (ha : Preview A h n)
    (hc : Competitive A w p q n) : WindowBound w h p q n := by
  intro j i hji hin
  let zeroReq := testReq j i 0
  let unitReq := testReq j i 1
  have hzlast : (zeroReq (n - 1)).radius = 0 := by
    simp [zeroReq, testReq, show i ≤ n - 1 by omega]
  have hulast : (unitReq (n - 1)).radius = 0 := by
    simp [unitReq, testReq, show i ≤ n - 1 by omega]
  have hzfit : Fits zeroReq (fun _ => 0) n := by
    refine ⟨rfl, fun t _ => ?_⟩
    dsimp [zeroReq, testReq]
    split <;> (try split) <;> simp [Request.allows, Request.lo, Request.hi]
  have hufit : Fits unitReq (jump j) n := by
    refine ⟨by simp [jump], fun t _ => ?_⟩
    dsimp [unitReq, testReq]
    by_cases hi : i ≤ t
    · have hj : j < t + 1 := by omega
      simp [hi, jump, hj, Request.allows, Request.lo, Request.hi]
    · by_cases hj : j ≤ t
      · have hj' : j < t + 1 := by omega
        simp [hi, hj, jump, hj', Request.allows, Request.lo, Request.hi]
      · have hj' : ¬j < t + 1 := by omega
        simp [hi, hj, jump, hj', Request.allows, Request.lo, Request.hi]
  have hz := hc zeroReq hzlast _ hzfit
  rw [cost_zero, Nat.mul_zero, Nat.le_zero, Nat.mul_eq_zero] at hz
  have hzpath := eq_of_cost_zero w (A zeroReq) n hw (hv _ hzlast).1
    (hz.resolve_left (Nat.ne_of_gt hq))
  let l := max j (i - h)
  have hli : l ≤ i := by dsimp [l]; omega
  have hleft : A unitReq l = 0 := by
    rcases Nat.eq_zero_or_pos l with hzero | hpos
    · rw [hzero]; exact (hv _ hulast).1
    · let t := l - 1
      have htl : t + 1 = l := by dsimp [t]; omega
      rw [← htl]
      have ht : t < n := by omega
      by_cases hj : t < j
      · have he : unitReq t = ⟨0, 0⟩ := by
          simp [unitReq, testReq, show ¬i ≤ t by omega, show ¬j ≤ t by omega]
        have hf := (hv _ hulast).2 t ht
        rw [he] at hf
        change 0 ≤ A unitReq (t + 1) ∧ A unitReq (t + 1) ≤ 0 at hf
        omega
      · have he : t + 1 = max j (i - h) := htl
        have hh : t + h < i := by omega
        have hcaps : ∀ k < n, (unitReq k).radius = (zeroReq k).radius := by
          intro k _
          by_cases hki : i ≤ k <;> simp [unitReq, zeroReq, testReq, hki]
        rw [ha t ht unitReq zeroReq hcaps (by
          intro k _ hk
          simp [unitReq, zeroReq, testReq, show ¬i ≤ k by omega])]
        exact hzpath _ (by omega)
  have hright : A unitReq (i + 1) = 1 := by
    have hf := (hv _ hulast).2 i hin
    have hu : unitReq i = ⟨1, 0⟩ := by simp [unitReq, testReq]
    rw [hu] at hf
    change 1 ≤ A unitReq (i + 1) ∧ A unitReq (i + 1) ≤ 1 at hf
    omega
  obtain ⟨k, hlk, hki, hchange⟩ := path_change_exists (A unitReq) l (i + 1) (by omega) (by omega)
  have hstep := step_le_cost w (A unitReq) k n (by omega)
  have habs : 0 < (A unitReq (k + 1) - A unitReq k).natAbs := by
    apply Nat.pos_of_ne_zero
    intro he
    have := Int.natAbs_eq_zero.mp he
    omega
  have hwt : w k ≤ cost w (A unitReq) n := Nat.le_trans (Nat.le_mul_of_pos_right _ habs) hstep
  have hcompare := hc unitReq hulast _ hufit
  simp only [cost_jump, show j < n by omega, ite_true] at hcompare
  exact ⟨k, hlk, by omega, Nat.le_trans (Nat.mul_le_mul_left q hwt) hcompare⟩

end LeanProofs.AdjacentTransfer
