import Std

namespace PellCubic.Bands

inductive Region where | left | center | right
  deriving DecidableEq

structure Edit where
  region : Region
  positive : Bool
  distance : Nat

namespace Edit

def t (z : Edit) : Int := z.distance
def a (z : Edit) : Int := match z.region with
  | .left => -1 | .center => 0 | .right => 1
def e (z : Edit) : Int := if z.positive then 1 else -1
def b (z : Edit) : Int := if z.region = .center then z.t*z.e else -(z.t*z.e)

def p (z : Edit) : Int := if z.region = .center ∧ z.positive then z.t else 0
def n (z : Edit) : Int := if z.region = .center ∧ !z.positive then z.t else 0
def l (z : Edit) : Int := if z.region = .left then z.t else 0
def v (z : Edit) : Int := if z.region = .right then z.t else 0

def cost (r : Int) (z : Edit) : Int :=
  let x := z.a*r+z.b
  (-(z.e*(x*(x*x-r*r))))

-- An outward edit pays this extra amount beyond the inward cost.
def outward (z : Edit) : Int :=
  if (z.region = .right ∧ !z.positive) ∨ (z.region = .left ∧ z.positive)
  then z.t^2 else 0

end Edit

def sum (xs : List α) (f : α → Int) := (xs.map f).sum
@[simp] theorem sum_nil (f : α → Int) : sum [] f = 0 := rfl
@[simp] theorem sum_cons (x : α) (xs : List α) (f : α → Int) :
    sum (x::xs) f = f x + sum xs f := rfl

theorem sum_nonneg (xs : List α) (f : α → Int) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := hf x (by simp)
    have := ih (fun y hy => hf y (by simp [hy]))
    simp only [sum_cons]; omega

theorem member_le (xs : List α) (f : α → Int) (hf : ∀ x ∈ xs, 0 ≤ f x)
    (x : α) (hx : x ∈ xs) : f x ≤ sum xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have ht := fun z (hz : z ∈ ys) => hf z (by simp [hz])
    simp only [sum_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst x; have := sum_nonneg ys f ht; omega
    · have := ih ht h; have := hf y (by simp); omega

open Edit

private theorem identities (z : Edit) (r : Int) :
    z.b*z.e = z.p+z.n-z.l-z.v ∧
    z.a*z.b*z.e = z.l-z.v ∧ z.t = z.p+z.n+z.l+z.v ∧
    cost r z = r^2*(z.p+z.n+2*(z.l+z.v)) -
      (z.p^3+z.n^3+(3*r*z.l^2-z.l^3)+(3*r*z.v^2-z.v^3)) + 6*r*z.outward ∧
    (z.l = 0 → z.v = 0 → z.b^2*z.e = z.p^2-z.n^2) ∧
    0 ≤ z.p ∧ 0 ≤ z.n ∧ 0 ≤ z.l ∧ 0 ≤ z.v ∧ 0 ≤ z.outward := by
  rcases z with ⟨s, k, t⟩
  cases s <;> cases k <;>
    simp [cost, outward, b, e, a, p, n, l, v, Edit.t] <;> grind

structure Sums (xs : List Edit) (r : Int) : Prop where
  first : sum xs (fun z => z.b*z.e) = sum xs p + sum xs n - sum xs l - sum xs v
  mixed : sum xs (fun z => z.a*z.b*z.e) = sum xs l - sum xs v
  distance : sum xs t = sum xs p + sum xs n + sum xs l + sum xs v
  costEq : sum xs (cost r) = r^2*(sum xs p+sum xs n+2*(sum xs l+sum xs v)) -
      (sum xs (fun z => z.p^3)+sum xs (fun z => z.n^3)+
       sum xs (fun z => 3*r*z.l^2-z.l^3)+sum xs (fun z => 3*r*z.v^2-z.v^3)) +
       6*r*sum xs outward

theorem sums (xs : List Edit) (r : Int) : Sums xs r := by
  induction xs with
  | nil => constructor <;> simp
  | cons z xs ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨e₁,e₂,e₃,e₄,_⟩ := identities z r
    constructor <;> simp only [sum_cons] <;> grind only

theorem size_bounds (xs : List Edit) (r : Int) :
    0 ≤ sum xs p ∧ 0 ≤ sum xs n ∧ 0 ≤ sum xs l ∧ 0 ≤ sum xs v ∧ 0 ≤ sum xs outward := by
  have F (z : Edit) := (identities z r).2.2.2.2.2
  exact ⟨sum_nonneg _ _ (fun z _ => (F z).1), sum_nonneg _ _ (fun z _ => (F z).2.1),
    sum_nonneg _ _ (fun z _ => (F z).2.2.1), sum_nonneg _ _ (fun z _ => (F z).2.2.2.1),
    sum_nonneg _ _ (fun z _ => (F z).2.2.2.2)⟩

private theorem simple_cost (z : Edit) (r K : Int) (hr : 0 ≤ r) (hk : z.t ≤ K) :
    r^2*(z.p+z.n+2*(z.l+z.v)) - (3*r+K)*z.t^2 ≤ cost r z := by
  have ht : 0 ≤ z.t := by unfold Edit.t; omega
  have hs := Int.mul_nonneg ht ht
  have hc := Int.mul_nonneg (show 0 ≤ K - z.t by omega) hs
  have h3 := Int.mul_nonneg ht hs
  have hrs := Int.mul_nonneg hr hs
  have hks := Int.mul_nonneg (show 0 ≤ K by omega) hs
  rcases z with ⟨s, k, t⟩
  cases s <;> cases k <;>
    simp [cost, a, b, e, p, n, l, v, Edit.t] at * <;> grind only

private theorem leading_aux (xs : List Edit) (r K : Int) (hr : 0 ≤ r)
    (hk : ∀ z ∈ xs, z.t ≤ K) :
    r^2*(sum xs p+sum xs n+2*(sum xs l+sum xs v)) -
    (3*r+K)*sum xs (fun z => z.t^2) ≤ sum xs (cost r) := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have ht := simple_cost z r K hr (hk z (by simp))
    have hs := ih (fun y hy => hk y (by simp [hy]))
    simp only [sum_cons]
    grind only

theorem leading (xs : List Edit) (r h : Int) (hh : 0 < h) (hr : 144*h^2 < r)
    (hd : sum xs t ≤ 6*h) (hs : sum xs (fun z => z.t^2) ≤ 36*h^2) :
    r^2*(sum xs p+sum xs n+2*(sum xs l+sum xs v)-1) < sum xs (cost r) := by
  have hsq := Int.mul_nonneg (Int.le_of_lt hh) (Int.le_of_lt hh)
  have hh' := Int.mul_nonneg (show 0 ≤ h-1 by omega) (show 0 ≤ h by omega)
  have hr' : 0 ≤ r := by grind only
  have hk := fun z (hz : z ∈ xs) =>
    Int.le_trans (member_le xs t (fun w _ => by unfold Edit.t; omega) z hz) hd
  have hl := leading_aux xs r (6*h) hr' hk
  have h₁ := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ 3*r+6*h by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ r-6*h by grind only) hsq
  have h₃ := Int.mul_pos (show 0 < r-144*h^2 by omega) (show 0 < r by grind only)
  grind only

end PellCubic.Bands
