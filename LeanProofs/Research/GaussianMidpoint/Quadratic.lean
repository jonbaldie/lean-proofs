import LeanProofs.Research.GaussianMidpoint.Geometry

namespace GaussianMidpoint

open Lean.Grind Std

variable {R : Type} [CommRing R]

local instance : NatCast R := Semiring.natCast
local instance : IntCast R := Ring.intCast

private def sumOfSquares (p : List R) : R := (p.map (fun x => x*x)).sum

private def sumFirstFive (p : List R) : R :=
  p.getD 0 0 + p.getD 1 0 + p.getD 2 0 + p.getD 3 0 + p.getD 4 0

def ambientEnergy (p : List R) : R := sumOfSquares p + sumFirstFive p * sumFirstFive p

theorem ambientEnergy_cast (p : Point) :
    ambientEnergy (p.map (fun (x : Int) => (x : R))) = (energy p : R) := by
  have sq (x : Int) : (x : R) * x = (square x : R) := by
    have e := congrArg (fun (z : Int) => (z : R)) (Int.natAbs_mul_self (a := x))
    simpa only [square, Ring.intCast_mul, Ring.intCast_natCast, Semiring.natCast_mul] using e.symm
  have sumsq (q : Point) : sumOfSquares (q.map (fun (x : Int) => (x : R))) = ((q.map square).sum : R) := by
    induction q with
    | nil => simp [sumOfSquares, Semiring.natCast_zero]
    | cons x xs ih =>
      change (x : R)*x + sumOfSquares _ = ((square x + (xs.map square).sum : Nat) : R)
      rw [sq, ih, Semiring.natCast_add]
  have coordCast (i : Nat) : (p.map (fun (x : Int) => (x : R))).getD i 0 = (coord i p : R) := by
    simp only [coord, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases p[i]? <;> simp [Ring.intCast_zero]
  have five : sumFirstFive (p.map (fun (x : Int) => (x : R))) = (fiveSum p : R) := by
    simp only [sumFirstFive, fiveSum, coordCast, Ring.intCast_add]
  rw [ambientEnergy, sumsq, five, sq, energy, Semiring.natCast_add]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem squares_nonneg (p : List R) : 0 ≤ sumOfSquares p := by
  induction p with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have := OrderedRing.sq_nonneg (a := x)
    change 0 ≤ x*x + sumOfSquares xs
    grind

theorem ambientEnergy_positive {p : List R} {x : R} (hx : x ∈ p) (hne : x ≠ 0) :
    0 < ambientEnergy p := by
  have h : 0 < sumOfSquares p := by
    induction p with
    | nil => simp at hx
    | cons a xs ih =>
      change 0 < a*a + sumOfSquares xs
      rcases List.mem_cons.mp hx with rfl | h
      · have hs := squares_nonneg xs
        have ha : 0 < x*x := by
          by_cases hn : x < 0
          · exact OrderedRing.mul_pos_of_neg_of_neg hn hn
          · have hp : 0 < x := by grind
            exact OrderedRing.mul_pos hp hp
        grind
      · have := ih h
        have := OrderedRing.sq_nonneg (a := a)
        grind
  have := OrderedRing.sq_nonneg (a := sumFirstFive p)
  unfold ambientEnergy
  grind

private theorem square_convex (t x y : R) (ht : 0 ≤ t) (hs : t ≤ 1) :
    (t*x+(1-t)*y) * (t*x+(1-t)*y) ≤ t*(x*x) + (1-t)*(y*y) := by
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht (show 0 ≤ 1-t by grind))
    (OrderedRing.sq_nonneg (a := x-y))
  grind

/-- Coordinatewise convex combination on a fixed-dimensional slice of the ambient space. -/
def blend (t : R) (p q : List R) := p.zipWith (fun x y => t*x+(1-t)*y) q

theorem ambientEnergy_convex (p q : List R) (hl : p.length = q.length)
    (t : R) (ht : 0 ≤ t) (hs : t ≤ 1) :
    ambientEnergy (blend t p q) ≤ t * ambientEnergy p + (1-t) * ambientEnergy q := by
  have sqs (xs ys : List R) (len : xs.length = ys.length) :
      sumOfSquares (blend t xs ys) ≤ t * sumOfSquares xs + (1-t)*sumOfSquares ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [sumOfSquares, blend] <;> grind
    | cons a xs ih =>
      cases ys with
      | nil => simp at len
      | cons b ys =>
        have h := ih ys (by simpa using len)
        have ab := square_convex t a b ht hs
        simp only [blend, List.zipWith_cons_cons, sumOfSquares, List.map_cons, List.sum_cons] at h ⊢
        grind
  have blendCoord (i : Nat) (xs ys : List R) (len : xs.length = ys.length) :
      (blend t xs ys).getD i 0 = t * xs.getD i 0 + (1-t) * ys.getD i 0 := by
    induction xs generalizing i ys with
    | nil => cases ys <;> simp_all [blend] <;> grind
    | cons a xs ih =>
      cases ys with
      | nil => simp at len
      | cons b ys => cases i with
        | zero => rfl
        | succ i => exact ih i ys (by simpa using len)
  have five : sumFirstFive (blend t p q) = t * sumFirstFive p + (1-t)*sumFirstFive q := by
    simp only [sumFirstFive, blendCoord _ p q hl]
    grind
  have h := sqs p q hl
  have hs' := square_convex t (sumFirstFive p) (sumFirstFive q) ht hs
  rw [ambientEnergy, five, ambientEnergy, ambientEnergy]
  grind

end GaussianMidpoint
