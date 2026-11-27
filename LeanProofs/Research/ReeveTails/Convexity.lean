import LeanProofs.Research.ReeveTails.Geometry

namespace ReeveTails

open Lean.Grind Std

structure AmbientPoint (R : Type) where
  x : R
  y : R
  z : R

section OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

local instance : IntCast R := Ring.intCast

def latticeCast (p : P) : AmbientPoint R := ⟨p.x, p.y, p.z⟩

/-- Each index selects an interval between consecutive even integer knots. -/
def IsKnotIndex (knot : R → Int) : Prop :=
  ∀ x, ((2 * knot x : Int) : R) ≤ x ∧ x ≤ ((2 * knot x + 2 : Int) : R)

def ambientSecant (j : Int) (x : R) : R :=
  (((2*j)^4 : Int) : R) + (slope j : R) * (x - ((2*j : Int) : R))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem ambientSecant_cast (j s : Int) :
    ambientSecant j (s : R) = (sec j s : R) := by
  simp only [ambientSecant, sec, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_sub]

private theorem cast_le {u v : Int} (h : u ≤ v) : (u : R) ≤ (v : R) := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (v-u) (by omega)
  rw [Ring.intCast_sub] at h'
  exact OrderedAdd.sub_nonneg_iff.mp h'

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem cast_two : ((2 : Int) : R) = 2 := Ring.intCast_ofNat (α := R) 2

private theorem supporting_secant (j k : Int) (x : R)
    (hl : ((2*k : Int) : R) ≤ x) (hr : x ≤ ((2*k+2 : Int) : R)) :
    ambientSecant j x ≤ ambientSecant k x := by
  have endpoint (s : Int) (hs₁ : 2*k ≤ s) (hs₂ : s ≤ 2*k+2) :
      ambientSecant j (s : R) ≤ ambientSecant k (s : R) := by
    rw [ambientSecant_cast, ambientSecant_cast]
    apply cast_le
    have h := gap_nonneg j s
    have he := gap_eq_zero k s hs₁ hs₂
    unfold gap at h he
    omega
  let l : R := ((2*k : Int) : R)
  let r : R := ((2*k+2 : Int) : R)
  have hrl : r = l+2 := by
    simp only [r, l, Ring.intCast_add, cast_two]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left
    (endpoint (2*k) (by omega) (by omega)) (OrderedAdd.sub_nonneg_iff.mpr hr)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left
    (endpoint (2*k+2) (by omega) (by omega)) (OrderedAdd.sub_nonneg_iff.mpr hl)
  change (r-x) * ambientSecant j l ≤ (r-x) * ambientSecant k l at h₁
  change (x-l) * ambientSecant j r ≤ (x-l) * ambientSecant k r at h₂
  simp only [ambientSecant, hrl] at h₁ h₂ ⊢
  grind

def ambientProfile (knot : R → Int) (x : R) : R := ambientSecant (knot x) x

theorem ambientProfile_cast {knot : R → Int} (hk : IsKnotIndex knot) (s : Int) :
    ambientProfile knot (s : R) = (G s : R) := by
  have upper (j : Int) : ambientSecant j (s : R) ≤ (G s : R) := by
    rw [ambientSecant_cast]
    apply cast_le
    have h := gap_nonneg j s
    unfold gap at h
    omega
  let k := s / 2
  have exactGap := gap_eq_zero k s (by omega) (by omega)
  have exactSecant : ambientSecant k (s : R) = (G s : R) := by
    rw [ambientSecant_cast]
    congr 1
    unfold gap at exactGap
    omega
  apply Std.le_antisymm (upper _)
  rw [← exactSecant]
  exact supporting_secant k _ _ (hk _).1 (hk _).2

theorem ambientProfile_convex {knot : R → Int} (hk : IsKnotIndex knot)
    (x y t : R) (ht : 0 ≤ t) (h₁ : t ≤ 1) :
    ambientProfile knot (t*x + (1-t)*y) ≤
      t * ambientProfile knot x + (1-t) * ambientProfile knot y := by
  let j := knot (t*x + (1-t)*y)
  have hx := OrderedRing.mul_le_mul_of_nonneg_left
    (supporting_secant j (knot x) x (hk x).1 (hk x).2) ht
  have hy := OrderedRing.mul_le_mul_of_nonneg_left
    (supporting_secant j (knot y) y (hk y).1 (hk y).2) (OrderedAdd.sub_nonneg_iff.mpr h₁)
  change ambientSecant j (t*x + (1-t)*y) ≤
    t * ambientSecant (knot x) x + (1-t) * ambientSecant (knot y) y
  simp only [ambientSecant] at hx hy ⊢
  grind

def ambientEnergy (knot : R → Int) (p : AmbientPoint R) : R :=
  ambientProfile knot (2*p.x-p.z) + ambientProfile knot (2*p.y-p.z) +
    ambientProfile knot p.z + ambientProfile knot (-2*p.x-2*p.y+p.z) +
    (p.x^2 + p.y^2 + p.z^2)

theorem ambientEnergy_cast {knot : R → Int} (hk : IsKnotIndex knot) (p : P) :
    ambientEnergy knot (latticeCast p) = (E p : R) := by
  simp only [ambientEnergy, E, sqNorm, Ring.intCast_add, Ring.intCast_pow, latticeCast]
  rw [← ambientProfile_cast hk (l₁ p), ← ambientProfile_cast hk (l₂ p),
    ← ambientProfile_cast hk (l₃ p), ← ambientProfile_cast hk (l₄ p)]
  simp only [l₁, l₂, l₃, l₄, Ring.intCast_mul, Ring.intCast_sub, Ring.intCast_add,
    Ring.intCast_neg, cast_two]

def affineBlend (t : R) (p q : AmbientPoint R) : AmbientPoint R :=
  ⟨t*p.x + (1-t)*q.x, t*p.y + (1-t)*q.y, t*p.z + (1-t)*q.z⟩

def squaredDistance (p q : AmbientPoint R) : R :=
  (p.x-q.x)^2 + (p.y-q.y)^2 + (p.z-q.z)^2

/-- This is the strong Jensen inequality for the continuous interpolated potential.
The Jensen correction is `t * (1 - t)` times the squared distance. -/
theorem ambientEnergy_stronglyConvex {knot : R → Int} (hk : IsKnotIndex knot)
    (p q : AmbientPoint R) (t : R) (ht : 0 ≤ t) (h₁ : t ≤ 1) :
    ambientEnergy knot (affineBlend t p q) + t*(1-t)*squaredDistance p q ≤
      t*ambientEnergy knot p + (1-t)*ambientEnergy knot q := by
  have h₁' := ambientProfile_convex hk (2*p.x-p.z) (2*q.x-q.z) t ht h₁
  have h₂ := ambientProfile_convex hk (2*p.y-p.z) (2*q.y-q.z) t ht h₁
  have h₃ := ambientProfile_convex hk p.z q.z t ht h₁
  have h₄ := ambientProfile_convex hk (-2*p.x-2*p.y+p.z) (-2*q.x-2*q.y+q.z) t ht h₁
  simp only [ambientEnergy, affineBlend, squaredDistance]
  grind

end OrderedRing

theorem ratKnotIndex : IsKnotIndex (fun x : Rat => (x/2).floor) := by
  intro x
  have hl := Rat.floor_le (x/2)
  have hr := Rat.lt_floor_add_one (x/2)
  change ((2*(x/2).floor : Int) : Rat) ≤ x ∧ x ≤ ((2*(x/2).floor+2 : Int) : Rat)
  push_cast at hr ⊢
  constructor <;> grind

end ReeveTails
