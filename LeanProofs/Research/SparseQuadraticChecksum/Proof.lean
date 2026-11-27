import Lean

namespace LeanProofs.Research.SparseQuadraticChecksum

def Invisible (p q m x y z : Int) : Prop :=
  x + y + z = 0 ∧ p*y + (p+q)*z = 0 ∧
    m ∣ p*p*y + (p+q)*(p+q)*z

theorem primitive_line (p q u v x y z : Int)
    (hbez : u*p + v*q = 1)
    (hs : x+y+z = 0) (hl : p*y+(p+q)*z = 0) :
    x = q*(u*z+v*x) ∧ y = -(p+q)*(u*z+v*x) ∧
      z = p*(u*z+v*x) := by
  have hrel : p*x = q*z := by grind
  constructor
  · grind
  constructor <;> grind

theorem quadratic_identity (p q t : Int) :
    p*p*(-(p+q)*t) + (p+q)*(p+q)*(p*t) = p*q*(p+q)*t := by
  grind

theorem invisible_iff (p q m u v x y z : Int)
    (hbez : u*p + v*q = 1) :
    Invisible p q m x y z ↔
      ∃ t : Int, x = q*t ∧ y = -(p+q)*t ∧ z = p*t ∧
        m ∣ p*q*(p+q)*t := by
  constructor
  · rintro ⟨hs, hl, hquad⟩
    obtain ⟨hx, hy, hz⟩ := primitive_line p q u v x y z hbez hs hl
    refine ⟨u*z+v*x, hx, hy, hz, ?_⟩
    have heq : p*p*y + (p+q)*(p+q)*z =
        p*q*(p+q)*(u*z+v*x) := by grind
    rwa [heq] at hquad
  · rintro ⟨t, rfl, rfl, rfl, hdiv⟩
    refine ⟨?_, ?_, ?_⟩
    · grind
    · grind
    · rwa [quadratic_identity]

theorem factorized_obstruction (d k c a b t : Int)
    (hd : d ≠ 0) (hbez : a*c + b*k = 1) :
    d*k ∣ d*c*t ↔ k ∣ t := by
  constructor
  · rintro ⟨w, hw⟩
    have hct : c*t = k*w := by
      apply Int.eq_of_mul_eq_mul_left hd
      grind
    refine ⟨a*w+b*t, ?_⟩
    grind
  · rintro ⟨w, rfl⟩
    refine ⟨c*w, ?_⟩
    grind

theorem power_of_two_obstruction (n : Nat) (t : Int) :
    Invisible 1 1 (2 * (2 : Int)^n) t (-2*t) t ↔ (2 : Int)^n ∣ t := by
  have h := factorized_obstruction 2 ((2 : Int)^n) 1 1 0 t (by omega) (by simp)
  have hid : Invisible 1 1 (2 * (2 : Int)^n) t (-2*t) t ↔
      2 * (2 : Int)^n ∣ 2*1*t := by
    simp only [Invisible]
    have h1 : t + -2*t + t = 0 := by grind
    have h2 : (1 : Int)*(-2*t) + (1+1)*t = 0 := by grind
    have h3 : (1 : Int)*1*(-2*t) + (1+1)*(1+1)*t = 2*1*t := by grind
    rw [h1, h2, h3]
    simp
  exact hid.trans h

end LeanProofs.Research.SparseQuadraticChecksum
