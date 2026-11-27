import Lean

namespace LeanProofs.Research.SevenReadingStability

structure Readings where
  m3 : Int
  m2 : Int
  m1 : Int
  c : Int
  p1 : Int
  p2 : Int
  p3 : Int

def bounded (b x : Int) : Prop := -b ≤ x ∧ x ≤ b

def peak (M : Int) (x : Readings) : Prop :=
  bounded M x.m3 ∧ bounded M x.m2 ∧ bounded M x.m1 ∧
  bounded M x.c ∧ bounded M x.p1 ∧ bounded M x.p2 ∧ bounded M x.p3

def outputsBounded (A D : Int) (x : Readings) : Prop :=
  bounded D (A*x.m2 + x.m3 - x.m1) ∧
  bounded D (A*x.m1 + x.m2 - x.c) ∧
  bounded D (A*x.c + x.m1 - x.p1) ∧
  bounded D (A*x.p1 + x.c - x.p2) ∧
  bounded D (A*x.p2 + x.p1 - x.p3)

theorem elimination (A M D u v : Int) (hA : 3 ≤ A)
    (h0 : A*M-u ≤ D)
    (h1 : A*u+2*M-v ≤ 2*D)
    (h2 : A*v+u-2*M ≤ 2*D) :
    (A^3+3*A-2)*M ≤ (A^2+2*A+3)*D := by
  have hsq : 0 ≤ A*A := Int.mul_nonneg (by omega) (by omega)
  have hnon : 0 ≤ A^2+1 := by grind
  have hnonA : 0 ≤ A := by omega
  have t0 := Int.mul_le_mul_of_nonneg_left h0 hnon
  have t1 := Int.mul_le_mul_of_nonneg_left h1 hnonA
  grind

theorem positive_center (A M D : Int) (x : Readings) (hA : 3 ≤ A)
    (hp : peak M x) (ho : outputsBounded A D x) (hc : x.c = M) :
    (A^3+3*A-2)*M ≤ (A^2+2*A+3)*D := by
  rcases hp with ⟨hm3, hm2, hm1, hcc, hp1, hp2, hp3⟩
  rcases ho with ⟨o1, o2, o3, o4, o5⟩
  apply elimination A M D (x.p1-x.m1) (x.p2+x.m2) hA
  · dsimp [bounded] at o3
    grind
  · dsimp [bounded] at o2 o4
    grind
  · dsimp [bounded] at o1 o5 hm3 hp3
    grind

def flip (x : Readings) : Readings := ⟨-x.m3, -x.m2, -x.m1, -x.c, -x.p1, -x.p2, -x.p3⟩

theorem stability (A M D : Int) (x : Readings) (hA : 3 ≤ A)
    (hp : peak M x) (ho : outputsBounded A D x)
    (hc : x.c = M ∨ x.c = -M) :
    (A^3+3*A-2)*M ≤ (A^2+2*A+3)*D := by
  rcases hc with hc | hc
  · exact positive_center A M D x hA hp ho hc
  · apply positive_center A M D (flip x) hA
    · simp only [peak, bounded, flip] at hp ⊢
      grind
    · simp only [outputsBounded, bounded, flip] at ho ⊢
      grind
    · simp [flip, hc]

def witness (A : Int) : Readings :=
  ⟨-(A^2+2*A+3), A^2+5, -(A^2+1), A^2+2*A+3,
    A^2+1, A^2+5, A^2+2*A+3⟩

theorem witness_peak (A : Int) (hA : 3 ≤ A) :
    peak (A^2+2*A+3) (witness A) := by
  simp only [peak, bounded, witness]
  have : 0 ≤ A*A := Int.mul_nonneg (by omega) (by omega)
  grind

theorem witness_outputs (A : Int) (hA : 3 ≤ A) :
    outputsBounded A (A^3+3*A-2) (witness A) := by
  simp only [outputsBounded, bounded, witness]
  have hmul : 0 ≤ (A-3)*(A^2+3*A+1) := by
    apply Int.mul_nonneg
    · omega
    · have hsq : 0 ≤ A*A := Int.mul_nonneg (by omega) (by omega)
      grind
  grind

theorem witness_equality (A : Int) :
    (A^3+3*A-2)*(A^2+2*A+3) =
      (A^2+2*A+3)*(A^3+3*A-2) := by
  exact Int.mul_comm _ _

theorem witness_sharp (A : Int) (hA : 3 ≤ A) :
    peak (A^2+2*A+3) (witness A) ∧
    outputsBounded A (A^3+3*A-2) (witness A) ∧
    (witness A).c = A^2+2*A+3 ∧
    (A^3+3*A-2)*(A^2+2*A+3) =
      (A^2+2*A+3)*(A^3+3*A-2) := by
  exact ⟨witness_peak A hA, witness_outputs A hA, rfl, witness_equality A⟩

theorem example_three :
    peak 18 (witness 3) ∧ outputsBounded 3 34 (witness 3) ∧
    (witness 3).c = 18 ∧ 34*18 = (18:Int)*34 := by
  have h := witness_sharp 3 (by omega)
  exact h

end LeanProofs.Research.SevenReadingStability
