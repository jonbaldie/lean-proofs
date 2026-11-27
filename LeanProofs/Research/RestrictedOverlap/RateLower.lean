import LeanProofs.Research.RestrictedOverlap.Lower
import LeanProofs.Research.RestrictedOverlap.Arithmetic

namespace RestrictedOverlap

/-- For m candidate positions, at most 2b are lost at the edges.
E bounds the number of words discarded for collisions. -/
private theorem deficit_estimate (n m b w v X E A : Nat)
    (hhalf : n ≤ 2*m) (error : m*E ≤ X)
    (achieved : (m-2*b)*w*(X-E) ≤ v*(m*A)) :
    n*(w*X-v*A) ≤ 2*(2*b+1)*w*X := by
  let r := m-2*b
  have fits : r ≤ m := Nat.sub_le ..
  have retained : r*w*X ≤ v*(m*A) + r*w*E := calc
    _ ≤ r*w*((X-E)+E) := Nat.mul_le_mul_left _ (by omega)
    _ = r*w*(X-E)+r*w*E := Nat.mul_add ..
    _ ≤ _ := Nat.add_le_add_right achieved _
  have collision : r*w*E ≤ w*X := calc
    _ = w*(r*E) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ fits) error)
  have cap : m*(w*X) ≤ m*(v*A)+(2*b+1)*(w*X) := calc
    _ ≤ (r+2*b)*(w*X) := Nat.mul_le_mul_right _ (by dsimp [r]; omega)
    _ = r*w*X+(2*b)*(w*X) := by grind
    _ ≤ (v*(m*A)+w*X)+(2*b)*(w*X) :=
      Nat.add_le_add_right (Nat.le_trans retained (Nat.add_le_add_left collision _)) _
    _ = _ := by grind
  have gap : m*(w*X-v*A) ≤ (2*b+1)*(w*X) := by rw [Nat.mul_sub]; omega
  calc
    _ ≤ (2*m)*(w*X-v*A) := Nat.mul_le_mul_right _ hhalf
    _ ≤ 2*((2*b+1)*(w*X)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ gap
    _ = _ := by ac_rfl

theorem rate_lower_of_power (S : Packing D) {q n b : Nat} (hn : 2 ≤ n)
    (hq : n^3 ≤ q^(n/2)) (hb : ∀ d ∈ D, d ≤ b) :
    ∃ C : Word q → Bool, Safe D n C ∧
      n*(weight S.bits S.period*q^n - S.period*size q n C) ≤
        2*(2*b+1)*weight S.bits S.period*q^n := by
  let k := n/2
  let m := n-k+1
  have hk : k ≤ n := by dsimp [k]; omega
  have hm : m ≤ n := by dsimp [m,k]; omega
  have hhalf : n ≤ 2*m := by dsimp [m,k]; omega
  obtain ⟨C,hc,achieved⟩ := finite_lower_exact S q n k b hk hb
  refine ⟨C,hc,deficit_estimate n m b _ _ _ _ _ hhalf ?_ achieved⟩
  have pairs : m*(m-1)/2 ≤ m*m :=
    Nat.le_trans (Nat.div_le_self ..) (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  calc
    m*((m*(m-1)/2)*q^(n-k)) ≤ m*((m*m)*q^(n-k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pairs)
    _ = m^3*q^(n-k) := by grind
    _ ≤ n^3*q^(n-k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3)
    _ ≤ q^k*q^(n-k) := Nat.mul_le_mul_right _ hq
    _ = q^n := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]

/-- A half-length factor gives relative error at most (4b+2)/n,
uniformly over the period of the packing and the alphabet size. -/
theorem rate_lower (S : Packing D) {q n b : Nat} (hq : 2 ≤ q) (hn : 128 ≤ n)
    (hb : ∀ d ∈ D, d ≤ b) :
    ∃ C : Word q → Bool, Safe D n C ∧
      n*(weight S.bits S.period*q^n - S.period*size q n C) ≤
        2*(2*b+1)*weight S.bits S.period*q^n :=
  rate_lower_of_power S (by omega) (cube_le_half_power hq hn) hb

end RestrictedOverlap
