import LeanProofs.Research.RollSpectrum.CellMatrix

namespace RollSpectrum.Damping
open Cells Lean.Grind Std

variable {K : Type u} [CommRing K]

/-- A common scalar multiplies the complete state, not just the roll angle. -/
def dilate (a : K) (M : Mat K) : Mat K := ⟨a*M.a, a*M.b, a*M.c, a*M.d⟩

def shear (g : K) : Mat K := ⟨1, 0, g, 1⟩

/-- In the damped coordinates (angle, angular velocity), relative damping g subtracts
    g times angle from the transformed velocity. -/
def damp (g a : K) (M : Mat K) : Mat K :=
  dilate a (((shear (-g)).mul M).mul (shear g))

private theorem shear_cancel (g : K) : (shear g).mul (shear (-g)) = Mat.one := by
  apply Mat.ext_mat <;> simp only [shear, Mat.mul, Mat.one] <;> grind

private theorem dilate_mul (a b : K) (A B : Mat K) :
    (dilate a A).mul (dilate b B) = dilate (a*b) (A.mul B) := by
  apply Mat.ext_mat <;> simp only [dilate, Mat.mul] <;> grind

theorem damp_mul (g a b : K) (A B : Mat K) :
    (damp g a A).mul (damp g b B) = damp g (a*b) (A.mul B) := by
  simp only [damp, dilate_mul, Mat.mul_assoc]
  rw [← Mat.mul_assoc (shear g) (shear (-g)), shear_cancel, Mat.one_mul]

@[simp] theorem damp_one (g : K) : damp g 1 Mat.one = Mat.one := by
  apply Mat.ext_mat <;> simp only [damp, dilate, shear, Mat.mul, Mat.one] <;> grind

theorem damp_trace (g a : K) (A : Mat K) : (damp g a A).trace = a*A.trace := by
  simp only [damp, dilate, Mat.trace, Mat.mul, shear]; grind

theorem damp_det (g a : K) (A : Mat K) : (damp g a A).det = a^2*A.det := by
  simp only [damp, dilate, Mat.det, Mat.mul, shear]; grind

def run (f : α → Mat K) : List α → Mat K
  | [] => Mat.one
  | x :: xs => (run f xs).mul (f x)

/-- A whole schedule is attenuated once per physical cell, regardless of the macro encoding. -/
theorem run_damped (g a : K) (f : α → Mat K) (w : List α) :
    run (fun x => damp g a (f x)) w = damp g (a^w.length) (run f w) := by
  induction w with
  | nil => simp [run, Semiring.pow_zero]
  | cons x xs ih => simp only [run, List.length_cons, ih, damp_mul, Semiring.pow_succ]

theorem repeat_damped (g a : K) (M : Mat K) (p : Nat) :
    (damp g a M).pow p = damp g (a^p) (M.pow p) := by
  induction p with
  | zero => simp only [Mat.pow_zero, Semiring.pow_zero, damp_one]
  | succ p ih => rw [Mat.pow_succ, ih, damp_mul, ← Mat.pow_succ, Semiring.pow_succ]; congr 1; grind

theorem trace_after_cycles (g a : K) (f : α → Mat K) (w : List α) (p : Nat) :
    ((run (fun x => damp g a (f x)) w).pow p).trace = (a^w.length)^p * ((run f w).pow p).trace := by
  rw [run_damped, repeat_damped, damp_trace]

theorem eigen_damped (g a e : K) {M : Mat K} {v : K × K}
    (hv : M.act v = Mat.scale e v) :
    (damp g a M).act ((shear (-g)).act v) = Mat.scale (a*e) ((shear (-g)).act v) := by
  have hx : ∀ (c : K) (A : Mat K) (u : K × K), (dilate c A).act u = Mat.scale c (A.act u) := by
    intro c A u; apply Prod.ext <;> simp only [dilate, Mat.act, Mat.scale] <;> grind
  rw [damp, hx, Mat.act_mul, ← Mat.act_mul (shear g), shear_cancel, Mat.act_one,
    Mat.act_mul, hv, Mat.act_scale]
  apply Prod.ext <;> simp only [Mat.scale] <;> grind

theorem shear_preserves_nonzero (g : K) {v : K × K} (h : v ≠ (0,0)) :
    (shear (-g)).act v ≠ (0,0) := by
  intro hv
  apply h
  have e := congrArg (Mat.act (shear g)) hv
  rw [← Mat.act_mul, shear_cancel, Mat.act_one] at e
  simpa [Mat.act, shear, Semiring.mul_zero, Semiring.add_zero] using e

theorem periodic_attenuation (g a : K) {M : Mat K} {p : Nat} (h : M.pow p = Mat.one) :
    ∀ v, ((damp g a M).pow p).act v = Mat.scale (a^p) v := by
  intro v
  rw [repeat_damped, h]
  apply Prod.ext <;> simp only [damp, dilate, Mat.scale, Mat.act, Mat.mul, Mat.one, shear] <;> grind

section Eigen
variable {F : Type u} [Field F]

/-- A characteristic root yields an actual nonzero initial angle/velocity vector. -/
theorem has_mode {M : Mat F} {e : F} (he : e^2 - M.trace*e + M.det = 0) :
    ∃ v : F × F, v ≠ (0,0) ∧ M.act v = Mat.scale e v := by
  simp only [Mat.trace, Mat.det] at he
  by_cases hb : M.b = 0
  · by_cases hc : M.c = 0
    · have hh : (e-M.a)*(e-M.d) = 0 := by grind
      by_cases ha : e = M.a
      · refine ⟨(1,0), ?_, ?_⟩
        · intro h; have := congrArg Prod.fst h; exact Field.zero_ne_one (Eq.symm this)
        · apply Prod.ext <;> simp only [Mat.act, Mat.scale] <;> grind
      · have hz : e-M.a ≠ 0 := by grind
        have hinv := Field.inv_mul_cancel hz
        have hd : e-M.d = 0 := by
          have lock := congrArg (fun x => (e-M.a)⁻¹*x) hh
          simpa only [← Semiring.mul_assoc, hinv, Semiring.one_mul, Semiring.mul_zero] using lock
        refine ⟨(0,1), ?_, ?_⟩
        · intro h; have := congrArg Prod.snd h; exact Field.zero_ne_one (Eq.symm this)
        · apply Prod.ext <;> simp only [Mat.act, Mat.scale] <;> grind
    · refine ⟨(e-M.d,M.c), fun h => hc (congrArg Prod.snd h), ?_⟩
      apply Prod.ext <;> simp only [Mat.act, Mat.scale] <;> grind
  · refine ⟨(M.b,e-M.a), fun h => hb (congrArg Prod.fst h), ?_⟩
    apply Prod.ext <;> simp only [Mat.act, Mat.scale] <;> grind

/-- If the primitive factor has trace -(l+1/l), then the physical cycle -M²
    has a persistent mode of magnitude a*l² even in the damped coordinates. -/
theorem expanded_mode (g a : F) {M : Mat F} {l : F} (hl : l ≠ 0)
    (hd : M.det = 1) (ht : M.trace = -(l + l⁻¹)) :
    ∃ v : F × F, v ≠ (0,0) ∧ ∀ j : Nat,
      ((damp g a (M.pow 2).neg).pow j).act v = Mat.scale ((-(a*l^2))^j) v := by
  have cancel := Field.inv_mul_cancel hl
  obtain ⟨v,hv,ev⟩ := has_mode (M := M) (e := -l) (by rw [hd, ht]; grind)
  have ev2 := Mat.act_pow_of_eigen ev 2
  have neg_ev : (M.pow 2).neg.act v = Mat.scale (-(l^2)) v := by
    have h1 := congrArg Prod.fst ev2
    have h2 := congrArg Prod.snd ev2
    apply Prod.ext <;> simp only [Mat.act, Mat.scale, Mat.neg] at * <;> grind
  refine ⟨(shear (-g)).act v, shear_preserves_nonzero g hv, fun j => ?_⟩
  apply Mat.act_pow_of_eigen
  simpa only [Ring.mul_neg] using eigen_damped g a _ neg_ev

end Eigen
end RollSpectrum.Damping
