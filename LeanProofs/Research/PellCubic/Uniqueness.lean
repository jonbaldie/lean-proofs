import LeanProofs.Research.PellCubic.Grid
import LeanProofs.Research.PellCubic.Local

namespace PellCubic

private def spike (y c x : Int) := if x = y then c else 0

private theorem sum_spike (m : Nat) (y c : Int) :
    gridSum m (spike y c) = if -(m : Int) ≤ y ∧ y ≤ m then c else 0 := by
  induction m with
  | zero => simp [spike]; split <;> split <;> omega
  | succ n ih =>
    rw [gridSum_succ, ih]
    simp only [spike, Int.natCast_succ]
    split <;> split <;> split <;> split <;> omega

private theorem five_sum (m : Nat) (r k : Int) (hk : 0 < k) (hkr : k < r)
    (hm : r ≤ (m : Int)) (f : Int → Int)
    (hs : ∀ x ∈ grid m, x ≠ 0 → x ≠ r → x ≠ -r → x ≠ k → x ≠ -k → f x = 0) :
    gridSum m f = f 0 + f r + f (-r) + f k + f (-k) := by
  have H : gridSum m f = gridSum m (fun x =>
      spike 0 (f 0) x + spike r (f r) x + spike (-r) (f (-r)) x +
      spike k (f k) x + spike (-k) (f (-k)) x) := by
    apply total_congr (grid m)
    intro x hx
    by_cases h₀ : x = 0
    · subst x
      simp [spike, show (0 : Int) ≠ r by omega, show (0 : Int) ≠ -r by omega,
        show (0 : Int) ≠ k by omega, show (0 : Int) ≠ -k by omega]
    by_cases h₁ : x = r
    · subst x
      simp [spike, h₀, show r ≠ -r by omega, show r ≠ k by omega, show r ≠ -k by omega]
    by_cases h₂ : x = -r
    · subst x
      simp [spike, h₀, h₁, show -r ≠ k by omega, show -r ≠ -k by omega]
    by_cases h₃ : x = k
    · subst x
      simp [spike, h₀, h₁, h₂, show k ≠ -k by omega]
    by_cases h₄ : x = -k
    · subst x
      simp [spike, h₀, h₁, h₂, h₃]
    · simp [spike, h₀, h₁, h₂, h₃, h₄, hs x hx h₀ h₁ h₂ h₃ h₄]
  rw [H]
  simp only [gridSum_add, sum_spike]
  repeat' split <;> omega

private theorem central_five (r k z A B C D : Int) (hk : 0 < k)
    (hz : z + A + B + C + D = 0)
    (h₁ : r*A-r*B+k*C-k*D = 0)
    (h₂ : r^2*A+r^2*B+k^2*C+k^2*D = 0)
    (hi : A-B = 0) (his : A+B = 0) :
    z = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hA : A = 0 := by omega
  have hB : B = 0 := by omega
  subst A B
  have hodd := (Int.mul_eq_zero.mp (show k*(C-D) = 0 by grind)).resolve_left (by omega)
  have heven := (Int.mul_eq_zero.mp (show (k*k)*(C+D) = 0 by grind)).resolve_left
    (show k*k ≠ 0 by have := Int.mul_pos hk hk; omega)
  omega

private theorem outer_five (r k z A B C D : Int) (hk : 0 < k) (hkr : k < r)
    (hz : z + A + B + C + D = 0)
    (h₁ : r*A-r*B+k*C-k*D = 0)
    (h₂ : r^2*A+r^2*B+k^2*C+k^2*D = 0)
    (hi : A-B+C-D = 0) (his : A+B+C+D = 0) :
    z = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hC : C = -A := by omega
  have hD : D = -B := by omega
  subst C D
  have hodd := (Int.mul_eq_zero.mp (show (r-k)*(A-B) = 0 by grind)).resolve_left (by omega)
  have heven := (Int.mul_eq_zero.mp (show ((r-k)*(r+k))*(A+B) = 0 by grind)).resolve_left
    (show (r-k)*(r+k) ≠ 0 by have := Int.mul_pos (show 0 < r-k by omega) (show 0 < r+k by omega); omega)
  omega

theorem fiveSite_unique (m : Nat) (r k : Int) (u w : Int → Int) (hk : 0 < k)
    (hkr : k < r) (hm : r ≤ (m : Int))
    (hs : ∀ x ∈ grid m, x ≠ 0 → x ≠ r → x ≠ -r → x ≠ k → x ≠ -k → u x = w x)
    (h₀ : moment m 0 u = moment m 0 w) (h₁ : moment m 1 u = moment m 1 w)
    (h₂ : moment m 2 u = moment m 2 w)
    (ha : gridSum m (fun x => rootIndex r x*u x) = gridSum m (fun x => rootIndex r x*w x))
    (haa : gridSum m (fun x => (rootIndex r x)^2*u x) = gridSum m (fun x => (rootIndex r x)^2*w x)) :
    ∀ x ∈ grid m, u x = w x := by
  let v := fun x => u x - w x
  have eval (p : Int → Int)
      (hp : gridSum m (fun x => p x*u x) = gridSum m (fun x => p x*w x)) :
      p 0*v 0 + p r*v r + p (-r)*v (-r) + p k*v k + p (-k)*v (-k) = 0 := by
    rw [← five_sum m r k hk hkr hm (fun x => p x * v x) (fun x hx hz hr hn hk' hn' => by
      simp [v, hs x hx hz hr hn hk' hn'])]
    unfold v
    have hsub : (fun x => p x*(u x - w x)) =
      fun x => p x*u x + (-1)*(p x*w x) := by funext; grind
    rw [hsub, gridSum_add, gridSum_smul, hp]
    grind
  have h0 := eval (· ^ 0) h₀
  have h1 := eval (· ^ 1) h₁
  have h2 := eval (· ^ 2) h₂
  have hi := eval (rootIndex r) ha
  have his := eval (fun x => (rootIndex r x)^2) haa
  simp at h0 h1 h2
  have hz : rootIndex r 0 = 0 := by simp [rootIndex]; omega
  have hr : rootIndex r r = 1 := by simp [rootIndex, show r < 2*r by omega]
  have hr' : rootIndex r (-r) = -1 := by simp [rootIndex, show ¬r < 2*(-r) by omega,
    show 2*(-r) < -r by omega]
  rw [hz, hr, hr'] at hi his
  have hw : v 0 = 0 ∧ v r = 0 ∧ v (-r) = 0 ∧ v k = 0 ∧ v (-k) = 0 := by
    by_cases hside : r < 2*k
    · have hpk : rootIndex r k = 1 := by simp [rootIndex, hside]
      have hnk : rootIndex r (-k) = -1 := by simp [rootIndex, show ¬r < 2*(-k) by omega,
        show 2*(-k) < -r by omega]
      rw [hpk, hnk] at hi his
      apply outer_five r k _ _ _ _ _ hk hkr h0 <;> grind
    · have hpk : rootIndex r k = 0 := by simp [rootIndex, hside, show ¬2*k < -r by omega]
      have hnk : rootIndex r (-k) = 0 := by simp [rootIndex, show ¬r < 2*(-k) by omega,
        show ¬2*(-k) < -r by omega]
      rw [hpk, hnk] at hi his
      apply central_five r k _ _ _ _ _ hk h0 <;> grind
  simp only [v, Int.sub_eq_zero] at hw
  intro x hx
  by_cases h₀ : x = 0
  · exact h₀ ▸ hw.1
  by_cases h₁ : x = r
  · exact h₁ ▸ hw.2.1
  by_cases h₂ : x = -r
  · exact h₂ ▸ hw.2.2.1
  by_cases h₃ : x = k
  · exact h₃ ▸ hw.2.2.2.1
  by_cases h₄ : x = -k
  · exact h₄ ▸ hw.2.2.2.2
  exact hs x hx h₀ h₁ h₂ h₃ h₄

end PellCubic
