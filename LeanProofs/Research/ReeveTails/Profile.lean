import Std

namespace ReeveTails

open Lean.Grind Std

def G (s : Int) : Int :=
  if s % 2 = 0 then s^4 else s^4 + 6*s^2 + 1

def slope (j : Int) : Int :=
  32*j^3 + 48*j^2 + 32*j + 8

def sec (j s : Int) : Int :=
  (2*j)^4 + slope j * (s - 2*j)

def gap (j s : Int) : Int :=
  G s - sec j s

theorem slope_twice (j : Int) : 2 * slope j = (2*j+2)^4 - (2*j)^4 := by
  unfold slope
  grind

theorem slope_eq_div (j : Int) : slope j = ((2*j+2)^4 - (2*j)^4) / 2 := by
  rw [← slope_twice]
  omega

theorem G_nonneg (s : Int) : 0 ≤ G s := by
  have hsq : 0 ≤ s^2 := OrderedRing.sq_nonneg
  have hquartic : 0 ≤ s^4 := by
    have heq : s^4 = s^2 * s^2 := by grind
    rw [heq]
    exact Int.mul_nonneg hsq hsq
  unfold G
  split <;> omega

theorem G_even (s : Int) : G (-s) = G s := by
  have hp : (-s) % 2 = s % 2 := by omega
  have hsq : (-s)^2 = s^2 := by grind
  have hquartic : (-s)^4 = s^4 := by grind
  simp only [G, hp, hsq, hquartic]

theorem gap_eq_zero (j s : Int) (hl : 2*j ≤ s) (hr : s ≤ 2*j+2) : gap j s = 0 := by
  have hs : s = 2*j ∨ s = 2*j+1 ∨ s = 2*j+2 := by omega
  rcases hs with rfl | rfl | rfl
  · simp [gap, G, sec, show (2*j) % 2 = 0 by omega]
  · simp only [gap, G, ite_eq_right (show (2*j+1) % 2 ≠ 0 by omega), sec, slope]
    grind
  · simp only [gap, G, ite_eq_left (show (2*j+2) % 2 = 0 by omega), sec, slope]
    grind

theorem slope_jump (j : Int) : slope j - slope (j-1) = 96*j^2 + 16 := by
  unfold slope
  grind

private theorem slope_step_nonneg (j : Int) : 0 ≤ slope (j+1) - slope j := by
  have h := slope_jump (j+1)
  rw [show j+1-1 = j by omega] at h
  have hsq : 0 ≤ (j+1)^2 := OrderedRing.sq_nonneg
  omega

private theorem sec_step (j s : Int) :
    sec (j+1) s - sec j s = (slope (j+1) - slope j) * (s-(2*j+2)) := by
  have h := slope_twice j
  unfold sec
  grind

private theorem int_forward {P : Int → Prop} {a b : Int} (hab : a ≤ b) (ha : P a)
    (step : ∀ i, a ≤ i → i < b → P i → P (i+1)) : P b := by
  have reach (n : Nat) (hn : a + (n : Int) ≤ b) : P (a + (n : Int)) := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      have h := step (a + (n : Int)) (by omega) (by omega) (ih (by omega))
      rwa [show a + (n : Int) + 1 = a + ((n+1 : Nat) : Int) by omega] at h
  have hdiff : a + ((b-a).toNat : Int) = b := by omega
  simpa only [hdiff] using reach (b-a).toNat (by omega)

private theorem sec_le_of_bracket (j k s : Int) (hl : 2*k ≤ s) (hr : s ≤ 2*k+2) :
    sec j s ≤ sec k s := by
  by_cases hj : j ≤ k
  · apply int_forward (P := fun i => sec j s ≤ sec i s) hj (Int.le_refl _)
    intro i _ hi hji
    have hn : 0 ≤ s-(2*i+2) := by omega
    have hstep := Int.mul_nonneg (slope_step_nonneg i) hn
    rw [← sec_step] at hstep
    omega
  · have hkj : k ≤ j := by omega
    apply int_forward (P := fun i => sec i s ≤ sec k s) hkj (Int.le_refl _)
    intro i hi _ hik
    have hn : s-(2*i+2) ≤ 0 := by omega
    have hstep := Int.mul_nonpos_of_nonneg_of_nonpos (slope_step_nonneg i) hn
    rw [← sec_step] at hstep
    omega

theorem gap_nonneg (j s : Int) : 0 ≤ gap j s := by
  let k := s / 2
  have hk := gap_eq_zero k s (by omega) (by omega)
  have h := sec_le_of_bracket j k s (by omega) (by omega)
  unfold gap at hk ⊢
  omega

theorem gap_ge_min_jump (j s : Int) (hs : s < 2*j ∨ 2*j+2 < s) :
    min (slope j - slope (j-1)) (slope (j+1) - slope j) ≤ gap j s := by
  rcases hs with hl | hr
  · have he := sec_step (j-1) s
    rw [show j-1+1 = j by omega] at he
    have hdiff : sec (j-1) s - sec j s = (slope j - slope (j-1)) * (2*j-s) := by
      grind
    have hnonneg := slope_step_nonneg (j-1)
    rw [show j-1+1 = j by omega] at hnonneg
    have hbound := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2*j-s by omega) hnonneg
    rw [Int.mul_one, ← hdiff] at hbound
    have hgap := gap_nonneg (j-1) s
    have hmin := Int.min_le_left (slope j - slope (j-1)) (slope (j+1) - slope j)
    unfold gap at hgap ⊢
    omega
  · have hbound := Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ s-(2*j+2) by omega) (slope_step_nonneg j)
    rw [Int.mul_one, ← sec_step] at hbound
    have hgap := gap_nonneg (j+1) s
    have hmin := Int.min_le_right (slope j - slope (j-1)) (slope (j+1) - slope j)
    unfold gap at hgap ⊢
    omega

theorem gap_eq_zero_iff (j s : Int) : gap j s = 0 ↔ 2*j ≤ s ∧ s ≤ 2*j+2 := by
  refine ⟨fun hz => ?_, fun ⟨hl, hr⟩ => gap_eq_zero j s hl hr⟩
  by_cases h : 2*j ≤ s ∧ s ≤ 2*j+2
  · exact h
  have hoff := gap_ge_min_jump j s (by omega)
  have hleft := slope_jump j
  have hright := slope_jump (j+1)
  rw [show j+1-1 = j by omega] at hright
  have hj₀ : 0 ≤ j^2 := OrderedRing.sq_nonneg
  have hj₁ : 0 ≤ (j+1)^2 := OrderedRing.sq_nonneg
  omega

theorem gap_ge_sq (N j s : Int) (hN : 4 ≤ N)
    (hj : j = N ∨ j = -3*N-1) (hs : s < 2*j ∨ 2*j+2 < s) : N^2 ≤ gap j s := by
  apply Int.le_trans _ (gap_ge_min_jump j s hs)
  apply Int.le_min.mpr
  have hright := slope_jump (j+1)
  rw [show (j+1)-1 = j by omega] at hright
  rw [slope_jump, hright]
  have hjump : ∀ t : Int, N ≤ t ∨ N ≤ -t → N^2 ≤ 96*t^2 + 16 := by
    intro t ht
    have hNN : 0 ≤ N := by omega
    have hsquare : N^2 ≤ t^2 := by
      rcases ht with ht | ht
      · have h := Int.mul_le_mul_of_nonneg_right ht hNN
        have h' := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ t by omega)
        grind
      · have h := Int.mul_le_mul_of_nonneg_right ht hNN
        have h' := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ -t by omega)
        grind
    have hsq : 0 ≤ t^2 := OrderedRing.sq_nonneg
    omega
  exact ⟨hjump j (by omega), hjump (j+1) (by omega)⟩

def secRat (j : Int) (x : Rat) : Rat :=
  ((2*j)^4 : Int) + (slope j : Rat) * (x - (2*j : Int))

theorem secRat_intCast (j s : Int) : secRat j (s : Rat) = (sec j s : Rat) := by
  simp [secRat, sec]

def profileEpi (x y : Rat) : Prop :=
  ∀ j : Int, secRat j x ≤ y

theorem profileEpi_intCast (s : Int) (y : Rat) :
    profileEpi (s : Rat) y ↔ (G s : Rat) ≤ y := by
  have support (j : Int) : sec j s ≤ G s := by
    have h := gap_nonneg j s
    unfold gap at h
    omega
  constructor
  · intro h
    let k := s / 2
    have hk := gap_eq_zero k s (by omega) (by omega)
    have hG : G s = sec k s := by unfold gap at hk; omega
    simpa only [hG, secRat_intCast] using h k
  · intro h j
    rw [secRat_intCast]
    exact Rat.le_trans (Rat.intCast_le_intCast.mpr (support j)) h

theorem secRat_le_of_bracket (j k : Int) (x : Rat)
    (hl : ((2*k : Int) : Rat) ≤ x) (hr : x ≤ ((2*k+2 : Int) : Rat)) :
    secRat j x ≤ secRat k x := by
  have knot (s : Int) (hs₁ : 2*k ≤ s) (hs₂ : s ≤ 2*k+2) :
      secRat j (s : Rat) ≤ secRat k (s : Rat) := by
    simp only [secRat_intCast, Rat.intCast_le_intCast]
    have h := gap_nonneg j s
    have he := gap_eq_zero k s hs₁ hs₂
    unfold gap at h he
    omega
  let l : Rat := ((2*k : Int) : Rat)
  let r : Rat := ((2*k+2 : Int) : Rat)
  have hlx : l ≤ x := hl
  have hxr : x ≤ r := hr
  have hrl : r = l+2 := by simp [r, l]
  have h1 : secRat j l ≤ secRat k l := knot (2*k) (by omega) (by omega)
  have h2 : secRat j r ≤ secRat k r := knot (2*k+2) (by omega) (by omega)
  have h1' := Rat.mul_le_mul_of_nonneg_left h1 (show 0 ≤ r-x by grind)
  have h2' := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ x-l by grind)
  clear h1 h2 hl hr hlx hxr
  simp only [secRat] at h1' h2' ⊢
  grind

def profileRat (x : Rat) : Rat :=
  secRat (x/2).floor x

private theorem profileRat_bracket (x : Rat) :
    ((2*(x/2).floor : Int) : Rat) ≤ x ∧ x ≤ ((2*(x/2).floor+2 : Int) : Rat) := by
  have hl := Rat.floor_le (x/2)
  have hr := Rat.lt_floor_add_one (x/2)
  push_cast at hr ⊢
  constructor <;> grind

theorem profileEpi_iff (x y : Rat) : profileEpi x y ↔ profileRat x ≤ y := by
  constructor
  · intro h
    exact h (x/2).floor
  · intro h j
    obtain ⟨hl, hr⟩ := profileRat_bracket x
    exact Rat.le_trans (secRat_le_of_bracket j _ x hl hr) h

theorem profileRat_intCast (s : Int) : profileRat (s : Rat) = (G s : Rat) := by
  have hlo := (profileEpi_intCast s _).mp ((profileEpi_iff _ _).mpr (Rat.le_refl))
  have hhi := (profileEpi_iff _ _).mp ((profileEpi_intCast s _).mpr (Rat.le_refl))
  exact Rat.le_antisymm hhi hlo

theorem profileRat_eq_secRat (j : Int) (x : Rat)
    (hl : ((2*j : Int) : Rat) ≤ x) (hr : x ≤ ((2*j+2 : Int) : Rat)) :
    profileRat x = secRat j x := by
  have h : profileEpi x (secRat j x) := fun k => secRat_le_of_bracket k j x hl hr
  exact Rat.le_antisymm ((profileEpi_iff _ _).mp h)
    (((profileEpi_iff _ _).mpr (Rat.le_refl)) j)

theorem profileEpi_convex {x y u v t : Rat} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hxy : profileEpi x y) (huv : profileEpi u v) :
    profileEpi (t*x + (1-t)*u) (t*y + (1-t)*v) := by
  intro j
  have h1 := Rat.mul_le_mul_of_nonneg_left (hxy j) ht
  have h2 := Rat.mul_le_mul_of_nonneg_left (huv j) (show 0 ≤ 1-t by grind)
  simp only [secRat] at h1 h2 ⊢
  grind

theorem profileRat_convex {x u t : Rat} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    profileRat (t*x + (1-t)*u) ≤ t*profileRat x + (1-t)*profileRat u :=
  (profileEpi_iff _ _).mp <|
    profileEpi_convex ht ht' ((profileEpi_iff _ _).mpr Rat.le_refl)
      ((profileEpi_iff _ _).mpr Rat.le_refl)

theorem profileEpi_closed {x y : Rat} (h : ¬ profileEpi x y) :
    ∃ ε : Rat, 0 < ε ∧ ∀ u v : Rat,
      (u-x).abs < ε → (v-y).abs < ε → ¬ profileEpi u v := by
  let j := (x/2).floor
  let a : Rat := slope j
  let d := secRat j x - y
  have hd : 0 < d := by
    have hn : ¬ secRat j x ≤ y := fun hle => h ((profileEpi_iff x y).mpr hle)
    dsimp [d]
    grind
  have ha : 0 ≤ a.abs := Rat.abs_nonneg
  have hp : 0 < a.abs + 2 := by grind
  let ε := d / (a.abs + 2)
  have he : 0 < ε := (Rat.lt_div_iff hp).mpr (by simpa using hd)
  have hde : ε * (a.abs + 2) = d := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  refine ⟨ε, he, fun u v hu hv huv => ?_⟩
  have hmove : -a.abs * ε ≤ a*(u-x) := by
    have habs : -a.abs ≤ a ∧ a ≤ a.abs := by
      by_cases hs : 0 ≤ a
      · rw [Rat.abs_of_nonneg hs]
        grind
      · rw [Rat.abs_of_nonpos (by grind : a ≤ 0)]
        grind
    by_cases hw : 0 ≤ u-x
    · rw [Rat.abs_of_nonneg hw] at hu
      have h₁ := Rat.mul_le_mul_of_nonneg_right habs.1 hw
      have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hu) ha
      grind
    · rw [Rat.abs_of_nonpos (by grind : u-x ≤ 0)] at hu
      have h₁ := Rat.mul_le_mul_of_nonneg_right habs.2 (show 0 ≤ -(u-x) by grind)
      have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hu) ha
      grind
  have hv' : v-y < ε := by
    by_cases hv' : 0 ≤ v-y
    · rwa [Rat.abs_of_nonneg hv'] at hv
    · grind
  have hsec : secRat j u = secRat j x + a*(u-x) := by
    unfold secRat a
    grind
  have hj := huv j
  rw [hsec] at hj
  dsimp [d] at hde
  grind

end ReeveTails
