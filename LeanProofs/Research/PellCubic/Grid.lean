import Std

namespace PellCubic

def grid : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: grid n

def gridSum (m : Nat) (f : Int → Int) : Int := ((grid m).map f).sum

def moment (m k : Nat) (u : Int → Int) : Int := gridSum m (fun x => x^k * u x)

def gridQ (r x : Int) : Int := x*(x*x-r*r)

def profile (r : Nat) (x : Int) : Int := (gridQ r x).sign

def envelope (m r : Nat) : Int := gridSum m (fun x => gridQ r x * profile r x)

def Feasible (m : Nat) (u : Int → Int) : Prop :=
  (∀ x ∈ grid m, -1 ≤ u x ∧ u x ≤ 1) ∧
    moment m 0 u = 0 ∧ moment m 1 u = 0 ∧ moment m 2 u = 0

theorem grid_mem (m : Nat) (x : Int) : x ∈ grid m ↔ -(m : Int) ≤ x ∧ x ≤ m := by
  induction m with
  | zero => simp [grid]; omega
  | succ n ih =>
    simp only [grid, List.mem_cons, ih, Int.natCast_succ]
    omega

@[simp] theorem gridSum_zero (f : Int → Int) : gridSum 0 f = f 0 := by
  simp [gridSum, grid]

theorem gridSum_succ (n : Nat) (f : Int → Int) :
    gridSum (n+1) f = f (n+1) + f (-(n+1)) + gridSum n f := by
  simp [gridSum, grid, Int.add_assoc]

theorem gridSum_add (m : Nat) (f g : Int → Int) :
    gridSum m (fun x => f x + g x) = gridSum m f + gridSum m g := by
  induction m with
  | zero => simp
  | succ n ih => simp only [gridSum_succ, ih]; omega

theorem gridSum_smul (m : Nat) (c : Int) (f : Int → Int) :
    gridSum m (fun x => c*f x) = c*gridSum m f := by
  induction m with
  | zero => simp
  | succ n ih => simp only [gridSum_succ, ih, Int.mul_add]

theorem moment_add (m k : Nat) (u v : Int → Int) :
    moment m k (fun x => u x + v x) = moment m k u + moment m k v := by
  simp only [moment, Int.mul_add, gridSum_add]

theorem moment_smul (m k : Nat) (c : Int) (u : Int → Int) :
    moment m k (fun x => c * u x) = c * moment m k u := by
  unfold moment
  rw [← gridSum_smul]
  congr 1
  funext x
  grind

theorem profile_abs (r : Nat) (x : Int) :
    gridQ r x * profile r x = ((gridQ r x).natAbs : Int) := by
  generalize hz : gridQ r x = z
  unfold profile
  rw [hz]
  by_cases hp : 0 < z
  · simp [Int.sign_eq_one_of_pos hp, Int.natAbs_of_nonneg (by omega : 0 ≤ z)]
  by_cases hn : z < 0
  · have h := Int.natAbs_of_nonneg (show 0 ≤ -z by omega)
    simp only [Int.natAbs_neg] at h
    simp [Int.sign_eq_neg_one_of_neg hn, h]
  have : z = 0 := by omega
  simp [this]

theorem profile_bounds (r : Nat) (x : Int) : -1 ≤ profile r x ∧ profile r x ≤ 1 := by
  unfold profile
  generalize gridQ r x = z
  by_cases hp : 0 < z
  · simp [Int.sign_eq_one_of_pos hp]
  by_cases hn : z < 0
  · simp [Int.sign_eq_neg_one_of_neg hn]
  have : z = 0 := by omega
  simp [this]

@[simp] theorem profile_neg (r : Nat) (x : Int) : profile r (-x) = -profile r x := by
  have h : gridQ r (-x) = -gridQ r x := by unfold gridQ; grind
  simp [profile, h, Int.sign_neg]

@[simp] theorem profile_zero (r : Nat) : profile r 0 = 0 := by simp [profile, gridQ]
@[simp] theorem profile_root (r : Nat) : profile r r = 0 := by simp [profile, gridQ]

theorem profile_inner (r : Nat) (x : Int) (hp : 0 < x) (hx : x < r) : profile r x = -1 := by
  apply Int.sign_eq_neg_one_of_neg
  have h := Int.mul_pos (show 0 < (r : Int) - x by omega) (show 0 < (r : Int) + x by omega)
  exact Int.mul_neg_of_pos_of_neg hp (by grind)

theorem profile_outer (r : Nat) (x : Int) (hx : (r : Int) < x) : profile r x = 1 := by
  apply Int.sign_eq_one_of_pos
  have h := Int.mul_pos (show 0 < x - r by omega) (show 0 < x + r by omega)
  exact Int.mul_pos (by omega) (by grind)

private theorem envelope_twice (m r : Nat) :
    let s := (m : Int)*(m+1)
    2*envelope m r = if m < r then 2*(r : Int)^2*s-s^2
      else s^2-2*(r : Int)^2*s+2*(r : Int)^2*((r : Int)^2-1) := by
  dsimp only
  induction m with
  | zero =>
    simp [envelope]
    intro he
    subst r
    decide
  | succ n ih =>
    have step : envelope (n+1) r = 2*gridQ r (n+1)*profile r (n+1) + envelope n r := by
      unfold envelope
      rw [gridSum_succ, profile_neg]
      unfold gridQ
      grind only
    rw [step]
    simp only [Int.natCast_succ]
    by_cases h : n+1 < r
    · have hin := profile_inner r (n+1) (by omega) (by omega)
      simp only [ite_eq_left h, ite_eq_left (show n < r by omega), hin, gridQ] at *
      grind only
    by_cases heq : n+1 = r
    · subst r
      have hroot := profile_root (n+1)
      simp [gridQ] at ih ⊢
      simp only [Int.natCast_succ] at hroot
      grind only
    · have hout := profile_outer r (n+1) (by omega)
      simp only [ite_eq_right h, ite_eq_right (show ¬n < r by omega), hout, gridQ] at *
      grind only

/-- Evaluate the relaxed maximum without summing over the grid. -/
theorem envelope_closed (m r : Nat) (d : Int) (hm : r ≤ m)
    (hd : (m : Int)*(m+1)-2*(r : Int)^2 = 2*d) :
    envelope m r = (r : Int)^4-(r : Int)^2 + 2*d*((r : Int)^2+d) := by
  have hs := envelope_twice m r
  dsimp only at hs
  rw [ite_eq_right (show ¬m < r by omega)] at hs
  have hsum : (m : Int)*(m+1) = 2*((r : Int)^2+d) := by omega
  rw [hsum] at hs
  grind only

theorem profile_even_moments (m r : Nat) :
    moment m 0 (profile r) = 0 ∧ moment m 2 (profile r) = 0 := by
  induction m with
  | zero => simp [moment]
  | succ n ih =>
    unfold moment at *
    simp only [gridSum_succ, profile_neg, ih.1, ih.2]
    constructor <;> grind

private theorem first_moment_all (m r : Nat) :
    moment m 1 (profile r) =
      if m < r then -(m : Int)*(m+1) else (m : Int)*(m+1)-2*(r : Int)^2 := by
  induction m with
  | zero =>
    simp [moment]
    rintro rfl
    decide
  | succ n ih =>
    unfold moment at *
    rw [gridSum_succ, ih]
    simp only [Int.natCast_succ, Int.pow_one, profile_neg]
    by_cases hlt : n+1 < r
    · have hin := profile_inner r (n+1) (by omega) (by omega)
      simp [hlt, show n < r by omega, hin]
      grind
    by_cases heq : n+1 = r
    · subst r
      have hroot : profile (n+1) ((n : Int)+1) = 0 := profile_root (n+1)
      simp [hlt, hroot]
      grind
    · have hout := profile_outer r (n+1) (by omega)
      simp [hlt, show ¬n < r by omega, hout]
      grind

theorem profile_first (m r : Nat) (hm : r ≤ m) :
    moment m 1 (profile r) = (m : Int)*(m+1)-2*(r : Int)^2 := by
  simp [first_moment_all, show ¬ m < r by omega]

theorem residual_moment (m r : Nat) (v : Int → Int) :
    gridSum m (fun x => gridQ r x * v x) =
      moment m 3 v - (r : Int)^2 * moment m 1 v := by
  unfold moment
  have heq : (fun x : Int => gridQ r x * v x) =
      (fun x : Int => x^3 * v x + (-(r : Int)^2)*(x^1 * v x)) := by
    funext x
    unfold gridQ
    grind
  rw [heq, gridSum_add, gridSum_smul]
  grind

theorem envelope_moments (m r : Nat) :
    envelope m r = moment m 3 (profile r) - (r : Int)^2 * moment m 1 (profile r) :=
  residual_moment m r (profile r)

def pulse (t : Nat) (x : Int) : Int :=
  if x = (t : Int) then 1 else if x = -(t : Int) then -1 else 0

private theorem pulse_all (m t k : Nat) (ht : 0 < t) :
    moment m k (pulse t) =
      if t ≤ m then (t : Int)^k - (-(t : Int))^k else 0 := by
  induction m with
  | zero =>
    simp [moment, pulse, show (0 : Int) ≠ t by omega, show (0 : Int) ≠ -(t : Int) by omega,
      show ¬t ≤ 0 by omega]
  | succ n ih =>
    unfold moment at *
    rw [gridSum_succ, ih]
    by_cases heq : t = n+1
    · subst t
      have hn := show (n : Int)+1 ≠ -((n : Int)+1) by omega
      simp [pulse, hn.symm, Int.natCast_succ]
      grind
    · have hne := show (n : Int)+1 ≠ t by omega
      have hn := show (n : Int)+1 ≠ -(t : Int) by omega
      have hn' := show -((n : Int)+1) ≠ (t : Int) by omega
      have hn'' := show -((n : Int)+1) ≠ -(t : Int) by omega
      simp [pulse, hne, hn, hn', hn'', show (t ≤ n+1) ↔ t ≤ n by omega]

theorem pulse_moment (m t k : Nat) (ht : 0 < t) (hm : t ≤ m) :
    moment m k (pulse t) = (t : Int)^k - (-(t : Int))^k := by
  simp [pulse_all m t k ht, hm]

def centralWord (r h : Nat) (x : Int) : Int := profile r x + pulse h x

def outerWord (r h : Nat) (x : Int) : Int :=
  centralWord r (r-h) x + (-1)*pulse r x

private theorem central_bounds (r h : Nat) (hp : 0 < h) (hr : h < r) (x : Int) :
    -1 ≤ centralWord r h x ∧ centralWord r h x ≤ 1 := by
  have hi := profile_inner r (h : Int) (by omega) (by omega)
  by_cases hx : x = h
  · subst x
    simp [centralWord, pulse, hi]
  by_cases hn : x = -(h : Int)
  · subst x
    simp [centralWord, pulse, hx, hi]
  simpa [centralWord, pulse, hx, hn] using profile_bounds r x

private theorem outer_bounds (r h : Nat) (hp : 0 < h) (hr : h < r) (x : Int) :
    -1 ≤ outerWord r h x ∧ outerWord r h x ≤ 1 := by
  have hne : (r : Int) ≠ (↑(r-h) : Int) := by omega
  have hneg : (r : Int) ≠ -(↑(r-h) : Int) := by omega
  by_cases hx : x = (r : Int)
  · subst x
    simp [outerWord, centralWord, pulse, hne, hneg]
  by_cases hn : x = -(r : Int)
  · subst x
    have h1 : -(r : Int) ≠ ((r-h : Nat) : Int) := by omega
    have h2 : -(r : Int) ≠ -((r-h : Nat) : Int) := by omega
    simp [outerWord, centralWord, pulse, hx, h1, h2]
  simpa [outerWord, pulse, hx, hn] using central_bounds r (r-h) (by omega) (by omega) x

theorem moment_centralWord (m r h k : Nat) : moment m k (centralWord r h) =
    moment m k (profile r) + moment m k (pulse h) := moment_add _ _ _ _

theorem moment_outerWord (m r h k : Nat) : moment m k (outerWord r h) =
    moment m k (centralWord r (r-h)) + (-1)*moment m k (pulse r) := by
  unfold outerWord
  rw [moment_add, moment_smul]

theorem central_attains (m r h : Nat) (hm : r ≤ m) (hp : 0 < h) (hr : h < r)
    (hd : (m : Int)*(m+1)-2*(r : Int)^2 = -2*(h : Int)) :
    Feasible m (centralWord r h) ∧
      moment m 3 (centralWord r h) = envelope m r - 2*(h : Int)*((r : Int)^2-(h : Int)^2) := by
  have hfirst := profile_first m r hm
  have ⟨hz, hs⟩ := profile_even_moments m r
  have he := envelope_moments m r
  have hpulse := fun k => pulse_moment m h k hp (show h ≤ m by omega)
  refine ⟨⟨fun x _ => central_bounds r h hp hr x, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [moment_centralWord, hpulse, hz, hs] <;> grind

theorem outer_attains (m r h : Nat) (hm : r ≤ m) (hp : 0 < h) (hr : h < r)
    (hd : (m : Int)*(m+1)-2*(r : Int)^2 = 2*(h : Int)) :
    Feasible m (outerWord r h) ∧
      moment m 3 (outerWord r h) = envelope m r -
        2*(h : Int)*((r : Int)-h)*(2*(r : Int)-h) := by
  have hfirst := profile_first m r hm
  have ⟨hz, hs⟩ := profile_even_moments m r
  have he := envelope_moments m r
  have hpulse := fun k => pulse_moment m (r-h) k (by omega) (show r-h ≤ m by omega)
  have hroot := fun k => pulse_moment m r k (by omega) hm
  have hcast : ((r-h : Nat) : Int) = (r : Int)-h := by omega
  refine ⟨⟨fun x _ => outer_bounds r h hp hr x, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [moment_outerWord, moment_centralWord, hpulse, hroot, hz, hs, hcast] <;>
    grind

def relaxationNumerator (r : Nat) (d : Int) (x : Int) : Int :=
  (r : Int)*profile r x + (-d)*pulse r x

theorem relaxation_attains (m r : Nat) (d : Int) (hr : 0 < r) (hm : r ≤ m)
    (hd₀ : -(r : Int) ≤ d) (hd₁ : d ≤ (r : Int))
    (hd : (m : Int)*(m+1)-2*(r : Int)^2 = 2*d) :
    let v := relaxationNumerator r d
    (∀ x, -(r : Int) ≤ v x ∧ v x ≤ (r : Int)) ∧
      moment m 0 v = 0 ∧ moment m 1 v = 0 ∧ moment m 2 v = 0 ∧
      moment m 3 v = (r : Int)*envelope m r := by
  dsimp only
  have hfirst := profile_first m r hm
  have ⟨hz,hs⟩ := profile_even_moments m r
  have he := envelope_moments m r
  have hroot := fun k => pulse_moment m r k hr hm
  have hmoment (k : Nat) : moment m k (relaxationNumerator r d) =
      (r : Int)*moment m k (profile r) + (-d)*moment m k (pulse r) := by
    unfold relaxationNumerator
    rw [moment_add, moment_smul, moment_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = (r : Int)
    · subst x
      simp [relaxationNumerator, pulse]
      omega
    by_cases hn : x = -(r : Int)
    · subst x
      simp [relaxationNumerator, pulse, hx]
      omega
    simp [relaxationNumerator, pulse, hx, hn]
    have hb := profile_bounds r x
    have ha := Int.mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ (r : Int) by omega)
    have hc := Int.mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ (r : Int) by omega)
    grind
  all_goals simp only [hmoment, hroot, hz, hs] <;> grind

theorem gridSum_le_of_mem (m : Nat) (f g : Int → Int)
    (h : ∀ x ∈ grid m, f x ≤ g x) : gridSum m f ≤ gridSum m g := by
  induction m with
  | zero => simpa using h 0 (by simp [grid])
  | succ n ih =>
    rw [gridSum_succ, gridSum_succ]
    have h₁ := h (n+1) (by simp [grid])
    have h₂ := h (-(n+1)) (by simp [grid])
    have h₃ := ih (fun x hx => h x (by simp [grid,hx]))
    omega

theorem relaxation_upper (m r : Nat) (D : Int) (v : Int → Int)
    (hv : ∀ x ∈ grid m, -D ≤ v x ∧ v x ≤ D) (hfirst : moment m 1 v = 0) :
    moment m 3 v ≤ D*envelope m r := by
  unfold envelope
  rw [← gridSum_smul]
  have he := residual_moment m r v
  rw [hfirst] at he
  simp only [Int.mul_zero, Int.sub_zero] at he
  rw [← he]
  apply gridSum_le_of_mem
  intro x hx
  have hb := hv x hx
  unfold profile
  generalize gridQ r x = z
  by_cases hp : 0 < z
  · rw [Int.sign_eq_one_of_pos hp]
    have := Int.mul_le_mul_of_nonneg_left hb.2 (Int.le_of_lt hp)
    grind
  by_cases hn : z < 0
  · rw [Int.sign_eq_neg_one_of_neg hn]
    have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hn) hb.1
    grind
  have : z = 0 := by omega
  simp [this]

end PellCubic
