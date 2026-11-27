import Std

namespace PellCubic

def total (xs : List α) (f : α → Int) : Int := (xs.map f).sum

@[simp] theorem total_nil (f : α → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons (t : α) (xs : List α) (f : α → Int) :
    total (t :: xs) f = f t + total xs f := rfl

theorem total_mono (xs : List α) (f g : α → Int) (h : ∀ t ∈ xs, f t ≤ g t) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [total_cons]
    exact Int.add_le_add (h t (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem total_scale (xs : List α) (c : Int) (f : α → Int) :
    total xs (fun t => c * f t) = c * total xs f := by
  induction xs with
  | nil => simp
  | cons t xs ih => simp [ih, Int.mul_add]

theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun t => f t + g t) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons t xs ih => simp only [total_cons, ih]; omega

theorem total_congr (xs : List α) (f g : α → Int) (h : ∀ t ∈ xs, f t = g t) :
    total xs f = total xs g :=
  Int.le_antisymm (total_mono _ _ _ (fun t ht => Int.le_of_eq (h t ht)))
    (total_mono _ _ _ (fun t ht => Int.le_of_eq (h t ht).symm))

def mag (x : Int) : Int := max x (-x)

theorem mag_spec (x : Int) : 0 ≤ mag x ∧ -mag x ≤ x ∧ x ≤ mag x := by
  unfold mag
  omega

theorem mag_mul (x y : Int) : mag (x*y) = mag x * mag y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hp := Int.mul_nonneg hx hy
    simp [mag, Int.max_eq_left (show -x ≤ x by omega),
      Int.max_eq_left (show -y ≤ y by omega), Int.max_eq_left (show -(x*y) ≤ x*y by omega)]
  · have hp := Int.mul_nonpos_of_nonneg_of_nonpos hx (show y ≤ 0 by omega)
    unfold mag
    rw [Int.max_eq_right (by omega : x*y ≤ -(x*y)), Int.max_eq_left (by omega : -x ≤ x),
      Int.max_eq_right (by omega : y ≤ -y)]
    grind
  · have hp := Int.mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by omega) hy
    unfold mag
    rw [Int.max_eq_right (by omega : x*y ≤ -(x*y)), Int.max_eq_right (by omega : x ≤ -x),
      Int.max_eq_left (by omega : -y ≤ y)]
    grind
  · have hp := Int.mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by omega) (show y ≤ 0 by omega)
    unfold mag
    rw [Int.max_eq_left (by omega : -(x*y) ≤ x*y), Int.max_eq_right (by omega : x ≤ -x),
      Int.max_eq_right (by omega : y ≤ -y)]
    grind

def q (r x : Int) := x*(x*x-r*r)

def rootIndex (r x : Int) : Int := if r < 2*x then 1 else if 2*x < -r then -1 else 0

def offset (r x : Int) : Int := x - rootIndex r x*r

theorem rootIndex_cases (r x : Int) :
    rootIndex r x = -1 ∨ rootIndex r x = 0 ∨ rootIndex r x = 1 := by
  unfold rootIndex
  split <;> (try split) <;> simp

def UnitEdits (r : Int) (xs : List (Int × Int)) : Prop :=
  ∀ t ∈ xs, (t.2 = -1 ∨ t.2 = 1) ∧ t.2*q r t.1 ≤ 0

private theorem side_local (r u : Int) (hr : 0 ≤ r) (hu : r ≤ 2*u) :
    3*r^2 * mag (u-r) ≤ 4*mag (q r u) := by
  have hu' : 0 ≤ u := by omega
  have hup : 0 ≤ u+r := by omega
  have hp := Int.mul_nonneg (show 0 ≤ 2*u-r by omega) (show 0 ≤ 2*u+3*r by omega)
  have hbase : 3*r^2 ≤ 4*u*(u+r) := by grind
  have hm := Int.mul_le_mul_of_nonneg_right hbase (mag_spec (u-r)).1
  have he : q r u = (u*(u+r))*(u-r) := by unfold q; grind
  have hprod := Int.mul_nonneg hu' hup
  rw [he, mag_mul, show mag (u*(u+r)) = u*(u+r) by unfold mag; omega]
  grind

private theorem central_local (r x : Int) (hl : -r ≤ 2*x) (hr : 2*x ≤ r) :
    3*r^2 * mag x ≤ 4*mag (q r x) := by
  have hp := Int.mul_nonneg (show 0 ≤ r-2*x by omega) (show 0 ≤ r+2*x by omega)
  have hs := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r by omega)
  have hb : 3*r^2 ≤ 4*(r*r - x*x) := by grind
  have hsign : x*x - r*r ≤ 0 := by grind
  have hm := Int.mul_le_mul_of_nonneg_right hb (mag_spec x).1
  rw [q, mag_mul, show mag (x*x-r*r) = -(x*x-r*r) by unfold mag; omega]
  grind

theorem local_cost (r x : Int) (hr : 0 ≤ r) :
    3*r^2 * mag (offset r x) ≤ 4*mag (q r x) := by
  unfold offset rootIndex
  split
  next hp => simpa using side_local r x hr (by omega)
  next hp =>
    split
    next hn =>
      have hs := side_local r (-x) hr (by omega)
      have hq : q r (-x) = -q r x := by unfold q; grind
      have hv : mag (-x-r) = mag (x+r) := by unfold mag; omega
      have hm : mag (-q r x) = mag (q r x) := by unfold mag; omega
      rw [hq, hm, hv] at hs
      simpa using hs
    next hn => simpa using central_local r x (by omega) (by omega)


theorem mag_eq_natAbs (x : Int) : mag x = (x.natAbs : Int) := by
  cases x <;> simp [mag] <;> omega

private theorem outer_sign (r x e : Int) (hr : 0 < r) (hx : r < 2*x)
    (he : e*q r x ≤ 0) : (x-r)*e ≤ 0 := by
  have hp := Int.mul_pos (show 0 < x by omega) (show 0 < x+r by omega)
  have h : (x*(x+r))*((x-r)*e) ≤ 0 := by unfold q at he; grind
  by_cases bad : 0 < (x-r)*e
  · have := Int.mul_pos hp bad
    omega
  · omega

theorem edit_sign (r x e : Int) (hr : 0 < r) (he : e*q r x ≤ 0) :
    if rootIndex r x = 0 then 0 ≤ offset r x*e else offset r x*e ≤ 0 := by
  by_cases hp : r < 2*x
  · simpa [rootIndex, offset, hp] using outer_sign r x e hr hp he
  by_cases hn : 2*x < -r
  · have hq : -e*q r (-x) = e*q r x := by unfold q; grind
    have ho := outer_sign r (-x) (-e) hr (by omega) (by omega)
    simp [rootIndex, offset, hp, hn]
    grind
  · simp [rootIndex, offset, hp, hn]
    have hprod := Int.mul_pos (show 0 < r-x by omega) (show 0 < r+x by omega)
    have hpos : 0 < r*r-x*x := by grind
    by_cases bad : x*e < 0
    · have ht := Int.mul_neg_of_pos_of_neg hpos bad
      unfold q at he
      grind
    · omega

theorem edit_cost (r x e : Int) (hu : e = -1 ∨ e = 1) (he : e*q r x ≤ 0) :
    -(e*q r x) = mag (q r x) := by
  rcases hu with rfl | rfl <;> simp [mag] at * <;> omega

private theorem dist_nonneg (xs : List (Int × Int)) (r : Int) :
    0 ≤ total xs (fun t => mag (offset r t.1)) := by
  induction xs with
  | nil => simp
  | cons t xs ih => simp only [total_cons]; have := (mag_spec (offset r t.1)).1; omega

private theorem squares_le_dist_sq (xs : List (Int × Int)) (r : Int) :
    total xs (fun t => (offset r t.1)^2) ≤ (total xs (fun t => mag (offset r t.1)))^2 := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [total_cons]
    have hp := Int.mul_nonneg (mag_spec (offset r t.1)).1 (dist_nonneg xs r)
    have hs : (mag (offset r t.1))^2 = (offset r t.1)^2 := by
      unfold mag
      by_cases hv : 0 ≤ offset r t.1
      · rw [Int.max_eq_left (by omega)]
      · rw [Int.max_eq_right (by omega)]
        grind
    grind

theorem localization (xs : List (Int × Int)) (r h : Int) (hr : 0 < r)
    (he : UnitEdits r xs) (hl : total xs (fun t => -(t.2*q r t.1)) ≤ 4*h*r^2) :
    total xs (fun t => mag (offset r t.1)) ≤ 6*h ∧
    total xs (fun t => (offset r t.1)^2) ≤ 36*h^2 := by
  have hp := total_mono xs (fun t => (3*r^2) * mag (offset r t.1))
    (fun t => 4 * -(t.2*q r t.1)) (fun t ht => by
      rw [edit_cost r _ _ (he t ht).1 (he t ht).2]
      exact local_cost _ _ (by omega))
  rw [total_scale, total_scale] at hp
  have hs := Int.mul_pos hr hr
  have hscaled : (3 * total xs (fun t => mag (offset r t.1))) * (r*r) ≤
      (16*h)*(r*r) := by grind
  have hbound : 3 * total xs (fun t => mag (offset r t.1)) ≤ 16*h := by
    by_cases hb : 16*h < 3 * total xs (fun t => mag (offset r t.1))
    · have ht := Int.mul_lt_mul_of_pos_right hb hs
      omega
    · omega
  have hnon := dist_nonneg xs r
  have hd : total xs (fun t => mag (offset r t.1)) ≤ 6*h := by omega
  have ht := Int.mul_nonneg (show 0 ≤ 6*h - total xs (fun t => mag (offset r t.1)) by omega)
    (show 0 ≤ 6*h + total xs (fun t => mag (offset r t.1)) by omega)
  have hsq := squares_le_dist_sq xs r
  exact ⟨hd, by grind⟩


theorem edit_direction (r x e : Int) (hr : 0 < r) (he : e = -1 ∨ e = 1)
    (hs : e*q r x ≤ 0) :
    (if rootIndex r x = 0 then offset r x * e else -(offset r x * e)) = mag (offset r x) := by
  have hd := edit_sign r x e hr hs
  by_cases hz : rootIndex r x = 0 <;> simp only [hz, ↓reduceIte] at hd ⊢ <;>
    rcases he with rfl | rfl <;> simp [mag] at * <;> omega

structure Separated (r h d : Int) (xs : List (Int × Int)) : Prop where
  dist : total xs (fun t => mag (offset r t.1)) ≤ 6*h
  squares : total xs (fun t => offset r t.1 ^ 2) ≤ 36*h^2
  indexMoment : total xs (fun t => rootIndex r t.1*t.2) = 0
  offsetMoment : total xs (fun t => offset r t.1*t.2) = -2*d
  indexSquare : total xs (fun t => (rootIndex r t.1)^2*t.2) = 0
  mixed : total xs (fun t => rootIndex r t.1*offset r t.1*t.2) = 0
  offsetSquare : total xs (fun t => (offset r t.1)^2*t.2) = 0

private theorem sum_bounds (xs : List α) (f g : α → Int)
    (h : ∀ t ∈ xs, -g t ≤ f t ∧ f t ≤ g t) :
    -(total xs g) ≤ total xs f ∧ total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have ht := h t (by simp)
    have hi := ih (fun t ht => h t (by simp [ht]))
    simp only [total_cons]
    omega

private theorem radix (r z e : Int) (hr : 0 < r) (hl : -r < e) (hh : e < r)
    (hz : r*z + e = 0) : z = 0 ∧ e = 0 := by
  by_cases h : z = 0
  · simpa [h] using And.intro h hz
  · by_cases hp : 1 ≤ z
    · have hm := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ z - 1 by omega)
      grind
    · have hm := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ -z - 1 by omega)
      grind

private theorem expand_first (xs : List (Int × Int)) (r : Int) :
    total xs (fun t => t.1*t.2) =
      r*total xs (fun t => rootIndex r t.1*t.2) + total xs (fun t => offset r t.1*t.2) := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [total_cons, ih]
    simp only [offset]
    grind

private theorem expand_second (xs : List (Int × Int)) (r : Int) :
    total xs (fun t => t.1^2*t.2) =
      r*(r*total xs (fun t => (rootIndex r t.1)^2*t.2) +
          2*total xs (fun t => rootIndex r t.1*offset r t.1*t.2)) +
        total xs (fun t => (offset r t.1)^2*t.2) := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [total_cons, ih]
    simp only [offset]
    grind

theorem separateMoments (xs : List (Int × Int)) (r h d : Int) (hh : 0 < h)
    (hr : 36*h^2 < r) (hd : -h ≤ d ∧ d ≤ h) (he : UnitEdits r xs)
    (hl : total xs (fun t => -(t.2*q r t.1)) ≤ 4*h*r^2)
    (h₁ : total xs (fun t => t.1*t.2) = -2*d)
    (h₂ : total xs (fun t => t.1^2*t.2) = 0) : Separated r h d xs := by
  have hh' := Int.mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ h-1 by omega)
  have hsize : 12*h < r := by grind
  obtain ⟨hdist, hsq⟩ := localization xs r h (by omega) he hl
  have hb := sum_bounds xs (fun t => offset r t.1*t.2) (fun t => mag (offset r t.1))
    (fun t ht => by
      have hu := (he t ht).1
      have hm := mag_spec (offset r t.1)
      rcases hu with heq | heq <;> simp [heq] <;> omega)
  have hab := sum_bounds xs (fun t => rootIndex r t.1*offset r t.1*t.2)
    (fun t => mag (offset r t.1)) (fun t ht => by
      have hu := (he t ht).1
      have hm := mag_spec (offset r t.1)
      rcases rootIndex_cases r t.1 with ha | ha | ha <;>
        rcases hu with heq | heq <;> simp [ha, heq] <;> omega)
  have hb₂ := sum_bounds xs (fun t => offset r t.1^2*t.2) (fun t => offset r t.1^2)
    (fun t ht => by
      have hu := (he t ht).1
      have hm := Int.sq_nonneg (offset r t.1)
      rcases hu with heq | heq <;> simp [heq] <;> omega)
  rw [expand_first xs r] at h₁
  rw [expand_second xs r] at h₂
  obtain ⟨ha, hb'⟩ := radix r _ (total xs (fun t => offset r t.1*t.2) + 2*d)
    (by omega) (by omega) (by omega) (by omega : r * total xs (fun t => rootIndex r t.1*t.2) + _ = 0)
  obtain ⟨hm, hf⟩ := radix r _ _ (by omega) (by omega) (by omega) h₂
  obtain ⟨hc, hg⟩ := radix r _ _ (by omega) (by omega) (by omega) hm
  exact ⟨hdist, hsq, ha, by omega, hc, by omega, hf⟩

end PellCubic
