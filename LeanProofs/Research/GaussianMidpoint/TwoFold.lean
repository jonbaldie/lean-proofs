import Std

namespace GaussianMidpoint.TwoFold

abbrev Point (d : Nat) := Fin d → Int

def sub (x y : Point d) : Point d := fun i => x i - y i

structure Form (d : Nat) where
  value : Point d → Point d → Int
  symmetric : ∀ x y, value x y = value y x
  sub_left : ∀ x y z, value (sub x y) z = value x z - value y z

private theorem Form.sub_right (A : Form d) (x y z : Point d) :
    A.value x (sub y z) = A.value x y - A.value x z := by
  rw [A.symmetric x, A.sub_left, A.symmetric y, A.symmetric z]

def pairExponent (A : Form d) (z x : Point d) : Int :=
  -(A.value x x + A.value (sub z x) (sub z x))

def subsum (A : Form d) (b : Rat) (z : Point d) (xs : List (Point d)) : Rat :=
  (xs.map (fun x => b ^ pairExponent A z x)).sum

def Upper (A : Form d) (b : Rat) (z : Point d) (C : Rat) : Prop :=
  ∀ xs : List (Point d), xs.Nodup → subsum A b z xs ≤ C

/-- A bound for the input partition sum suffices to make every convolution fiber bounded. -/
theorem upper_of_partition_bound (A : Form d) (b : Rat) (hb : 0 < b) (B : Rat)
    (bounded : ∀ xs : List (Point d), xs.Nodup →
      (xs.map (fun x => b^(-A.value x x))).sum ≤ B) (z : Point d) : Upper A b z (B*B) := by
  let f (x : Point d) := b^(-A.value x x)
  have atom (x : Point d) : f x ≤ B := by
    simpa [f, Rat.add_zero] using bounded [x] (by simp)
  have major (xs : List (Point d)) : subsum A b z xs ≤ (xs.map f).sum * B := by
    induction xs with
    | nil => simp [subsum]
    | cons x xs ih =>
      have h := Rat.mul_le_mul_of_nonneg_left (atom (sub z x))
        (Rat.le_of_lt (Rat.zpow_pos (n := -A.value x x) hb))
      change b^(pairExponent A z x) + subsum A b z xs ≤ (f x + (xs.map f).sum) * B
      rw [pairExponent, Int.neg_add, Rat.zpow_add (Rat.ne_of_gt hb), Rat.add_mul]
      change f x * f (sub z x) + subsum A b z xs ≤ f x * B + (xs.map f).sum * B
      grind
  intro xs hx
  have hB : 0 ≤ B := bounded [] (by simp)
  exact Rat.le_trans (major xs) (Rat.mul_le_mul_of_nonneg_right (bounded xs hx) hB)

private theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hn hn
    grind

private theorem reciprocal_pair (x : Rat) (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  apply Rat.le_of_mul_le_mul_left (c := x) _ hx
  have hi := Rat.mul_inv_cancel x (Rat.ne_of_gt hx)
  have hs := sq_nonneg (x-1)
  grind

private theorem exp_pair (b : Rat) (hb : 0 < b) (r l t : Int) (h : l + t = 2*r) :
    2 * b^r ≤ b^l + b^t := by
  let a := b^(l-r)
  have hl : b^l = b^r * a := by
    change b^l = b^r * b^(l-r)
    rw [← Rat.zpow_add (Rat.ne_of_gt hb)]
    congr 1
    omega
  have ht : b^t = b^r * a⁻¹ := by
    change b^t = b^r * (b^(l-r))⁻¹
    rw [← Rat.zpow_neg, ← Rat.zpow_add (Rat.ne_of_gt hb)]
    congr 1
    omega
  have hsum := Rat.mul_le_mul_of_nonneg_left (reciprocal_pair a (Rat.zpow_pos hb))
    (Rat.le_of_lt (Rat.zpow_pos (n := r) hb))
  rw [hl, ht]
  grind

private theorem shift_pair (A : Form d) (b : Rat) (hb : 0 < b) (w z x : Point d) :
    2 * b^(A.value z (sub w z)) * b^(pairExponent A w x) ≤
      b^(pairExponent A z (sub x (sub w z))) + b^(pairExponent A z x) := by
  let u := sub w z
  have he : pairExponent A z (sub x u) + pairExponent A z x =
      2 * (A.value z u + pairExponent A w x) := by
    have h1 : sub z (sub x u) = sub w x := by
      funext i
      simp [u, sub]
      omega
    have h2 : sub z x = sub (sub w x) u := by
      funext i
      simp [u, sub]
      omega
    simp only [pairExponent, h1]
    rw [h2, A.sub_left x u, A.sub_right x x u, A.sub_right u x u,
      A.sub_left (sub w x) u, A.sub_right (sub w x) (sub w x) u,
      A.sub_right u (sub w x) u, A.symmetric u x, A.symmetric u (sub w x),
      A.sub_left w x u]
    have hz : A.value u u = A.value w u - A.value z u := A.sub_left w z u
    omega
  rw [Rat.mul_assoc, ← Rat.zpow_add (Rat.ne_of_gt hb)]
  exact exp_pair b hb _ _ _ he

private theorem shift_partial (A : Form d) (b : Rat) (hb : 0 < b) (w z : Point d)
    (xs : List (Point d)) :
    2 * b^(A.value z (sub w z)) * subsum A b w xs ≤
      subsum A b z (xs.map (fun x => sub x (sub w z))) + subsum A b z xs := by
  induction xs with
  | nil => simp [subsum] <;> grind
  | cons x xs ih =>
    have hp := shift_pair A b hb w z x
    simp only [subsum, List.map_cons, List.sum_cons] at ih ⊢
    grind

private theorem shift_nodup (u : Point d) {xs : List (Point d)} (hx : xs.Nodup) :
    (xs.map (fun x => sub x u)).Nodup := by
  apply List.pairwise_map.mpr
  apply hx.imp
  intro x y hxy he
  apply hxy
  funext i
  have := congrFun he i
  simp [sub] at this
  omega

/-- Every rational upper bound at the point of support transports to every other fiber. -/
theorem affine_support (A : Form d) (b : Rat) (hb : 0 < b) (z w : Point d) (C : Rat)
    (hc : Upper A b z C) :
    Upper A b w (C * b^(-A.value z (sub w z))) := by
  intro xs hx
  have h1 := hc _ (shift_nodup (sub w z) hx)
  have h2 := hc xs hx
  have hs := shift_partial A b hb w z xs
  let a := b^(A.value z (sub w z))
  have ha : 0 < a := Rat.zpow_pos hb
  have hinv := Rat.mul_inv_cancel a (Rat.ne_of_gt ha)
  rw [Rat.zpow_neg]
  change subsum A b w xs ≤ C * a⁻¹
  apply Rat.le_of_mul_le_mul_left (c := a) _ ha
  change 2*a*subsum A b w xs ≤ _ at hs
  rw [show a*(C*a⁻¹) = C by rw [← Rat.mul_assoc, Rat.mul_comm a C, Rat.mul_assoc, hinv, Rat.mul_one]]
  have hsum : 2 * (a * subsum A b w xs) ≤ 2 * C := by
    rw [← Rat.mul_assoc]
    exact Rat.le_trans hs (by grind)
  exact Rat.le_of_mul_le_mul_left hsum (by decide)

def displacement (z : Point d) (ws : List (Point d)) : Point d :=
  fun i => (ws.map (fun w => w i - z i)).sum

private theorem sum_pairings (A : Form d) (z : Point d) (ws : List (Point d)) :
    (ws.map (fun w => A.value z (sub w z))).sum = A.value z (displacement z ws) := by
  induction ws with
  | nil =>
    have h : displacement z [] = sub z z := by funext i; simp [displacement, sub]
    simp [h, A.sub_right]
  | cons w ws ih =>
    have h : sub (displacement z (w :: ws)) (sub w z) = displacement z ws := by
      funext i
      simp [displacement, sub]
      omega
    have hr := A.sub_right z (displacement z (w :: ws)) (sub w z)
    rw [h] at hr
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem subsum_nonneg (A : Form d) (b : Rat) (hb : 0 < b) (z : Point d)
    (xs : List (Point d)) : 0 ≤ subsum A b z xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih => exact Rat.add_nonneg (Rat.le_of_lt (Rat.zpow_pos hb)) ih

private theorem prod_bound (A : Form d) (b : Rat) (hb : 0 < b) (z : Point d) (C : Rat)
    (hc : Upper A b z C) (xs : Point d → List (Point d)) (hx : ∀ w, (xs w).Nodup)
    (ws : List (Point d)) :
    (ws.map (fun w => subsum A b w (xs w))).prod ≤
      C^ws.length * b^(-(ws.map (fun w => A.value z (sub w z))).sum) := by
  have hC : 0 ≤ C := hc [] (by simp)
  induction ws with
  | nil => simp [Rat.pow_zero, Rat.zpow_zero] <;> grind
  | cons w ws ih =>
    have hw := affine_support A b hb z w C hc _ (hx w)
    have hProd : 0 ≤ (ws.map (fun v => subsum A b v (xs v))).prod :=
      List.recOn ws (show 0 ≤ (1 : Rat) by decide)
        (fun v _ h => Rat.mul_nonneg (subsum_nonneg _ _ hb _ _) h)
    have hStep := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hw hProd)
      (Rat.mul_le_mul_of_nonneg_left ih (Rat.mul_nonneg hC (Rat.le_of_lt (Rat.zpow_pos hb))))
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    rw [Rat.pow_succ, Int.neg_add, Rat.zpow_add (Rat.ne_of_gt hb)]
    exact Rat.le_trans hStep (by grind)

/-- The product inequality for every rational convex combination with a lattice barycenter.
Repeating a point supplies its multiplicity after clearing the common denominator. -/
theorem barycenter_product (A : Form d) (b : Rat) (hb : 0 < b) (z : Point d)
    (C : Rat) (hc : Upper A b z C) (ws : List (Point d))
    (hz : ∀ i, (ws.map (fun w => w i - z i)).sum = 0)
    (xs : Point d → List (Point d)) (hx : ∀ w, (xs w).Nodup) :
    (ws.map (fun w => subsum A b w (xs w))).prod ≤ C^ws.length := by
  have h : displacement z ws = sub z z := by
    funext i
    simp [displacement, sub, hz]
  have hsum := sum_pairings A z ws
  rw [h, A.sub_right, Int.sub_self] at hsum
  simpa [hsum, Rat.zpow_zero] using prod_bound A b hb z C hc xs hx ws

private theorem pow_add (a : Rat) (n m : Nat) : a^(n+m) = a^n * a^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ a m, Rat.mul_assoc]

private theorem mul_pow (a b : Rat) (n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Rat.pow_succ, ih]; grind

private theorem pow_mul (a : Rat) (n m : Nat) : a^(m*n) = (a^n)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, pow_add, ih, Rat.pow_succ]

private theorem zpow_scale (b : Rat) (hb : 0 < b) (k : Int) (n : Nat) :
    b^((n : Int)*k) = (b^k)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Rat.zpow_add (Rat.ne_of_gt hb),
      ih, Rat.pow_succ]

private theorem mul_mono {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc) (Rat.mul_le_mul_of_nonneg_left hcd hb)

private theorem pow_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_mono ih hab ha (Rat.pow_nonneg (Rat.le_trans ha hab))

private theorem pow_le_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : Nat)
    (hn : 0 < n) : a^n ≤ b^n ↔ a ≤ b := by
  constructor
  · intro h
    apply Rat.not_lt.mp
    intro hba
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hpos : 0 < a := by grind
    have h₁ := Rat.mul_le_mul_of_nonneg_right (pow_mono hb (Rat.le_of_lt hba) m) hb
    have h₂ := Rat.mul_lt_mul_of_pos_left hba (Rat.pow_pos (n := m) hpos)
    rw [Rat.pow_succ, Rat.pow_succ] at h
    grind
  · exact fun h => pow_mono ha h n

def scale (n : Nat) (x : Point d) : Point d := fun i => (n : Int)*x i

def add (x y : Point d) : Point d := fun i => x i + y i

private theorem Form.add_right (A : Form d) (z x y : Point d) :
    A.value z (add x y) = A.value z x + A.value z y := by
  have h : sub (add x y) x = y := by funext i; simp [sub, add]; omega
  have := A.sub_right z (add x y) x
  rw [h] at this
  omega

private theorem Form.scale_right (A : Form d) (z x : Point d) (n : Nat) :
    A.value z (scale n x) = (n : Int)*A.value z x := by
  induction n with
  | zero =>
    have h : scale 0 x = sub x x := by funext i; simp [scale, sub]
    rw [h, A.sub_right]; simp
  | succ n ih =>
    have h : scale (n+1) x = add (scale n x) x := by
      funext i; simp [scale, add, Int.add_mul]
    rw [h, A.add_right, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-- (X/n,h/n) lies below every affine upper support to the base-b log mass.
Clearing the denominator makes each halfspace test a rational comparison. -/
def Hypograph (A : Form d) (b : Rat) (n : Nat) (X : Point d) (h : Int) : Prop :=
  0 < n ∧ ∀ (z : Point d) (C : Rat), Upper A b z C →
    b^h ≤ C^n * b^((n : Int)*A.value z z - A.value z X)

/-- At a lattice point the hypograph has exactly the heights below the log mass,
expressed by the rational upper cuts of the original convolution. -/
theorem lattice_section (A : Form d) (b : Rat) (hb : 0 < b) (n : Nat) (hn : 0 < n)
    (w : Point d) (h : Int) :
    Hypograph A b n (scale n w) h ↔ ∀ C, Upper A b w C → b^h ≤ C^n := by
  constructor
  · intro H C hC
    simpa [A.scale_right] using H.2 w C hC
  · intro H
    refine ⟨hn, ?_⟩
    intro z C hC
    have hw := H _ (affine_support A b hb z w C hC)
    rw [mul_pow, ← zpow_scale b hb, A.sub_right] at hw
    rw [A.scale_right]
    have he : (n : Int)*(-(A.value z w - A.value z z)) =
        (n : Int)*A.value z z - (n : Int)*A.value z w := by grind
    simpa only [he] using hw

theorem hypograph_rescale (A : Form d) (b : Rat) (hb : 0 < b) (n k : Nat) (hk : 0 < k)
    (X : Point d) (h : Int) :
    Hypograph A b (k*n) (scale k X) ((k : Int)*h) ↔ Hypograph A b n X h := by
  have test (z : Point d) (C : Rat) (hC : Upper A b z C) :
      b^((k : Int)*h) ≤ C^(k*n) * b^(((k*n : Nat) : Int)*A.value z z - A.value z (scale k X))
        ↔ b^h ≤ C^n * b^((n : Int)*A.value z z - A.value z X) := by
    have ha : 0 ≤ C := hC [] (by simp)
    rw [A.scale_right, Int.natCast_mul]
    have he : (k : Int)*n*A.value z z - k*A.value z X =
        k*((n : Int)*A.value z z - A.value z X) := by grind
    rw [he, zpow_scale b hb, zpow_scale b hb, pow_mul, ← mul_pow]
    exact pow_le_iff (Rat.le_of_lt (Rat.zpow_pos hb))
      (Rat.mul_nonneg (Rat.pow_nonneg ha) (Rat.le_of_lt (Rat.zpow_pos hb))) k hk
  constructor
  · rintro ⟨hn, H⟩
    exact ⟨Nat.pos_of_mul_pos_left hn, fun z C hC => (test z C hC).mp (H z C hC)⟩
  · rintro ⟨hn, H⟩
    exact ⟨Nat.mul_pos hk hn, fun z C hC => (test z C hC).mpr (H z C hC)⟩

/-- Adding homogeneous coordinates gives a convex mixture with coefficients
n/(n+m) and m/(n+m). Positive rescalings give arbitrary positive rational ratios. -/
theorem hypograph_mix (A : Form d) (b : Rat) (hb : 0 < b) {n m : Nat} {X Y : Point d}
    {h j : Int} (H : Hypograph A b n X h) (J : Hypograph A b m Y j) :
    Hypograph A b (n+m) (add X Y) (h+j) := by
  refine ⟨by have := H.1; omega, ?_⟩
  intro z C hC
  have hc : 0 ≤ C := hC [] (by simp)
  have hprod := mul_mono (H.2 z C hC) (J.2 z C hC) (Rat.le_of_lt (Rat.zpow_pos hb))
    (Rat.mul_nonneg (Rat.pow_nonneg hc) (Rat.le_of_lt (Rat.zpow_pos hb)))
  rw [Rat.zpow_add (Rat.ne_of_gt hb), pow_add, Int.natCast_add, A.add_right]
  have he : ((n : Int)+m)*A.value z z - (A.value z X + A.value z Y) =
      ((n : Int)*A.value z z - A.value z X) + ((m : Int)*A.value z z - A.value z Y) := by grind
  rw [he, Rat.zpow_add (Rat.ne_of_gt hb)]
  exact Rat.le_trans hprod (by grind)

theorem same_rational_point (A : Form d) (b : Rat) (hb : 0 < b)
    {n m : Nat} (hn : 0 < n) (hm : 0 < m) {X Y : Point d} {h j : Int}
    (hX : scale m X = scale n Y) (hh : (m : Int)*h = (n : Int)*j) :
    Hypograph A b n X h ↔ Hypograph A b m Y j := by
  rw [← hypograph_rescale A b hb n m hm, ← hypograph_rescale A b hb m n hn Y j,
    Nat.mul_comm m n, hX, hh]

/-- Mix the two rational points with any positive integer multiplicities p and q. -/
theorem hypograph_rational_mix (A : Form d) (b : Rat) (hb : 0 < b)
    {n m : Nat} {X Y : Point d} {h j : Int} (H : Hypograph A b n X h)
    (J : Hypograph A b m Y j) (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    Hypograph A b ((p+q)*n*m) (add (scale (p*m) X) (scale (q*n) Y))
      (((p*m : Nat) : Int)*h + ((q*n : Nat) : Int)*j) := by
  have H' := (hypograph_rescale A b hb n (p*m) (Nat.mul_pos hp J.1) X h).mpr H
  have J' := (hypograph_rescale A b hb m (q*n) (Nat.mul_pos hq H.1) Y j).mpr J
  rw [show (p+q)*n*m = p*m*n + q*n*m by grind]
  exact hypograph_mix A b hb H' J'

/-- The decomposition (0,x) supplies one height at each lattice point. -/
private theorem lattice_witness (A : Form d) (b : Rat) (hb : 0 < b) (X : Point d) :
    Hypograph A b 1 X (pairExponent A X (fun _ => 0)) := by
  have hX : scale 1 X = X := by funext i; simp [scale]
  rw [← hX, lattice_section A b hb 1 (by decide), hX]
  intro C hC
  simpa [subsum, Rat.add_zero] using hC [fun _ => 0] (by simp)

/-- Every rational input has a nonempty section. -/
theorem hypograph_inhabited (A : Form d) (b : Rat) (hb : 0 < b) (n : Nat)
    (hn : 0 < n) (X : Point d) : ∃ h, Hypograph A b n X h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => exact ⟨_, lattice_witness A b hb X⟩
  | succ k ih =>
    obtain ⟨h, H⟩ := ih (by omega)
    have H0 := lattice_witness A b hb (fun _ => 0)
    have hX : add X (fun _ => 0) = X := by funext i; simp [add]
    exact ⟨_, hX ▸ hypograph_mix A b hb H H0⟩

private theorem zpow_mono (b : Rat) (hb : 1 ≤ b) {h j : Int} (hj : h ≤ j) : b^h ≤ b^j := by
  have hb' : 0 < b := by grind
  let k := (j-h).toNat
  have hk : j = h + (k : Int) := by dsimp [k]; omega
  have hp : 1 ≤ b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Rat.pow_succ]
      simpa using mul_mono ih hb (by decide : (0 : Rat) ≤ 1) (Rat.le_of_lt (Rat.pow_pos hb'))
  rw [hk, Rat.zpow_add (Rat.ne_of_gt hb'), Rat.zpow_natCast]
  simpa using Rat.mul_le_mul_of_nonneg_left hp (Rat.le_of_lt (Rat.zpow_pos (n := h) hb'))

theorem hypograph_downward (A : Form d) (b : Rat) (hb : 1 ≤ b) {n : Nat} {X : Point d}
    {h j : Int} (hj : h ≤ j) (H : Hypograph A b n X j) : Hypograph A b n X h :=
  ⟨H.1, fun z C hC => Rat.le_trans (zpow_mono b hb hj) (H.2 z C hC)⟩

private theorem power_exceeds (b M : Rat) (hb : 1 < b) : ∃ k : Nat, M < b^k := by
  have hδ : 0 < b-1 := by grind
  let k := (M/(b-1)).floor.toNat + 1
  have hk : (M/(b-1)).floor < (k : Int) := by dsimp [k]; omega
  have hr := Rat.mul_lt_mul_of_pos_right (Rat.floor_lt_iff.mp hk) hδ
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hδ), Rat.intCast_natCast] at hr
  have hl (n : Nat) : 1 + (n : Rat)*(b-1) ≤ b^n := by
    induction n with
    | zero => simp <;> grind
    | succ n ih =>
      have h₁ := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ b by grind)
      have h₂ := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (n : Rat) by
        exact Rat.natCast_le_natCast.mpr (Nat.zero_le n)) (Rat.le_of_lt hδ)) (Rat.le_of_lt hδ)
      rw [Rat.pow_succ, Rat.natCast_add]
      grind
  exact ⟨k, by have := hl k; grind⟩

/-- One finite upper bound on one lattice fiber bounds the extension at every rational input. -/
theorem hypograph_proper (A : Form d) (b : Rat) (hb : 1 < b)
    (z : Point d) (C : Rat) (hc : Upper A b z C) (n : Nat) (X : Point d) :
    ∃ h, ¬Hypograph A b n X h := by
  obtain ⟨k, hk⟩ := power_exceeds b (C^n * b^((n : Int)*A.value z z - A.value z X)) hb
  refine ⟨(k : Int), fun H => ?_⟩
  have hle := H.2 z C hc
  rw [Rat.zpow_natCast] at hle
  exact (Rat.not_lt.mpr hle) hk

end GaussianMidpoint.TwoFold
