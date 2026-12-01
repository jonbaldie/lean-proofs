import LeanProofs.Results.SparseEdits.Proof

namespace LeanProofs.Results.SparseEdits

private def test (sites : List Int) (w f : Int → Int) : Int :=
  (sites.map fun x => w x * f x).sum

private def roots (xs : List Int) (t : Int) : Int :=
  (xs.map (t - ·)).prod

private theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all <;> omega

private theorem prod_perm {xs ys : List Int} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h <;> simp_all [Int.mul_left_comm]

private theorem test_sub (xs : List Int) (w f g : Int → Int) (a : Int) :
    test xs w (fun x => f x - a * g x) = test xs w f - a * test xs w g := by
  induction xs with
  | nil => simp [test]
  | cons x xs ih =>
    simp only [test, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind only [Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_assoc]

private theorem test_roots (xs rs : List Int) (w : Int → Int) (k : Nat)
    (h : ∀ i ≤ k + rs.length, test xs w (· ^ i) = 0) :
    test xs w (fun x => x ^ k * roots rs x) = 0 := by
  induction rs generalizing k with
  | nil => simpa [roots] using h k (by simp)
  | cons a rs ih =>
    have h1 := ih (k + 1) fun i hi => h i (by simp at *; omega)
    have h0 := ih k fun i hi => h i (by simp at *; omega)
    have he : (fun x => x ^ k * roots (a :: rs) x) =
        (fun x => x ^ (k + 1) * roots rs x - a * (x ^ k * roots rs x)) := by
      funext x
      simp only [roots, List.map_cons, List.prod_cons, Int.pow_succ]
      grind only [Int.sub_mul, Int.mul_sub, Int.mul_comm, Int.mul_assoc]
    rw [he, test_sub, h1, h0]; simp

private theorem roots_zero {xs : List Int} {x : Int} (h : x ∈ xs) : roots xs x = 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hy
    · simp [roots]
    · have := ih hy
      simp_all [roots]

private theorem roots_nonzero {xs : List Int} {x : Int} (h : x ∉ xs) : roots xs x ≠ 0 := by
  induction xs with
  | nil => simp [roots]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    simp [roots, Int.mul_eq_zero, Int.sub_eq_zero, h.1] at *
    omega

private theorem test_root_tail (xs : List Int) (w : Int → Int) (k : Nat) :
    test xs w (fun x => x ^ k * roots xs x) = 0 := by
  let f : Int → Int := fun x => w x * (x ^ k * roots xs x)
  have zero_sum (ys : List Int) (h : ∀ x ∈ ys, f x = 0) : (ys.map f).sum = 0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h y (by simp), Int.zero_add]
      exact ih (fun x hx => h x (by simp [hx]))
  exact zero_sum xs (fun x hx => by simp [f, roots_zero hx])

private theorem signed_roots (xs : List Int) (t : Int) :
    roots (xs.map (- ·)) (-t) = (-1 : Int) ^ xs.length * roots xs t := by
  induction xs with
  | nil => simp [roots]
  | cons a xs ih =>
    simp only [roots, List.map_cons, List.prod_cons, List.length_cons, Int.pow_succ] at ih ⊢
    rw [ih]
    grind only [Int.mul_comm, Int.mul_assoc, Int.neg_mul, Int.mul_neg]

private theorem signed_roots_of_symmetric {xs : List Int} (hn : xs.Nodup)
    (hs : ∀ x : Int, x ∈ xs ↔ -x ∈ xs) (t : Int) :
    roots xs (-t) = (-1 : Int) ^ xs.length * roots xs t := by
  have hmap : (xs.map (- ·)).Nodup := by
    clear hs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hn
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih hn.2⟩
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      have hxy : y = x := by omega
      exact hn.1 (hxy ▸ hy)
  have hp : xs.Perm (xs.map (- ·)) := by
    apply (List.perm_ext_iff_of_nodup hn hmap).mpr
    intro x
    constructor
    · intro hx
      exact List.mem_map.mpr ⟨-x, (hs x).mp hx, by omega⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hs y).mp hy
  exact (prod_perm (hp.map _)).trans (signed_roots xs t)

private theorem mem_erase_of_ne {x y : Int} {xs : List Int} (hne : x ≠ y) :
    x ∈ xs.erase y ↔ x ∈ xs := by
  exact List.mem_erase_of_ne hne

private theorem erase_four {xs : List Int} (hn : xs.Nodup) {p q : Int}
    (hp : p ∈ xs) (hm : -p ∈ xs) (hq : q ∈ xs) (hM : -q ∈ xs) (hord : 0 < p ∧ p < q) :
    ∃ ys : List Int, xs.Perm (p :: -p :: q :: -q :: ys) ∧ ys.Nodup ∧
      ∀ x, x ∈ ys ↔ x ∈ xs ∧ x ≠ p ∧ x ≠ -p ∧ x ≠ q ∧ x ≠ -q := by
  have hm' : -p ∈ xs.erase p := (mem_erase_of_ne (by omega)).mpr hm
  have hq' : q ∈ (xs.erase p).erase (-p) :=
    (mem_erase_of_ne (by omega)).mpr ((mem_erase_of_ne (by omega)).mpr hq)
  have hM' : -q ∈ ((xs.erase p).erase (-p)).erase q :=
    (mem_erase_of_ne (by omega)).mpr
      ((mem_erase_of_ne (by omega)).mpr ((mem_erase_of_ne (by omega)).mpr hM))
  let ys := (((xs.erase p).erase (-p)).erase q).erase (-q)
  have hperm : xs.Perm (p :: -p :: q :: -q :: ys) :=
    (List.perm_cons_erase hp).trans ((List.perm_cons_erase hm').cons _ |>.trans
      (((List.perm_cons_erase hq').trans ((List.perm_cons_erase hM').cons _)).cons _ |>.cons _))
  have hn' := hperm.nodup_iff.mp hn
  simp only [List.nodup_cons] at hn'
  refine ⟨ys, hperm, hn'.2.2.2.2, fun x => ?_⟩
  simp only [List.mem_cons, not_or] at hn'
  constructor
  · intro hx
    exact ⟨hperm.mem_iff.mpr (by simp [hx]), fun h => hn'.1.2.2.2 (h ▸ hx),
      fun h => hn'.2.1.2.2 (h ▸ hx), fun h => hn'.2.2.1.2 (h ▸ hx),
      fun h => hn'.2.2.2.1 (h ▸ hx)⟩
  · rintro ⟨hx, h₁, h₂, h₃, h₄⟩
    simpa [h₁, h₂, h₃, h₄] using hperm.mem_iff.mp hx

private def s (w : Int → Int) (e x : Int) := w x + e * w (-x)
private def d (w : Int → Int) (e x : Int) := w x - e * w (-x)

private theorem radius_relation {xs : List Int} {w : Int → Int} {r : Nat}
    (hn : xs.Nodup) (hs : ∀ x : Int, x ∈ xs ↔ -x ∈ xs) (hlen : xs.length = r + 2)
    (hv : ∀ j < r, test xs w (· ^ j) = 0)
    {p q : Int} (hp : p ∈ xs) (hq : q ∈ xs) (hord : 0 < p ∧ p < q) :
    let e := (-1 : Int) ^ xs.length
    p * d w e p * s w e q = q * d w e q * s w e p := by
  obtain ⟨ys, hperm, hyn, hy⟩ := erase_four hn hp ((hs p).mp hp) hq ((hs q).mp hq) hord
  have hlen' := hperm.length_eq
  simp only [List.length_cons] at hlen'
  have he : (-1 : Int) ^ xs.length = (-1 : Int) ^ ys.length := by
    rw [hlen', Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ]
    simp
  have hys (x : Int) : x ∈ ys ↔ -x ∈ ys := by
    rw [hy, hy, ← hs x]
    constructor <;> intro h <;> refine ⟨h.1, ?_, ?_, ?_, ?_⟩ <;> omega
  have hr := signed_roots_of_symmetric hyn hys
  have h0 := test_roots xs ys w 0 (fun i hi => hv i (by omega))
  have h1 := test_roots xs ys w 1 (fun i hi => hv i (by omega))
  have h0' : s w ((-1 : Int) ^ xs.length) p * roots ys p +
      s w ((-1 : Int) ^ xs.length) q * roots ys q = 0 := by
    rw [test, sum_perm (hperm.map _)] at h0
    simp only [List.map_cons, List.sum_cons, Int.pow_zero, Int.one_mul] at h0
    have ht := test_root_tail ys w 0
    simp only [test, Int.pow_zero, Int.one_mul] at ht
    rw [ht, hr p, hr q] at h0
    simp only [he, s]
    grind only [Int.mul_comm, Int.mul_assoc, Int.add_mul]
  have h1' : p * d w ((-1 : Int) ^ xs.length) p * roots ys p +
      q * d w ((-1 : Int) ^ xs.length) q * roots ys q = 0 := by
    rw [test, sum_perm (hperm.map _)] at h1
    simp only [List.map_cons, List.sum_cons, Int.pow_one] at h1
    have ht := test_root_tail ys w 1
    simp only [test, Int.pow_one] at ht
    rw [ht, hr p, hr q] at h1
    simp only [he, d]
    grind only [Int.mul_comm, Int.mul_assoc, Int.sub_mul, Int.neg_mul, Int.mul_neg]
  have hnp : roots ys p ≠ 0 := roots_nonzero (fun h => (hy p).mp h |>.2.1 rfl)
  have hm0 := congrArg (· * (q * d w ((-1 : Int) ^ xs.length) q)) h0'
  have hm1 := congrArg (· * s w ((-1 : Int) ^ xs.length) q) h1'
  change _ = _
  have hz : (p * d w ((-1 : Int) ^ xs.length) p * s w ((-1 : Int) ^ xs.length) q -
      q * d w ((-1 : Int) ^ xs.length) q * s w ((-1 : Int) ^ xs.length) p) * roots ys p = 0 := by
    grind only [Int.mul_comm, Int.mul_assoc, Int.add_mul, Int.sub_mul]
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz).resolve_right hnp)

private theorem sign_pow (n : Nat) : (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
  induction n with
  | zero => simp
  | succ n ih => rcases ih with h | h <;> simp [Int.pow_succ, h]

private theorem mixed_values {a b : Int} (ha : Allowed a) (hb : Allowed b)
    (hs : a + b ≠ 0) (hd : a - b ≠ 0) :
    ((a + b = 3 ∨ a + b = -3) ∧ (a - b = 1 ∨ a - b = -1)) ∨
    ((a + b = 1 ∨ a + b = -1) ∧ (a - b = 3 ∨ a - b = -3)) := by
  unfold Allowed at ha hb
  omega

private theorem mixed_radius_ratio {a b c d' p q : Int} (hp : 0 < p) (hpq : p < q)
    (ha : Allowed a) (hb : Allowed b) (hc : Allowed c) (hd' : Allowed d')
    (hs : a + b ≠ 0) (hd : a - b ≠ 0) (ht : c + d' ≠ 0) (he : c - d' ≠ 0)
    (h : p * (a - b) * (c + d') = q * (c - d') * (a + b)) : q = 9 * p := by
  rcases mixed_values ha hb hs hd with ⟨h₁ | h₁, h₂ | h₂⟩ | ⟨h₁ | h₁, h₂ | h₂⟩ <;>
    rcases mixed_values hc hd' ht he with ⟨h₃ | h₃, h₄ | h₄⟩ | ⟨h₃ | h₃, h₄ | h₄⟩ <;>
    rw [h₁, h₂, h₃, h₄] at h <;> omega

/-- At support size `r + 2`, reflection-symmetric sites with three positive radii and
cap-two weights cannot mix the two reflection parities. -/
theorem cap_two_reflection_rigidity {xs : List Int} {w : Int → Int} {r : Nat}
    (hn : xs.Nodup) (hs : ∀ x : Int, x ∈ xs ↔ -x ∈ xs) (hlen : xs.length = r + 2)
    (hc : ∀ x ∈ xs, Allowed (w x))
    (hv : ∀ j < r, (xs.map fun x => w x * x ^ j).sum = 0)
    {p q t : Int} (hp : p ∈ xs) (hq : q ∈ xs) (ht : t ∈ xs)
    (hord : 0 < p ∧ p < q ∧ q < t) :
    (∀ x ∈ xs, 0 < x → w (-x) = w x) ∨ (∀ x ∈ xs, 0 < x → w (-x) = -w x) := by
  let e : Int := (-1 : Int) ^ xs.length
  have hsign : e = 1 ∨ e = -1 := sign_pow _
  have hal (x : Int) (hx : x ∈ xs) : Allowed (e * w (-x)) := by
    have hw := hc (-x) ((hs x).mp hx)
    unfold Allowed at hw ⊢
    rcases hsign with he | he <;> rw [he] <;> omega
  have hnon (x : Int) (hx : x ∈ xs) : ¬ (s w e x = 0 ∧ d w e x = 0) := by
    have hw := hc x hx
    unfold Allowed at hw
    unfold s d
    omega
  have hrel (x y : Int) (hx : x ∈ xs) (hy : y ∈ xs) (hxp : 0 < x) (hyp : 0 < y) :
      x * d w e x * s w e y = y * d w e y * s w e x := by
    rcases Int.lt_trichotomy x y with h | rfl | h
    · exact radius_relation hn hs hlen hv hx hy ⟨hxp, h⟩
    · rfl
    · exact (radius_relation hn hs hlen hv hy hx ⟨hyp, h⟩).symm
  have propagate_s (x : Int) (hx : x ∈ xs) (hxpos : 0 < x) (h : s w e x = 0) :
      ∀ y ∈ xs, 0 < y → s w e y = 0 := by
    intro y hy hypos
    have hh := hrel x y hx hy hxpos hypos
    rw [h, Int.mul_zero] at hh
    exact (Int.mul_eq_zero.mp hh).resolve_left (Int.mul_ne_zero (by omega)
      (fun hd => hnon x hx ⟨h, hd⟩))
  have propagate_d (x : Int) (hx : x ∈ xs) (hxpos : 0 < x) (h : d w e x = 0) :
      ∀ y ∈ xs, 0 < y → d w e y = 0 := by
    intro y hy hypos
    have hh := hrel x y hx hy hxpos hypos
    rw [h, Int.mul_zero, Int.zero_mul] at hh
    have hh' := (Int.mul_eq_zero.mp hh.symm).resolve_right (fun hd => hnon x hx ⟨hd, h⟩)
    exact (Int.mul_eq_zero.mp hh').resolve_left (by omega)
  have pure : (∀ x ∈ xs, 0 < x → s w e x = 0) ∨ (∀ x ∈ xs, 0 < x → d w e x = 0) := by
    by_cases hs' : ∃ x ∈ xs, 0 < x ∧ s w e x = 0
    · obtain ⟨x, hx, hxp, hz⟩ := hs'
      exact Or.inl (propagate_s x hx hxp hz)
    by_cases hd' : ∃ x ∈ xs, 0 < x ∧ d w e x = 0
    · obtain ⟨x, hx, hxp, hz⟩ := hd'
      exact Or.inr (propagate_d x hx hxp hz)
    exfalso
    have hsx (x : Int) (hx : x ∈ xs) (hxp : 0 < x) : s w e x ≠ 0 :=
      fun hz => hs' ⟨x, hx, hxp, hz⟩
    have hdx (x : Int) (hx : x ∈ xs) (hxp : 0 < x) : d w e x ≠ 0 :=
      fun hz => hd' ⟨x, hx, hxp, hz⟩
    have ratio (x y : Int) (hx : x ∈ xs) (hy : y ∈ xs) (hxp : 0 < x) (hxy : x < y) :
        y = 9 * x := by
      have hyp : 0 < y := by omega
      exact mixed_radius_ratio hxp hxy (hc x hx) (hal x hx) (hc y hy) (hal y hy)
        (hsx x hx hxp) (hdx x hx hxp) (hsx y hy hyp) (hdx y hy hyp) (hrel x y hx hy hxp hyp)
    have := ratio p q hp hq hord.1 hord.2.1
    have := ratio p t hp ht hord.1 (by omega)
    omega
  rcases hsign with he | he <;> rcases pure with hall | hall
  · right; intro x hx hxp; have h := hall x hx hxp; unfold s at h; rw [he] at h; omega
  · left; intro x hx hxp; have h := hall x hx hxp; unfold d at h; rw [he] at h; omega
  · left; intro x hx hxp; have h := hall x hx hxp; unfold s at h; rw [he] at h; omega
  · right; intro x hx hxp; have h := hall x hx hxp; unfold d at h; rw [he] at h; omega

private theorem reflected_sum (pos : List Int) (w : Int → Int) (j : Nat)
    (hs : ∀ x ∈ pos, w (-x) = w x) :
    test (pos.map (- ·)) w (· ^ j) = (-1 : Int) ^ (j % 2) * test pos w (· ^ j) := by
  induction pos with
  | nil => simp [test]
  | cons x pos ih =>
    change w (-x) * (-x) ^ j + test (pos.map (- ·)) w (· ^ j) =
      (-1 : Int) ^ (j % 2) * (w x * x ^ j + test pos w (· ^ j))
    rw [hs x (by simp), Int.neg_pow, ih (fun y hy => hs y (by simp [hy]))]
    grind only [Int.mul_comm, Int.mul_assoc, Int.mul_add]

private theorem paired_sum (pos : List Int) (w : Int → Int) (j : Nat)
    (hs : ∀ x ∈ pos, w (-x) = w x) :
    test (pos ++ pos.map (- ·)) w (· ^ j) =
      test pos w (· ^ j) + (-1 : Int) ^ (j % 2) * test pos w (· ^ j) := by
  have hadd : test (pos ++ pos.map (- ·)) w (· ^ j) =
      test pos w (· ^ j) + test (pos.map (- ·)) w (· ^ j) := by
    simp [test]
  rw [hadd, reflected_sum pos w j hs]

/-- Pairing equal weights at opposite sites replaces the first `2 * r` moments
by the first `r` moments on the squared radii. -/
theorem symmetric_moments_iff_folded {pos : List Int} {w : Int → Int} {r : Nat}
    (hs : ∀ x ∈ pos, w (-x) = w x) :
    (∀ j < 2 * r, ((pos ++ pos.map (- ·)).map fun x => w x * x ^ j).sum = 0) ↔
    (∀ k < r, (pos.map fun x => w x * (x ^ 2) ^ k).sum = 0) := by
  have even_sum (k : Nat) : test (pos ++ pos.map (- ·)) w (· ^ (2 * k)) =
      2 * test pos w (fun x => (x ^ 2) ^ k) := by
    have hmod : (2 * k) % 2 = 0 := by omega
    rw [paired_sum pos w (2 * k) hs, hmod]
    simp only [Int.pow_zero, Int.one_mul, test, Int.pow_mul]
    omega
  have odd_sum (j : Nat) (hmod : j % 2 = 1) :
      test (pos ++ pos.map (- ·)) w (· ^ j) = 0 := by
    rw [paired_sum pos w j hs, hmod, Int.pow_one, Int.neg_one_mul]
    omega
  constructor
  · intro h k hk
    have hh : test (pos ++ pos.map (- ·)) w (· ^ (2 * k)) = 0 := h (2 * k) (by omega)
    rw [even_sum] at hh
    exact (Int.mul_eq_zero.mp hh).resolve_left (by decide)
  · intro h j hj
    change test (pos ++ pos.map (- ·)) w (· ^ j) = 0
    by_cases hmod : j % 2 = 1
    · exact odd_sum j hmod
    · have heq : j = 2 * (j / 2) := by omega
      have hf : test pos w (fun x => (x ^ 2) ^ (j / 2)) = 0 := h (j / 2) (by omega)
      calc
        test (pos ++ pos.map (- ·)) w (· ^ j) =
            test (pos ++ pos.map (- ·)) w (· ^ (2 * (j / 2))) :=
          congrArg (fun i : Nat => test (pos ++ pos.map (- ·)) w (· ^ i)) heq
        _ = 0 := by rw [even_sum, hf, Int.mul_zero]

end LeanProofs.Results.SparseEdits
