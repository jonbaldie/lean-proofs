import LeanProofs.Research.ReeveTails.Profile

namespace ReeveTails

open Lean.Grind Std

structure P where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

namespace P

def zero : P := ⟨0, 0, 0⟩

def add (p q : P) : P := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩

def sub (p q : P) : P := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩

def neg (p : P) : P := ⟨-p.x, -p.y, -p.z⟩

def smulNat (m : Nat) (p : P) : P := ⟨(m : Int) * p.x, (m : Int) * p.y, (m : Int) * p.z⟩

def sum (xs : List P) : P := ⟨(xs.map P.x).sum, (xs.map P.y).sum, (xs.map P.z).sum⟩

theorem ext {p q : P} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  simp_all

@[simp] theorem sum_nil : sum [] = zero := rfl

@[simp] theorem sum_cons (p : P) (xs : List P) : sum (p :: xs) = p.add (sum xs) := rfl

@[simp] theorem add_zero (p : P) : p.add zero = p := by
  apply ext <;> simp [add, zero]

@[simp] theorem zero_add (p : P) : zero.add p = p := by
  apply ext <;> simp [add, zero]

theorem add_assoc (p q r : P) : (p.add q).add r = p.add (q.add r) := by
  apply ext <;> simp [add, Int.add_assoc]

@[simp] theorem add_sub_cancel (p q : P) : (p.add q).sub p = q := by
  apply ext <;> simp [sub, add] <;> omega

@[simp] theorem add_sub_self (p q : P) : p.add (q.sub p) = q := by
  apply ext <;> simp [sub, add] <;> omega

theorem sum_translate (p : P) (xs : List P) :
    sum (xs.map p.add) = (smulNat xs.length p).add (sum xs) := by
  induction xs with
  | nil => apply ext <;> simp [smulNat, add, zero]
  | cons q xs ih =>
    simp only [List.map_cons, sum_cons, ih, List.length_cons]
    apply ext <;> simp only [smulNat, add, Int.natCast_succ, Int.add_mul, Int.one_mul] <;> omega

theorem sum_replicate_zero (n : Nat) : sum (List.replicate n zero) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

end P

def l₁ (p : P) : Int := 2 * p.x - p.z
def l₂ (p : P) : Int := 2 * p.y - p.z
def l₃ (p : P) : Int := p.z
def l₄ (p : P) : Int := -2 * p.x - 2 * p.y + p.z

def sqNorm (p : P) : Int := p.x^2 + p.y^2 + p.z^2

def size (p : P) : Nat := p.x.natAbs + p.y.natAbs + p.z.natAbs

def a (N : Nat) : P := ⟨2 * (N : Int), 2 * (N : Int), 2 * (N : Int)⟩

def e₁ : P := ⟨1, 0, 0⟩
def e₂ : P := ⟨0, 1, 0⟩
def left : P := ⟨1, 1, 0⟩
def mid : P := ⟨1, 1, 1⟩
def right : P := ⟨1, 1, 2⟩

/-- The lattice points in the active chord intervals of the four forms. -/
def Contact (p : P) : Prop :=
  0 ≤ l₁ p ∧ l₁ p ≤ 2 ∧ 0 ≤ l₂ p ∧ l₂ p ≤ 2 ∧ 0 ≤ l₃ p ∧ l₃ p ≤ 2 ∧
    -2 ≤ l₄ p ∧ l₄ p ≤ 0

theorem contact_iff_vertices (p : P) :
    Contact p ↔ p = P.zero ∨ p = e₁ ∨ p = e₂ ∨ p = right := by
  rcases p with ⟨x, y, z⟩
  simp only [Contact, l₁, l₂, l₃, l₄, P.zero, e₁, e₂, right, P.mk.injEq]
  omega

theorem contact_even {p : P} (h : Contact p) : p.z % 2 = 0 := by
  rcases (contact_iff_vertices p).mp h with rfl | rfl | rfl | rfl <;> decide

private theorem natAbs_le_sq (x : Int) : (x.natAbs : Int) ≤ x^2 := by
  rw [Int.pow_succ, Int.pow_one, ← Int.natAbs_mul_self]
  exact Int.ofNat_le.mpr (Nat.le_mul_self _)

theorem size_le_sqNorm (p : P) : (size p : Int) ≤ sqNorm p := by
  simp only [size, sqNorm, Int.natCast_add]
  have hx := natAbs_le_sq p.x
  have hy := natAbs_le_sq p.y
  have hz := natAbs_le_sq p.z
  omega

def target (N m : Nat) (offset : P) : P := (P.smulNat m (a N)).add offset

structure Fiber (N m : Nat) (offset : P) (xs : List P) : Prop where
  length_eq : xs.length = m
  sum_eq : P.sum xs = target N m offset

def relative (N : Nat) (xs : List P) : List P := xs.map (·.sub (a N))

@[simp] theorem relative_length (N : Nat) (xs : List P) :
    (relative N xs).length = xs.length := by simp [relative]

@[simp] theorem translate_relative (N : Nat) (xs : List P) :
    (relative N xs).map (a N).add = xs := by
  simp [relative, List.map_map, Function.comp_def]

@[simp] theorem relative_translate (N : Nat) (xs : List P) :
    relative N (xs.map (a N).add) = xs := by
  simp [relative, List.map_map, Function.comp_def]

theorem fiber_relative {N m : Nat} {offset : P} {xs : List P} (h : Fiber N m offset xs) :
    P.sum (relative N xs) = offset := by
  have hsum := P.sum_translate (a N) (relative N xs)
  rw [translate_relative, relative_length, h.length_eq, h.sum_eq] at hsum
  unfold target at hsum
  simpa using congrArg (·.sub (P.smulNat m (a N))) hsum.symm

theorem fiber_translate {N m : Nat} {offset : P} {xs : List P}
    (hlen : xs.length = m) (hsum : P.sum xs = offset) :
    Fiber N m offset (xs.map (a N).add) :=
  ⟨by simpa using hlen, by rw [P.sum_translate, hlen, hsum, target]⟩

theorem exists_odd_of_sum_odd (xs : List P) (h : (P.sum xs).z % 2 = 1) :
    ∃ p ∈ xs, p.z % 2 = 1 := by
  induction xs with
  | nil => simp [P.zero] at h
  | cons p xs ih =>
    by_cases hp : p.z % 2 = 1
    · exact ⟨p, by simp, hp⟩
    have ht : (P.sum xs).z % 2 = 1 := by
      simp only [P.sum_cons, P.add] at h
      omega
    obtain ⟨q, hq, ho⟩ := ih ht
    exact ⟨q, by simp [hq], ho⟩

def rowSize (xs : List P) : Nat := (xs.map size).sum

def E (p : P) : Int := G (l₁ p) + G (l₂ p) + G (l₃ p) + G (l₄ p) + sqNorm p

theorem size_le_E (p : P) : (size p : Int) ≤ E p := by
  have h₁ := G_nonneg (l₁ p)
  have h₂ := G_nonneg (l₂ p)
  have h₃ := G_nonneg (l₃ p)
  have h₄ := G_nonneg (l₄ p)
  have hs := size_le_sqNorm p
  unfold E
  omega

theorem E_nonneg (p : P) : 0 ≤ E p := by
  have h := size_le_E p
  omega

theorem E_neg (p : P) : E p.neg = E p := by
  have h₁ : l₁ p.neg = -l₁ p := by simp [l₁, P.neg]; omega
  have h₂ : l₂ p.neg = -l₂ p := by simp [l₂, P.neg]; omega
  have h₃ : l₃ p.neg = -l₃ p := rfl
  have h₄ : l₄ p.neg = -l₄ p := by simp [l₄, P.neg]; omega
  have hq : sqNorm p.neg = sqNorm p := by simp only [sqNorm, P.neg]; grind
  simp only [E, h₁, h₂, h₃, h₄, hq, G_even]

private def lastIndex (N : Nat) : Int := -3 * (N : Int) - 1

def linear (N : Nat) (p : P) : Int :=
  slope N * l₁ p + slope N * l₂ p + slope N * l₃ p + slope (lastIndex N) * l₄ p +
    4 * (N : Int) * (p.x + p.y + p.z)

theorem linear_add (N : Nat) (p q : P) :
    linear N (p.add q) = linear N p + linear N q := by
  simp only [linear, P.add, l₁, l₂, l₃, l₄]
  grind

@[simp] theorem linear_zero (N : Nat) : linear N P.zero = 0 := by
  simp [linear, P.zero, l₁, l₂, l₃, l₄]

def chordGap (N : Nat) (p : P) : Int :=
  gap N (2 * (N : Int) + l₁ p) + gap N (2 * (N : Int) + l₂ p) +
    gap N (2 * (N : Int) + l₃ p) + gap (lastIndex N) (-6 * (N : Int) + l₄ p)

def residual (N : Nat) (p : P) : Int := chordGap N p + sqNorm p

private theorem chord_base_add (j s d : Int) (h : 2*j ≤ s ∧ s ≤ 2*j+2) :
    G (s+d) = G s + slope j * d + gap j (s+d) := by
  have hs := gap_eq_zero j s h.1 h.2
  simp only [gap, sec] at hs ⊢
  grind

theorem energy_translate (N : Nat) (p : P) :
    E ((a N).add p) = E (a N) + linear N p + residual N p := by
  have h₁ : l₁ ((a N).add p) = 2 * (N : Int) + l₁ p := by simp [l₁, a, P.add]; omega
  have h₂ : l₂ ((a N).add p) = 2 * (N : Int) + l₂ p := by simp [l₂, a, P.add]; omega
  have h₃ : l₃ ((a N).add p) = 2 * (N : Int) + l₃ p := rfl
  have h₄ : l₄ ((a N).add p) = -6 * (N : Int) + l₄ p := by simp [l₄, a, P.add]; omega
  have b₁ : l₁ (a N) = 2 * (N : Int) := by simp [l₁, a]; omega
  have b₂ : l₂ (a N) = 2 * (N : Int) := by simp [l₂, a]; omega
  have b₃ : l₃ (a N) = 2 * (N : Int) := rfl
  have b₄ : l₄ (a N) = -6 * (N : Int) := by simp [l₄, a]; omega
  have hf := chord_base_add (lastIndex N) (-6 * (N : Int)) (l₄ p) (by
    unfold lastIndex
    omega)
  simp only [E, h₁, h₂, h₃, h₄, b₁, b₂, b₃, b₄]
  rw [chord_base_add (N : Int) (2 * (N : Int)) (l₁ p) (by omega),
    chord_base_add (N : Int) (2 * (N : Int)) (l₂ p) (by omega),
    chord_base_add (N : Int) (2 * (N : Int)) (l₃ p) (by omega), hf]
  have hq : sqNorm ((a N).add p) = sqNorm (a N) +
      4 * (N : Int) * (p.x + p.y + p.z) + sqNorm p := by
    simp only [sqNorm, a, P.add]
    grind
  simp only [linear, residual, chordGap, hq]
  omega

private theorem chordGap_nonneg (N : Nat) (p : P) : 0 ≤ chordGap N p := by
  unfold chordGap
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
    (gap_nonneg ..) (gap_nonneg ..)) (gap_nonneg ..)) (gap_nonneg ..)

theorem residual_lower (N : Nat) (p : P) : (size p : Int) ≤ residual N p := by
  have h := chordGap_nonneg N p
  have hs := size_le_sqNorm p
  unfold residual
  omega

private theorem outside_gap (N : Nat) (j s : Int)
    (hj : j = (N : Int) ∨ j = lastIndex N) (hs : s < 2*j ∨ 2*j+2 < s) :
    (N : Int)^2 ≤ gap j s := by
  by_cases hN : 4 ≤ N
  · exact gap_ge_sq N j s (by omega) hj hs
  have h := gap_ge_min_jump j s hs
  have ha := slope_jump j
  have hb := slope_jump (j+1)
  rw [show j+1-1 = j by omega] at hb
  have hc : (N : Int)^2 ≤ 16 := by
    have ht := Int.mul_le_mul_of_nonneg_right (show (N : Int) ≤ 4 by omega)
      (show 0 ≤ (N : Int) by omega)
    have hu := Int.mul_le_mul_of_nonneg_left (show (N : Int) ≤ 4 by omega)
      (show (0 : Int) ≤ 4 by decide)
    simpa [Int.pow_succ] using Int.le_trans ht hu
  have hja : 0 ≤ j^2 := OrderedRing.sq_nonneg
  have hjb : 0 ≤ (j+1)^2 := OrderedRing.sq_nonneg
  exact Int.le_trans (Int.le_trans hc (Int.le_min.mpr ⟨by omega, by omega⟩)) h

theorem residual_odd_lower (N : Nat) (p : P) (h : p.z % 2 = 1) :
    (N : Int)^2 + (size p : Int) ≤ residual N p := by
  have hnc : ¬ Contact p := by
    intro hc
    have he := contact_even hc
    omega
  have hs := size_le_sqNorm p
  have h₁ := gap_nonneg (N : Int) (2 * (N : Int) + l₁ p)
  have h₂ := gap_nonneg (N : Int) (2 * (N : Int) + l₂ p)
  have h₃ := gap_nonneg (N : Int) (2 * (N : Int) + l₃ p)
  have h₄ := gap_nonneg (lastIndex N) (-6 * (N : Int) + l₄ p)
  have outside : (l₁ p < 0 ∨ 2 < l₁ p) ∨ (l₂ p < 0 ∨ 2 < l₂ p) ∨
      (l₃ p < 0 ∨ 2 < l₃ p) ∨ (l₄ p < -2 ∨ 0 < l₄ p) := by
    unfold Contact at hnc
    omega
  unfold residual chordGap
  rcases outside with h₁' | h₂' | h₃' | h₄'
  · have hg := outside_gap N N (2 * (N : Int) + l₁ p) (Or.inl rfl) (by omega)
    omega
  · have hg := outside_gap N N (2 * (N : Int) + l₂ p) (Or.inl rfl) (by omega)
    omega
  · have hg := outside_gap N N (2 * (N : Int) + l₃ p) (Or.inl rfl) (by omega)
    omega
  · have hg := outside_gap N (lastIndex N) (-6 * (N : Int) + l₄ p) (Or.inr rfl) (by
      unfold lastIndex
      omega)
    omega

theorem residual_contact (N : Nat) {p : P} (h : Contact p) : residual N p = sqNorm p := by
  rcases h with ⟨hl₁, hr₁, hl₂, hr₂, hl₃, hr₃, hl₄, hr₄⟩
  have h₁ := gap_eq_zero (N : Int) (2 * (N : Int) + l₁ p) (by omega) (by omega)
  have h₂ := gap_eq_zero (N : Int) (2 * (N : Int) + l₂ p) (by omega) (by omega)
  have h₃ := gap_eq_zero (N : Int) (2 * (N : Int) + l₃ p) (by omega) (by omega)
  have h₄ := gap_eq_zero (lastIndex N) (-6 * (N : Int) + l₄ p)
    (by unfold lastIndex; omega) (by unfold lastIndex; omega)
  simp [residual, chordGap, h₁, h₂, h₃, h₄]

@[simp] theorem residual_zero (N : Nat) : residual N P.zero = 0 :=
  residual_contact N ((contact_iff_vertices _).mpr (Or.inl rfl))

@[simp] theorem residual_e₁ (N : Nat) : residual N e₁ = 1 :=
  residual_contact N ((contact_iff_vertices _).mpr (Or.inr (Or.inl rfl)))

@[simp] theorem residual_e₂ (N : Nat) : residual N e₂ = 1 :=
  residual_contact N ((contact_iff_vertices _).mpr (Or.inr (Or.inr (Or.inl rfl))))

@[simp] theorem residual_right (N : Nat) : residual N right = 6 :=
  residual_contact N ((contact_iff_vertices _).mpr (Or.inr (Or.inr (Or.inr rfl))))

def residualNat (N : Nat) (p : P) : Nat := (residual N p).toNat

theorem residualNat_cast (N : Nat) (p : P) : (residualNat N p : Int) = residual N p := by
  have h := residual_lower N p
  unfold residualNat
  omega

theorem residualNat_lower (N : Nat) (p : P) : size p ≤ residualNat N p := by
  have h := residual_lower N p
  rw [← residualNat_cast] at h
  exact Int.ofNat_le.mp h

theorem residualNat_odd_lower (N : Nat) (p : P) (h : p.z % 2 = 1) :
    N^2 + size p ≤ residualNat N p := by
  have h := residual_odd_lower N p h
  rw [← residualNat_cast, ← Int.natCast_pow, ← Int.natCast_add] at h
  exact Int.ofNat_le.mp h

def cost (xs : List P) : Int := (xs.map E).sum

def baseline (N m : Nat) (offset : P) : Int := (m : Int) * E (a N) + linear N offset

theorem linear_sum (N : Nat) (xs : List P) :
    (xs.map (linear N)).sum = linear N (P.sum xs) := by
  induction xs with
  | nil => simp
  | cons p xs ih => simp [ih, linear_add]

theorem cost_translate (N : Nat) (xs : List P) :
    cost (xs.map (a N).add) =
      baseline N xs.length (P.sum xs) + (xs.map (residual N)).sum := by
  induction xs with
  | nil => simp [cost, baseline]
  | cons p xs ih =>
    simp only [List.map_cons, cost, List.sum_cons, List.length_cons, baseline, P.sum_cons,
      linear_add, energy_translate, Int.natCast_succ, Int.add_mul, Int.one_mul] at ih ⊢
    omega

theorem fiber_cost {N m : Nat} {offset : P} {xs : List P} (h : Fiber N m offset xs) :
    cost xs = baseline N m offset + ((relative N xs).map (residual N)).sum := by
  have ht := cost_translate N (relative N xs)
  simpa only [translate_relative, relative_length, h.length_eq, fiber_relative h] using ht

private theorem sum_cast {α : Type} (f : α → Nat) (xs : List α) :
    (xs.map (fun x => (f x : Int))).sum = ((xs.map f).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem residual_sum_lower (N : Nat) (xs : List P) :
    (rowSize xs : Int) ≤ (xs.map (residual N)).sum := by
  induction xs with
  | nil => change (0 : Int) ≤ 0; omega
  | cons p xs ih =>
    simp only [rowSize, List.map_cons, List.sum_cons, Int.natCast_add] at ih ⊢
    have hp := residual_lower N p
    omega

theorem residual_sum_odd_lower (N : Nat) (xs : List P) (h : ∃ p ∈ xs, p.z % 2 = 1) :
    (N : Int)^2 + (rowSize xs : Int) ≤ (xs.map (residual N)).sum := by
  induction xs with
  | nil => simp at h
  | cons p xs ih =>
    obtain ⟨q, hq, ho⟩ := h
    simp only [rowSize, List.map_cons, List.sum_cons, Int.natCast_add] at ih ⊢
    rcases List.mem_cons.mp hq with rfl | hq
    · have hhead := residual_odd_lower N q ho
      have htail := residual_sum_lower N xs
      unfold rowSize at htail
      omega
    · have hhead := residual_lower N p
      have htail := ih ⟨q, hq, ho⟩
      omega

theorem mid_cost_lower {N m : Nat} {xs : List P} (h : Fiber N m mid xs) :
    baseline N m mid + (N : Int)^2 + (rowSize (relative N xs) : Int) ≤ cost xs := by
  rw [fiber_cost h]
  have hsum := fiber_relative h
  have hodd := exists_odd_of_sum_odd (relative N xs) (by rw [hsum]; decide)
  have hl := residual_sum_odd_lower N (relative N xs) hodd
  omega

private theorem residualNat_zero_row (N n : Nat) :
    ((List.replicate n P.zero).map (residualNat N)).sum = 0 := by
  simp [residualNat]

theorem left_offsets (N m : Nat) (hm : 2 ≤ m) :
    ∃ xs : List P, xs.length = m ∧ P.sum xs = left ∧
      (xs.map (residualNat N)).sum = 2 := by
  refine ⟨e₁ :: e₂ :: List.replicate (m - 2) P.zero, ?_, ?_, ?_⟩
  · simp; omega
  · simp [P.sum_replicate_zero]
    decide
  · simpa only [List.map_cons, List.sum_cons, residualNat_zero_row] using
      (show residualNat N e₁ + (residualNat N e₂ + 0) = 2 by simp [residualNat])

theorem right_offsets (N m : Nat) (hm : 2 ≤ m) :
    ∃ xs : List P, xs.length = m ∧ P.sum xs = right ∧
      (xs.map (residualNat N)).sum = 6 := by
  refine ⟨right :: List.replicate (m - 1) P.zero, ?_, by simp [P.sum_replicate_zero], ?_⟩
  · simp; omega
  · simpa only [List.map_cons, List.sum_cons, residualNat_zero_row] using
      (show residualNat N right + 0 = 6 by simp [residualNat])

private theorem offset_witness {N m n : Nat} {p : P} {xs : List P}
    (hl : xs.length = m) (hs : P.sum xs = p) (hc : (xs.map (residualNat N)).sum = n) :
    ∃ ys, Fiber N m p ys ∧ cost ys = baseline N m p + (n : Int) := by
  refine ⟨xs.map (a N).add, fiber_translate hl hs, ?_⟩
  rw [cost_translate, hl, hs]
  have hr := sum_cast (residualNat N) xs
  simp only [residualNat_cast, hc] at hr
  rw [hr]

theorem left_witness (N m : Nat) (hm : 2 ≤ m) :
    ∃ xs, Fiber N m left xs ∧ cost xs = baseline N m left + 2 := by
  obtain ⟨xs, hl, hs, hc⟩ := left_offsets N m hm
  exact offset_witness hl hs hc

theorem right_witness (N m : Nat) (hm : 2 ≤ m) :
    ∃ xs, Fiber N m right xs ∧ cost xs = baseline N m right + 6 := by
  obtain ⟨xs, hl, hs, hc⟩ := right_offsets N m hm
  exact offset_witness hl hs hc

theorem target_midpoint (N m : Nat) :
    (target N m left).add (target N m right) = (target N m mid).add (target N m mid) := by
  apply P.ext <;> simp only [target, P.add, left, right, mid] <;> omega

theorem baseline_midpoint (N m : Nat) :
    baseline N m left + baseline N m right = 2 * baseline N m mid := by
  have h : left.add right = mid.add mid := by decide
  have ht := congrArg (linear N) h
  simp only [linear_add] at ht
  unfold baseline
  omega

/-- The zero set of the chord gap is exactly the four lattice vertices. -/
theorem chordGap_zero_iff (N : Nat) (p : P) : chordGap N p = 0 ↔ Contact p := by
  constructor
  · intro h
    have h₁ := gap_nonneg (N : Int) (2 * (N : Int) + l₁ p)
    have h₂ := gap_nonneg (N : Int) (2 * (N : Int) + l₂ p)
    have h₃ := gap_nonneg (N : Int) (2 * (N : Int) + l₃ p)
    have h₄ := gap_nonneg (lastIndex N) (-6 * (N : Int) + l₄ p)
    unfold chordGap at h
    have e₁ := (gap_eq_zero_iff _ _).mp (show gap N (2 * (N : Int) + l₁ p) = 0 by omega)
    have e₂ := (gap_eq_zero_iff _ _).mp (show gap N (2 * (N : Int) + l₂ p) = 0 by omega)
    have e₃ := (gap_eq_zero_iff _ _).mp (show gap N (2 * (N : Int) + l₃ p) = 0 by omega)
    have e₄ := (gap_eq_zero_iff _ _).mp
      (show gap (lastIndex N) (-6 * (N : Int) + l₄ p) = 0 by omega)
    unfold Contact lastIndex at *
    omega
  · intro h
    have he := residual_contact N h
    unfold residual at he
    omega

structure RatPoint where
  x : Rat
  y : Rat
  z : Rat

def P.toRat (p : P) : RatPoint := ⟨p.x, p.y, p.z⟩

def RatPoint.mix (t : Rat) (p q : RatPoint) : RatPoint :=
  ⟨t * p.x + (1-t) * q.x, t * p.y + (1-t) * q.y, t * p.z + (1-t) * q.z⟩

def RatPoint.sqNorm (p : RatPoint) : Rat := p.x^2 + p.y^2 + p.z^2

def RatPoint.sqDist (p q : RatPoint) : Rat :=
  (p.x-q.x)^2 + (p.y-q.y)^2 + (p.z-q.z)^2

def energyRat (p : RatPoint) : Rat :=
  profileRat (2 * p.x - p.z) + profileRat (2 * p.y - p.z) +
    profileRat p.z + profileRat (-2 * p.x - 2 * p.y + p.z) + p.sqNorm

theorem energyRat_toRat (p : P) : energyRat p.toRat = (E p : Rat) := by
  have h₁ := profileRat_intCast (l₁ p)
  have h₂ := profileRat_intCast (l₂ p)
  have h₄ := profileRat_intCast (l₄ p)
  simp only [l₁, l₂, l₄] at h₁ h₂ h₄
  push_cast at h₁ h₂ h₄
  simp only [energyRat, E, P.toRat, RatPoint.sqNorm, sqNorm, l₁, l₂, l₃, l₄]
  push_cast
  rw [h₁, h₂, profileRat_intCast, h₄]

theorem energyRat_strong_convex {t : Rat} (ht : 0 ≤ t) (ht' : t ≤ 1) (p q : RatPoint) :
    energyRat (RatPoint.mix t p q) + t * (1-t) * p.sqDist q ≤
      t * energyRat p + (1-t) * energyRat q := by
  have h₁ := profileRat_convex (x := 2*p.x-p.z) (u := 2*q.x-q.z) ht ht'
  have h₂ := profileRat_convex (x := 2*p.y-p.z) (u := 2*q.y-q.z) ht ht'
  have h₃ := profileRat_convex (x := p.z) (u := q.z) ht ht'
  have h₄ := profileRat_convex (x := -2*p.x-2*p.y+p.z) (u := -2*q.x-2*q.y+q.z) ht ht'
  have hl₁ : 2 * (RatPoint.mix t p q).x - (RatPoint.mix t p q).z =
      t * (2*p.x-p.z) + (1-t) * (2*q.x-q.z) := by simp only [RatPoint.mix]; grind
  have hl₂ : 2 * (RatPoint.mix t p q).y - (RatPoint.mix t p q).z =
      t * (2*p.y-p.z) + (1-t) * (2*q.y-q.z) := by simp only [RatPoint.mix]; grind
  have hl₄ : -2 * (RatPoint.mix t p q).x - 2 * (RatPoint.mix t p q).y + (RatPoint.mix t p q).z =
      t * (-2*p.x-2*p.y+p.z) + (1-t) * (-2*q.x-2*q.y+q.z) := by simp only [RatPoint.mix]; grind
  have hsq : (RatPoint.mix t p q).sqNorm + t * (1-t) * p.sqDist q =
      t * p.sqNorm + (1-t) * q.sqNorm := by
    simp only [RatPoint.mix, RatPoint.sqNorm, RatPoint.sqDist]
    grind
  simp only [energyRat, hl₁, hl₂, hl₄] at ⊢
  change _ + profileRat (t * p.z + (1-t) * q.z) + _ + (RatPoint.mix t p q).sqNorm + _ ≤ _
  grind

/-- The integer midpoint inequality with the quadratic distance correction. -/
theorem E_strong_midpoint {p q r : P} (h : p.add q = r.add r) :
    4 * E r + sqNorm (p.sub q) ≤ 2 * (E p + E q) := by
  have hx := congrArg P.x h
  have hy := congrArg P.y h
  have hz := congrArg P.z h
  simp only [P.add] at hx hy hz
  have hx' := congrArg (fun s : Int => (s : Rat)) hx
  have hy' := congrArg (fun s : Int => (s : Rat)) hy
  have hz' := congrArg (fun s : Int => (s : Rat)) hz
  push_cast at hx' hy' hz'
  have hm : RatPoint.mix (1/2) p.toRat q.toRat = r.toRat := by
    simp only [RatPoint.mix, P.toRat, RatPoint.mk.injEq]
    exact ⟨by grind, by grind, by grind⟩
  have hd : p.toRat.sqDist q.toRat = (sqNorm (p.sub q) : Rat) := by
    simp only [P.toRat, RatPoint.sqDist, sqNorm, P.sub]
    push_cast <;> rfl
  have hv := energyRat_strong_convex (t := 1/2) (by grind) (by grind) p.toRat q.toRat
  rw [hm, hd, energyRat_toRat, energyRat_toRat, energyRat_toRat] at hv
  apply Rat.intCast_le_intCast.mp
  push_cast
  grind

end ReeveTails
