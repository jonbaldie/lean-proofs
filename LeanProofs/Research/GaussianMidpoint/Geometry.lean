import Std

namespace GaussianMidpoint

abbrev Point := List Int
abbrev Row := List Point

def coord (i : Nat) (p : Point) : Int := p.getD i 0

structure Valid (k : Nat) (p : Point) : Prop where
  length_eq : p.length = 5 + k
  parity : ∀ i, i < 5 → coord i p % 2 = coord 0 p % 2

structure Fiber (k m : Nat) (z : Point) (xs : Row) : Prop where
  length_eq : xs.length = m
  valid : ∀ p ∈ xs, Valid k p
  target : ∀ i, (xs.map (coord i)).sum = coord i z

def fiveSum (p : Point) : Int :=
  coord 0 p + coord 1 p + coord 2 p + coord 3 p + coord 4 p

def square (x : Int) : Nat := x.natAbs * x.natAbs

def energy (p : Point) : Nat := (p.map square).sum + square (fiveSum p)

def center (xs : Row) : Nat := (xs.map energy).sum

def size (xs : Row) : Nat := (xs.flatten.map Int.natAbs).sum

private theorem norm_le_squares (p : Point) : (p.map Int.natAbs).sum ≤ (p.map square).sum := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (Nat.le_mul_self _) ih

theorem size_le_center (xs : Row) : size xs ≤ center xs := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    simp only [size, List.flatten_cons, List.map_append, List.sum_append]
    change _ + size xs ≤ energy p + center xs
    exact Nat.add_le_add (Nat.le_trans (norm_le_squares p) (Nat.le_add_right ..)) ih

private theorem odd_square (x : Int) (h : x % 2 = 1) : 1 ≤ square x := by
  have := Int.natAbs_pos.mpr (show x ≠ 0 by omega)
  exact Nat.le_trans this (Nat.le_mul_self _)

private theorem even_square (x : Int) (h : x % 2 = 0) : x = 0 ∨ 4 ≤ square x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have ha : 2 ≤ x.natAbs := by
    cases x <;> simp_all <;> omega
  exact Nat.mul_le_mul ha ha

private theorem split_five {k : Nat} {p : Point} (h : p.length = 5+k) :
    ∃ a b c d e tail, p = a :: b :: c :: d :: e :: tail := by
  rcases p with _ | ⟨a,p⟩
  · simp at h <;> omega
  rcases p with _ | ⟨b,p⟩
  · simp at h <;> omega
  rcases p with _ | ⟨c,p⟩
  · simp at h <;> omega
  rcases p with _ | ⟨d,p⟩
  · simp at h <;> omega
  rcases p with _ | ⟨e,p⟩
  · simp at h <;> omega
  exact ⟨_,_,_,_,_,_,rfl⟩

private theorem lower_tilt {k : Nat} {p : Point} (hp : Valid k p) :
    4 * fiveSum p + coord 0 p % 2 ≤ (energy p : Int) := by
  obtain ⟨a,b,c,d,e,tail,rfl⟩ := split_five hp.length_eq
  let q := a :: b :: c :: d :: e :: tail
  have hb := hp.parity 1 (by decide)
  have hc := hp.parity 2 (by decide)
  have hd := hp.parity 3 (by decide)
  have he := hp.parity 4 (by decide)
  simp [coord] at hb hc hd he
  have complete : 4 * fiveSum q ≤ (square (fiveSum q) : Int) + 4 := by
    have := Int.sq_nonneg (fiveSum q - 2)
    unfold square
    rw [Int.natAbs_mul_self]
    grind
  change 4 * fiveSum q + a % 2 ≤ (energy q : Int)
  change _ ≤ ((square a + (square b + (square c + (square d + (square e +
      (tail.map square).sum)))) + square (fiveSum q) : Nat) : Int)
  by_cases ha : a % 2 = 0
  · by_cases large : 4 ≤ square a + square b + square c + square d + square e
    · omega
    have small (x : Int) (parity : x % 2 = 0) (hs : square x < 4) : x = 0 :=
      (even_square x parity).resolve_right (by omega)
    have za := small a ha (by omega)
    have zb := small b (by omega) (by omega)
    have zc := small c (by omega) (by omega)
    have zd := small d (by omega) (by omega)
    have ze := small e (by omega) (by omega)
    simp [q, fiveSum, coord, za, zb, zc, zd, ze, square]
  · have h₁ := odd_square a (by omega)
    have h₂ := odd_square b (by omega)
    have h₃ := odd_square c (by omega)
    have h₄ := odd_square d (by omega)
    have h₅ := odd_square e (by omega)
    omega

private theorem lower_row {k : Nat} {xs : Row} (hv : ∀ p ∈ xs, Valid k p) :
    4 * (xs.map fiveSum).sum + (xs.map (coord 0)).sum % 2 ≤ (center xs : Int) := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    have h := lower_tilt (hv p (by simp))
    have t := ih (by intro q hq; exact hv q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons]
    change _ ≤ ((energy p + center xs : Nat) : Int)
    omega

private theorem fiveSum_row (xs : Row) :
    (xs.map fiveSum).sum = (xs.map (coord 0)).sum + (xs.map (coord 1)).sum +
    (xs.map (coord 2)).sum + (xs.map (coord 3)).sum + (xs.map (coord 4)).sum := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, fiveSum] at ih ⊢
    omega

def pad (k : Nat) (p : Point) : Point := p ++ List.replicate k 0

def left (k : Nat) : Point := pad k [2, 2, 0, 0, 0]
def right (k : Nat) : Point := pad k [0, 0, 2, 2, 2]
def mid (k : Nat) : Point := pad k [1, 1, 1, 1, 1]

theorem mid_center_bound {k m : Nat} {xs : Row} (h : Fiber k m (mid k) xs) :
    21 ≤ center xs := by
  have t := lower_row h.valid
  rw [fiveSum_row, h.target, h.target, h.target, h.target, h.target] at t
  change 4 * (1 + 1 + 1 + 1 + 1) + 1 % 2 ≤ (center xs : Int) at t
  omega


private theorem coord_pad (k i : Nat) (p : Point) : coord i (pad k p) = coord i p := by
  induction p generalizing i with
  | nil =>
    simp only [coord, pad, List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, List.getElem?_nil]
    split <;> rfl
  | cons x p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem energy_pad (k : Nat) (p : Point) : energy (pad k p) = energy p := by
  simp only [energy, fiveSum, coord_pad]
  simp [pad, square]

private theorem fiber_pad {m : Nat} {z : Point} {xs : Row} (h : Fiber 0 m z xs) (k : Nat) :
    Fiber k m (pad k z) (xs.map (pad k)) := by
  refine ⟨by simpa using h.length_eq, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have v := h.valid p hp
    exact ⟨by simp [pad, v.length_eq], by simpa only [coord_pad] using v.parity⟩
  · intro i
    simpa [List.map_map, Function.comp_def, coord_pad] using h.target i

private theorem center_pad (xs : Row) (k : Nat) : center (xs.map (pad k)) = center xs := by
  simp [center, List.map_map, Function.comp_def, energy_pad]

private theorem add_zero {k m : Nat} {z : Point} {xs : Row} (h : Fiber k m z xs) :
    Fiber k (m+1) z (pad (5+k) [] :: xs) := by
  refine ⟨by simp [h.length_eq], ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by simp [pad], by simp only [coord_pad]; simp [coord]⟩
    · exact h.valid p hp
  · intro i
    simp only [List.map_cons, List.sum_cons, coord_pad, h.target]
    simp [coord]

private theorem extend_witness {z : Point} {e : Nat} {xs : Row} (h : Fiber 0 3 z xs)
    (he : center xs = e) (k n : Nat) :
    ∃ ys, Fiber k (3+n) (pad k z) ys ∧ center ys = e := by
  induction n with
  | zero => exact ⟨_, fiber_pad h k, (center_pad xs k).trans he⟩
  | succ n ih =>
    obtain ⟨ys, hy, hey⟩ := ih
    exact ⟨_, add_zero hy, by change energy (pad (5+k) []) + center ys = e
                              rw [energy_pad, hey]
                              exact Nat.zero_add e⟩

private def unit1 : Point := [2,0,0,0,0]
private def unit2 : Point := [0,2,0,0,0]
private def unit3 : Point := [0,0,2,0,0]
private def unit4 : Point := [0,0,0,2,0]
private def unit5 : Point := [0,0,0,0,2]
private def origin : Point := [0,0,0,0,0]

private theorem valid_even {p : Point} (hl : p.length = 5) (h : ∀ x ∈ p, x % 2 = 0) :
    Valid 0 p := by
  constructor
  · exact hl
  · have even (i : Nat) : coord i p % 2 = 0 := by
      unfold coord
      rw [List.getD_eq_getElem?_getD]
      cases he : p[i]? with
      | none => decide
      | some x => exact h x (List.mem_of_getElem? he)
    intro i _
    rw [even i, even 0]

private theorem left_three : Fiber 0 3 [2,2,0,0,0] [unit1,unit2,origin] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      apply valid_even rfl <;> simp [unit1, unit2, origin] <;> grind
  · intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

private theorem right_three : Fiber 0 3 [0,0,2,2,2] [unit3,unit4,unit5] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      apply valid_even rfl <;> simp [unit3, unit4, unit5] <;> grind
  · intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem left_witness (k m : Nat) (hm : 3 ≤ m) :
    ∃ xs, Fiber k m (left k) xs ∧ center xs = 16 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact extend_witness left_three (by decide) k n

theorem right_witness (k m : Nat) (hm : 3 ≤ m) :
    ∃ xs, Fiber k m (right k) xs ∧ center xs = 24 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact extend_witness right_three (by decide) k n

theorem midpoint_relation (k i : Nat) :
    coord i (left k) + coord i (right k) = 2 * coord i (mid k) := by
  simp only [left, right, mid, coord_pad]
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl


/-- Integer coefficients in the basis of four doubled unit vectors and the all-ones vector.
The extra coordinates keep their usual unit vectors. -/
def fromBasis : Point → Point
  | a :: b :: c :: d :: e :: tail => (2*a+e) :: (2*b+e) :: (2*c+e) :: (2*d+e) :: e :: tail
  | p => p

def toBasis : Point → Point
  | a :: b :: c :: d :: e :: tail => ((a-e)/2) :: ((b-e)/2) :: ((c-e)/2) :: ((d-e)/2) :: e :: tail
  | p => p

theorem fromBasis_valid {k : Nat} {p : Point} (h : p.length = 5+k) : Valid k (fromBasis p) := by
  obtain ⟨a,b,c,d,e,tail,rfl⟩ := split_five h
  refine ⟨h, ?_⟩
  intro i hi
  match i with
  | 0 => rfl
  | 1 | 2 | 3 | 4 => simp [fromBasis, coord]
  | _+5 => omega

theorem toBasis_fromBasis {k : Nat} {p : Point} (h : p.length = 5+k) :
    toBasis (fromBasis p) = p := by
  obtain ⟨a,b,c,d,e,tail,rfl⟩ := split_five h
  simp [fromBasis, toBasis]

theorem fromBasis_toBasis {k : Nat} {p : Point} (h : Valid k p) :
    (toBasis p).length = 5+k ∧ fromBasis (toBasis p) = p := by
  obtain ⟨a,b,c,d,e,tail,rfl⟩ := split_five h.length_eq
  refine ⟨h.length_eq, ?_⟩
  have hb := h.parity 1 (by decide)
  have hc := h.parity 2 (by decide)
  have hd := h.parity 3 (by decide)
  have he := h.parity 4 (by decide)
  simp [coord] at hb hc hd he
  have exactHalf (x : Int) (hx : x % 2 = e % 2) : 2 * ((x-e)/2) + e = x := by omega
  simp [fromBasis, toBasis, exactHalf a (by omega), exactHalf b (by omega),
    exactHalf c (by omega), exactHalf d (by omega)]

theorem fromBasis_add {k : Nat} {p q : Point} (hp : p.length = 5+k) (hq : q.length = 5+k) :
    fromBasis (List.zipWith (· + ·) p q) = List.zipWith (· + ·) (fromBasis p) (fromBasis q) := by
  obtain ⟨a,b,c,d,e,s,rfl⟩ := split_five hp
  obtain ⟨f,g,h,i,j,t,rfl⟩ := split_five hq
  simp only [List.zipWith_cons_cons, fromBasis, List.cons.injEq]
  grind

theorem energy_zero_iff (p : Point) : energy p = 0 ↔ ∀ x ∈ p, x = 0 := by
  have sqs (q : Point) : (q.map square).sum = 0 ↔ ∀ x ∈ q, x = 0 := by
    induction q with
    | nil => simp
    | cons x xs ih =>
      have hx : square x = 0 ↔ x = 0 := by
        rw [square, Nat.mul_eq_zero, or_self, Int.natAbs_eq_zero]
      simp [hx, ih]
  constructor
  · intro h
    exact (sqs p).mp (by unfold energy at h; omega)
  · intro h
    have hc (i : Nat) : coord i p = 0 := by
      unfold coord
      rw [List.getD_eq_getElem?_getD]
      cases he : p[i]? with
      | none => rfl
      | some x => exact h x (List.mem_of_getElem? he)
    rw [energy, (sqs p).mpr h]
    simp [fiveSum, hc, square]

theorem left_valid (k : Nat) : Valid k (left k) := by
  exact fromBasis_valid (k := k) (p := pad k [1,1,0,0,0]) (by simp [pad]; omega)

theorem right_valid (k : Nat) : Valid k (right k) := by
  exact fromBasis_valid (k := k) (p := pad k [-1,-1,0,0,2]) (by simp [pad]; omega)

theorem mid_valid (k : Nat) : Valid k (mid k) := by
  exact fromBasis_valid (k := k) (p := pad k [0,0,0,0,1]) (by simp [pad]; omega)

end GaussianMidpoint
