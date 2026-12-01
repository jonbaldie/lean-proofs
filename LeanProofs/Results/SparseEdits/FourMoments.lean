import LeanProofs.Results.SparseEdits.Proof

namespace LeanProofs.Results.SparseEdits

/-- A list of (site, weight) pairs represents the support in strictly increasing order. -/
def BoundedSupport (edits : List (Int × Int)) : Prop :=
  edits.Pairwise (fun a b => a.1 < b.1) ∧ ∀ e ∈ edits, Allowed e.2

def moment (edits : List (Int × Int)) (k : Nat) : Int :=
  (edits.map fun (site, weight) => weight * site ^ k).sum

def FourVanishingMoments (edits : List (Int × Int)) : Prop :=
  moment edits 0 = 0 ∧ moment edits 1 = 0 ∧ moment edits 2 = 0 ∧ moment edits 3 = 0

private theorem cubic_expansion (edits : List (Int × Int)) (a b c : Int) :
    (edits.map fun (x, w) => w * ((x - a) * (x - b) * (x - c))).sum =
      moment edits 3 - (a + b + c) * moment edits 2 +
        (a*b + a*c + b*c) * moment edits 1 - a*b*c * moment edits 0 := by
  induction edits with
  | nil => simp [moment]
  | cons e es ih =>
    rcases e with ⟨x, w⟩
    simp only [moment, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind

private theorem cubic_test {edits : List (Int × Int)} (h : FourVanishingMoments edits)
    (a b c : Int) :
    (edits.map fun (x, w) => w * ((x - a) * (x - b) * (x - c))).sum = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp [cubic_expansion, h0, h1, h2, h3]

private theorem allowed_ne_zero {u : Int} (h : Allowed u) : u ≠ 0 := by
  unfold Allowed at h
  omega

private theorem edge_weights {p q u v : Int} (hp : 0 < p) (hpq : p < q)
    (hu : Allowed u) (hv : Allowed v) (h : u*q + v*p = 0) :
    (u = 1 ∧ v = -2) ∨ (u = -1 ∧ v = 2) := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem mul_lt_mul_of_pos {a b c d : Int}
    (hb : 0 < b) (hc : 0 < c) (hac : a < c) (hbd : b < d) : a*b < c*d := calc
  a*b < c*b := Int.mul_lt_mul_of_pos_right hac hb
  _ < c*d := Int.mul_lt_mul_of_pos_left hbd hc

private theorem edge_gap_products {a b c A B C : Int}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hA : a < A) (hB : b < B) (hC : c < C) :
    0 < a*b*c ∧ a*b*c < A*B*C :=
  ⟨Int.mul_pos (Int.mul_pos ha hb) hc,
    mul_lt_mul_of_pos hc (Int.mul_pos (by omega) (by omega))
      (mul_lt_mul_of_pos hb (by omega) hA hB) hC⟩

private theorem square_even {x : Int} (h : (x*x) % 2 = 0) : x % 2 = 0 := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with h0 | h1
  · exact h0
  · rw [Int.mul_emod, h1] at h
    omega

private theorem no_double_square (a b : Int) (ha : 0 < a) (h : a*a = 2*(b*b)) : False := by
  have ha2 : a % 2 = 0 := square_even (by rw [h]; omega)
  have ha' : a = 2*(a / 2) := by omega
  have hscaled : b*b = 2*((a / 2)*(a / 2)) := by
    have hs := (congrArg (fun x : Int => x*x) ha').symm.trans h
    grind
  have hb2 : b % 2 = 0 := square_even (by rw [hscaled]; omega)
  have hb' : b = 2*(b / 2) := by omega
  have h' : (a / 2)*(a / 2) = 2*((b / 2)*(b / 2)) := by
    have hs := (congrArg (fun x : Int => x*x) hb').symm.trans hscaled
    grind
  exact no_double_square (a / 2) (b / 2) (by omega) h'
termination_by a.toNat
decreasing_by omega

private theorem square_triple_lt {a b c d : Int} (hb : 0 < b) (ha : b < a)
    (hc : 0 < c) (hd : c < d) : c*c + c*b + b*b < d*d + d*a + a*a := by
  have h₁ := mul_lt_mul_of_pos hc (by omega : 0 < d) hd hd
  have h₂ := mul_lt_mul_of_pos hb (by omega : 0 < d) hd ha
  have h₃ := mul_lt_mul_of_pos hb (by omega : 0 < a) ha ha
  omega

private theorem no_five_pattern {a b c d e : Int}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h : FourVanishingMoments [(a, 1), (b, -2), (c, 2), (d, -2), (e, 1)]) : False := by
  let A := c - a
  let B := c - b
  let C := d - c
  let D := e - c
  have h1 : D - A = 2*(C - B) := by
    have h1 := h.2.1
    simp [moment, Int.pow_one] at h1
    dsimp [A, B, C, D]
    omega
  have h2 : A*A - 2*(B*B) - 2*(C*C) + D*D = 0 := by
    have ht := cubic_test h c c (c + 1)
    have h3 := cubic_test h c c c
    simp at ht h3
    dsimp [A, B, C, D]
    grind
  have h3 : (D-A)*(D*D + D*A + A*A) = 2*(C-B)*(C*C + C*B + B*B) := by
    have ht := cubic_test h c c c
    simp at ht
    dsimp [A, B, C, D]
    grind
  have hlt : C*C + C*B + B*B < D*D + D*A + A*A :=
    square_triple_lt (by dsimp [B]; omega) (by dsimp [A, B]; omega)
      (by dsimp [C]; omega) (by dsimp [C, D]; omega)
  have hz : C = B := by
    have hfactors : (2*(C-B)) * ((D*D + D*A + A*A) - (C*C + C*B + B*B)) = 0 := by
      rw [h1] at h3
      grind
    rcases Int.mul_eq_zero.mp hfactors with hzero | hzero <;> omega
  have hDA : D = A := by omega
  rw [hDA, hz] at h2
  exact no_double_square A B (by dsimp [A]; omega) (by omega)

private theorem no_five {a b c d e u v w x y : Int}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hu : Allowed u) (hv : Allowed v) (hw : Allowed w) (hx : Allowed x) (hy : Allowed y)
    (h : FourVanishingMoments [(a, u), (b, v), (c, w), (d, x), (e, y)]) : False := by
  have hl := cubic_test h c d e
  have hr := cubic_test h a b c
  simp at hl hr
  have hleft : u*((c-a)*(d-a)*(e-a)) + v*((c-b)*(d-b)*(e-b)) = 0 := by grind
  have hright : y*((e-a)*(e-b)*(e-c)) + x*((d-a)*(d-b)*(d-c)) = 0 := by grind
  obtain ⟨hp, hpq⟩ := edge_gap_products (a := c-b) (b := d-b) (c := e-b)
    (A := c-a) (B := d-a) (C := e-a)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hrp, hrpq⟩ := edge_gap_products (a := d-a) (b := d-b) (c := d-c)
    (A := e-a) (B := e-b) (C := e-c)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hleft := edge_weights hp hpq hu hv hleft
  have hright := edge_weights hrp hrpq hy hx hright
  have hsum := h.1
  simp [moment] at hsum
  rcases hleft with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hright with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have heq : w = 2 := by omega
    subst w
    exact no_five_pattern hab hbc hcd hde h
  · exact allowed_ne_zero hw (by omega)
  · exact allowed_ne_zero hw (by omega)
  · have heq : w = -2 := by omega
    subst w
    apply no_five_pattern hab hbc hcd hde
    obtain ⟨h0, h1, h2, h3⟩ := h
    simp [FourVanishingMoments, moment] at h0 h1 h2 h3 ⊢
    exact ⟨by omega, by omega, by omega⟩

private theorem no_short {a u : Int} {rest : List (Int × Int)}
    (hlen : rest.length ≤ 3) (hu : u ≠ 0) (hbefore : ∀ e ∈ rest, a < e.1)
    (h : FourVanishingMoments ((a, u) :: rest)) : False := by
  have hcover : ∃ b c d : Int, a < b ∧ a < c ∧ a < d ∧
      ∀ e ∈ rest, e.1 = b ∨ e.1 = c ∨ e.1 = d := by
    match rest with
    | [] => exact ⟨a+1, a+1, a+1, by omega, by omega, by omega, by simp⟩
    | [(b, v)] =>
      have hb := hbefore (b, v) (by simp)
      exact ⟨b, b, b, hb, hb, hb, by simp⟩
    | [(b, v), (c, w)] =>
      have hb := hbefore (b, v) (by simp)
      have hc := hbefore (c, w) (by simp)
      exact ⟨b, c, c, hb, hc, hc, by simp⟩
    | [(b, v), (c, w), (d, x)] =>
      have hb := hbefore (b, v) (by simp)
      have hc := hbefore (c, w) (by simp)
      have hd := hbefore (d, x) (by simp)
      exact ⟨b, c, d, hb, hc, hd, by simp⟩
    | _ :: _ :: _ :: _ :: tail => simp at hlen
  obtain ⟨b, c, d, hb, hc, hd, hroots⟩ := hcover
  have hmap : (rest.map fun (x, w) => w * ((x-b)*(x-c)*(x-d))) = rest.map (fun _ => 0) := by
    apply List.map_congr_left
    intro e he
    rcases hroots e he with he' | he' | he' <;> simp [he']
  have ht := cubic_test h b c d
  simp only [List.map_cons, List.sum_cons, hmap, List.map_const', List.sum_replicate_int,
    Int.mul_zero, Int.add_zero] at ht
  rcases Int.mul_eq_zero.mp ht with huz | hprod
  · exact hu huz
  · rcases Int.mul_eq_zero.mp hprod with hpair | hdz
    · rcases Int.mul_eq_zero.mp hpair <;> omega
    · omega

/-- Every nonempty bounded support with vanishing moments 0 through 3 has at least six sites. -/
theorem four_moments_support_ge_six {edits : List (Int × Int)} (hne : edits ≠ [])
    (hb : BoundedSupport edits) (hm : FourVanishingMoments edits) : 6 ≤ edits.length := by
  by_cases h6 : 6 ≤ edits.length
  · exact h6
  exfalso
  by_cases h4 : edits.length ≤ 4
  · rcases edits with _ | ⟨⟨a, u⟩, rest⟩
    · exact hne rfl
    · exact no_short (by simp at h4; omega) (allowed_ne_zero (hb.2 (a, u) (by simp)))
        (List.pairwise_cons.mp hb.1).1 hm
  have h5 : edits.length = 5 := by omega
  match edits with
  | [(a, u), (b, v), (c, w), (d, x), (e, y)] =>
    obtain ⟨horder, hall⟩ := hb
    simp [List.pairwise_cons] at horder
    exact no_five horder.1.1 horder.2.1.1 horder.2.2.1.1 horder.2.2.2
      (hall (a, u) (by simp)) (hall (b, v) (by simp)) (hall (c, w) (by simp))
      (hall (d, x) (by simp)) (hall (e, y) (by simp)) hm
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: tail =>
    simp at h5

/-- The minimum number of sites is at most six, as witnessed by this specific support. -/
theorem four_moments_six_witness :
    let edits : List (Int × Int) := [(0, -1), (1, 2), (3, -1), (4, -1), (6, 2), (7, -1)]
    edits.length = 6 ∧ BoundedSupport edits ∧ FourVanishingMoments edits := by
  simp [BoundedSupport, List.pairwise_cons, Allowed, FourVanishingMoments, moment] <;> decide

/-- Six is attainable, and no smaller nonempty bounded support works. -/
theorem four_moments_minimum_support :
    (∃ edits : List (Int × Int), edits.length = 6 ∧ BoundedSupport edits ∧
      FourVanishingMoments edits) ∧
    ∀ edits : List (Int × Int), edits ≠ [] → BoundedSupport edits →
      FourVanishingMoments edits → 6 ≤ edits.length := by
  exact ⟨⟨_, four_moments_six_witness⟩, fun _ => four_moments_support_ge_six⟩

theorem four_moments_five_without_cap :
    FourVanishingMoments [(0, 1), (1, -4), (2, 6), (3, -4), (4, 1)] := by
  simp [FourVanishingMoments, moment] <;> decide

theorem four_moments_pte_distinct_example :
    let edits : List (Int × Int) :=
      [(1, 1), (2, -1), (3, -1), (5, 1), (8, 1), (10, -1), (11, -1), (12, 1)]
    edits.length = 8 ∧ BoundedSupport edits ∧ FourVanishingMoments edits := by
  simp [BoundedSupport, List.pairwise_cons, Allowed, FourVanishingMoments, moment] <;> decide

end LeanProofs.Results.SparseEdits
