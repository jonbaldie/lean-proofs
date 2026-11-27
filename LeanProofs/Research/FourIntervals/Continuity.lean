import LeanProofs.Research.FourIntervals.Length

namespace FourIntervals

open Lean.Grind Std

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

def Within (d x y : K) : Prop := x ≤ y + d ∧ y ≤ x + d

omit [DecidableLE K] in
private theorem grow {d D x y : K} (h : Within d x y) (hle : d ≤ D) : Within D x y := by
  rcases h with ⟨_, _⟩; constructor <;> grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem zero_near {d : K} (hd : 0 ≤ d) : Within d (0 : K) 0 := by
  simp [Within, AddCommMonoid.zero_add, hd]

omit [DecidableLE K] in
private theorem add_near {d e a b c f : K} (h : Within d a c) (h' : Within e b f) :
    Within (d + e) (a + b) (c + f) := by
  rcases h with ⟨_, _⟩; rcases h' with ⟨_, _⟩; constructor <;> grind

omit [DecidableLE K] in
private theorem sub_near {d e a b c f : K} (h : Within d a c) (h' : Within e b f) :
    Within (d + e) (a-b) (c-f) := by
  rcases h with ⟨_, _⟩; rcases h' with ⟨_, _⟩; constructor <;> grind

private theorem high_near {e a b c f : K} (h : Within e a c) (h' : Within e b f) :
    Within e (scalarOps.high a b) (scalarOps.high c f) := by
  rcases h with ⟨_, _⟩; rcases h' with ⟨_, _⟩
  simp only [scalarOps, Within]
  split <;> split <;> grind

private theorem low_near {e a b c f : K} (h : Within e a c) (h' : Within e b f) :
    Within e (scalarOps.low a b) (scalarOps.low c f) := by
  rcases h with ⟨_, _⟩; rcases h' with ⟨_, _⟩
  simp only [scalarOps, Within]
  split <;> split <;> grind

private inductive AllNear (R : α → α → Prop) : List α → List α → Prop where
  | nil : AllNear R [] []
  | cons : R x y → AllNear R xs ys → AllNear R (x :: xs) (y :: ys)

private theorem insert_near {d : K} {xs ys : List K} (hs : AllNear (Within d) xs ys)
    {x y} (hx : Within d x y) :
    AllNear (Within d) (scalarOps.insert x xs) (scalarOps.insert y ys) := by
  induction hs generalizing x y with
  | nil => exact .cons hx .nil
  | cons hy _ ih => exact .cons (low_near hx hy) (ih (high_near hx hy))

private theorem sort_near {d : K} {xs ys : List K} (hs : AllNear (Within d) xs ys) :
    AllNear (Within d) (scalarOps.sort xs) (scalarOps.sort ys) := by
  induction hs with
  | nil => exact .nil
  | cons h _ ih => exact insert_near ih h

private def gapBudget (d : K) : Nat → K
  | 0 => 0
  | n+1 => (d+d) + gapBudget d n

private theorem scan_near {d : K} (hd : 0 ≤ d) {ls ls' rs rs' : List K}
    (hl : AllNear (Within d) ls ls') (hr : AllNear (Within d) rs rs')
    (he : ls.length = rs.length) {p p'} (hp : Within d p p') :
    Within (gapBudget d ls.length) (scalarOps.scan p ls rs) (scalarOps.scan p' ls' rs') := by
  induction hl generalizing rs rs' p p' with
  | nil => cases hr <;> exact zero_near (Std.le_refl _)
  | cons h _ ih =>
    cases hr with
    | nil => simp at he
    | cons h' hrs =>
      exact add_near (high_near (zero_near (by grind)) (sub_near h hp)) (ih hrs (by simpa using he) h')

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem sort_len (xs : List K) : (scalarOps.sort xs).length = xs.length := by
  have ins (a : K) (ys : List K) : (scalarOps.insert a ys).length = ys.length+1 := by
    induction ys generalizing a with
    | nil => rfl
    | cons u us ih => simp only [LengthOps.insert, List.length_cons, ih]
  induction xs with
  | nil => rfl
  | cons a us ih => simp only [LengthOps.sort, ins, List.length_cons, ih]

private def EndsNear (d : K) (u v : K × K) := Within d u.1 v.1 ∧ Within d u.2 v.2

private theorem holes_near {d : K} (hd : 0 ≤ d) {us vs : List (K × K)}
    (h : AllNear (EndsNear d) us vs) :
    Within (gapBudget d us.length) (scalarOps.holes us) (scalarOps.holes vs) := by
  have map_near (f : K × K → K) (hf : ∀ {u v}, EndsNear d u v → Within d (f u) (f v)) :
      AllNear (Within d) (us.map f) (vs.map f) := by
    induction h with
    | nil => exact .nil
    | cons hx _ ih => exact .cons (hf hx) ih
  have hl := sort_near (map_near Prod.fst (·.1))
  have hr := sort_near (map_near Prod.snd (·.2))
  have result := scan_near hd hl hr (by simp [sort_len]) (zero_near hd)
  unfold LengthOps.holes
  rw [show (scalarOps : LengthOps K).zero = 0 from rfl]
  rw [sort_len, List.length_map] at result
  exact result

private def tenPieces (p : Fin 7 → K) (pair : K × K → K × K → K × K) : List (K × K) :=
  let a := (0, p 0)
  let b := (a.2 + p 1, a.2 + p 1 + p 2)
  let c := (b.2 + p 3, b.2 + p 3 + p 4)
  let d := (c.2 + p 5, c.2 + p 5 + p 6)
  [pair a a, pair a b, pair a c, pair a d, pair b b, pair b c, pair b d,
    pair c c, pair c d, pair d d]

/-- Moving every width and gap by at most e changes the length excess by at most 840e. -/
theorem excess_lipschitz (p q : Fin 7 → K) (e : K) (he : 0 ≤ e)
    (h : ∀ i, Within e (p i) (q i)) :
    Within (840 * e) (excess (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6))
      (excess (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6)) := by
  have a := add_near (h 0) (h 1)
  have b := add_near a (h 2)
  have c := add_near b (h 3)
  have d := add_near c (h 4)
  have f := add_near d (h 5)
  have g := add_near f (h 6)
  let r := 7*e
  have z : Within r 0 0 := zero_near (by dsimp [r]; grind only)
  have e₀ := grow (h 0) (show e ≤ r by dsimp [r]; grind only)
  have e₁ := grow a (show _ ≤ r by dsimp [r]; grind only)
  have e₂ := grow b (show _ ≤ r by dsimp [r]; grind only)
  have e₃ := grow c (show _ ≤ r by dsimp [r]; grind only)
  have e₄ := grow d (show _ ≤ r by dsimp [r]; grind only)
  have e₅ := grow f (show _ ≤ r by dsimp [r]; grind only)
  have e₆ := grow g (show _ ≤ r by dsimp [r]; grind only)
  have hz : Within (r+r) 0 0 := zero_near (by dsimp [r]; grind only)
  let B := gapBudget (r+r) 10
  have scale : 840*e = (B+B)+B := by dsimp [r,B,gapBudget]; grind only
  have family (op : K × K → K × K → K × K)
      (hop : ∀ {a b c d}, EndsNear r a b → EndsNear r c d → EndsNear (r+r) (op a c) (op b d)) :
      AllNear (EndsNear (r+r)) (tenPieces p op) (tenPieces q op) := by
    unfold tenPieces
    repeat' apply AllNear.cons
    all_goals first | exact AllNear.nil | apply hop <;> constructor <;> assumption
  let sum (a b : K × K) := (a.1 + b.1, a.2 + b.2)
  let diff (a b : K × K) := (scalarOps.high 0 (b.1-a.2), b.2-a.1)
  have hs := family sum (fun ha hb => ⟨add_near ha.1 hb.1, add_near ha.2 hb.2⟩)
  have hd := family diff (fun ha hb =>
    ⟨high_near hz (sub_near hb.1 ha.2), sub_near hb.2 ha.1⟩)
  have hn : 0 ≤ r+r := by dsimp [r]; grind only
  have S : Within B (scalarOps.holes (tenPieces p sum)) (scalarOps.holes (tenPieces q sum)) :=
    holes_near hn hs
  have D : Within B (scalarOps.holes (tenPieces p diff)) (scalarOps.holes (tenPieces q diff)) :=
    holes_near hn hd
  rw [scale]
  exact sub_near (add_near D D) S

/-- A positive margin stays positive under a sufficiently small joint perturbation. -/
theorem positive_nearby (p q : Fin 7 → K) (e : K) (he : 0 ≤ e)
    (h : ∀ i, Within e (p i) (q i))
    (hm : 840 * e < excess (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) :
    0 < excess (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) := by
  obtain ⟨h', _⟩ := excess_lipschitz p q e he h
  grind

end FourIntervals
