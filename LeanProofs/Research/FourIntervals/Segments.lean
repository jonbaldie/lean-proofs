import LeanProofs.Research.FourIntervals.Length

namespace FourIntervals.Segments

open Lean.Grind Std

abbrev Generator := Nat → Int

def ray (coordinates : List Int) : Generator := fun i => coordinates.getD i 0

def columnPair (u v : Generator) (i : Nat) : Row := [u i, v i]

def midpointRay (u v : Generator) : Generator := fun i => u i + v i

def lower (u v : Generator) : Row :=
  let r := columnPair u v
  (excessBounds (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)).lower

def strictlyPositive : Row → Bool
  | [a,b] => decide (0 < a ∧ 0 < b)
  | _ => false

/-- A mediant splits the cone into the cases in which the first or second
    coefficient is larger. Either coefficient may vanish on the boundary. -/
def certified : Nat → Generator → Generator → Bool
  | 0, u, v => strictlyPositive (lower u v)
  | n+1, u, v => strictlyPositive (lower u v) ||
      (certified n u (midpointRay u v) && certified n (midpointRay u v) v)

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

attribute [local instance] Ring.intCast

def blend (u v : Generator) (s t : K) (i : Nat) : K := dot (columnPair u v i) [s,t]

def excessAt (p : Nat → K) : K := excess (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)

private theorem leaf_sound (u v : Generator) (h : strictlyPositive (lower u v) = true)
    (s t : K) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s ∨ 0 < t) :
    0 < excessAt (blend u v s t) := by
  apply positiveLeaf_sound
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro k (rfl | rfl) <;> assumption
  · change 0 < dot (lower u v) [s,t]
    generalize lower u v = r at h ⊢
    revert h
    cases r with
    | nil => simp [strictlyPositive]
    | cons a as =>
      cases as with
      | nil => simp [strictlyPositive]
      | cons b bs =>
        cases bs with
        | nil =>
          simp only [strictlyPositive, decide_eq_true_eq]
          rintro ⟨ha,hb⟩
          exact dot_pos_of_two ha hb hs ht hst
        | cons => simp [strictlyPositive]

theorem certified_sound (n : Nat) (u v : Generator) (h : certified n u v = true)
    (s t : K) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s ∨ 0 < t) :
    0 < excessAt (blend u v s t) := by
  induction n generalizing u v s t with
  | zero => exact leaf_sound u v h s t hs ht hst
  | succ n ih =>
    simp only [certified, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hleft, hright⟩
    · exact leaf_sound u v h s t hs ht hst
    · rcases le_total (a := t) (b := s) with h | h
      · have e : blend u (midpointRay u v) (s-t) t = blend u v s t := by
          funext i
          simp only [blend, columnPair, midpointRay, dot, List.headD_cons, List.tail_cons,
            Ring.intCast_add]
          grind
        rw [← e]
        exact ih _ _ hleft _ _ (by grind) ht (by grind)
      · have e : blend (midpointRay u v) v s (t-s) = blend u v s t := by
          funext i
          simp only [blend, columnPair, midpointRay, dot, List.headD_cons, List.tail_cons,
            Ring.intCast_add]
          grind
        rw [← e]
        exact ih _ _ hright _ _ hs (by grind) (by grind)

/-- The primitive positive rays of the candidate enumeration, paired with
    their sign-sector witnesses. Positivity below is independent of ray coverage. -/
def links : List (List Int × List Int) :=
  [([0, 1, 1, 2, 4, 4, 0], [1, 2, 2, 5, 9, 9, 1]),
    ([0, 3, 3, 1, 0, 1, 1], [1, 9, 9, 5, 2, 2, 1]),
    ([0, 4, 4, 2, 0, 1, 1], [1, 9, 9, 5, 2, 2, 1]),
    ([0, 4, 4, 2, 1, 1, 0], [1, 9, 9, 5, 2, 2, 1]),
    ([0, 5, 5, 3, 1, 1, 1], [1, 9, 9, 5, 2, 2, 1]),
    ([0, 6, 5, 3, 1, 1, 1], [1, 9, 9, 5, 2, 2, 1]),
    ([0, 6, 6, 3, 1, 1, 1], [1, 9, 9, 5, 2, 2, 1]),
    ([1, 1, 0, 1, 3, 3, 0], [1, 2, 2, 5, 9, 9, 1]),
    ([1, 1, 0, 2, 4, 4, 0], [1, 2, 2, 5, 9, 9, 1]),
    ([1, 1, 1, 3, 5, 5, 0], [1, 2, 2, 5, 9, 9, 1]),
    ([1, 1, 1, 3, 5, 6, 0], [1, 2, 2, 5, 9, 9, 1]),
    ([1, 1, 1, 3, 6, 6, 0], [1, 2, 2, 5, 9, 9, 1]),
    ([2, 1, 1, 3, 0, 2, 2], [3, 2, 2, 4, 1, 3, 3]),
    ([2, 1, 1, 4, 0, 2, 3], [3, 2, 2, 4, 1, 3, 3]),
    ([2, 2, 0, 3, 1, 1, 2], [3, 3, 1, 4, 2, 2, 3]),
    ([3, 2, 0, 4, 1, 1, 2], [3, 3, 1, 4, 2, 2, 3])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked_links : links.all (fun p => certified 5 (ray p.1) (ray p.2)) = true := by
  decide +kernel

/-- Every nonzero nonnegative combination along a listed link has positive excess. -/
theorem positive_link {u v : List Int} (h : (u,v) ∈ links)
    (s t : K) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s ∨ 0 < t) :
    0 < excessAt (blend (ray u) (ray v) s t) := by
  exact certified_sound 5 _ _ (List.all_eq_true.mp checked_links (u,v) h) s t hs ht hst

/-- In particular the entire closed segment joins its two endpoints in the positive region. -/
theorem positive_segment {u v : List Int} (h : (u,v) ∈ links)
    (t : K) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < excessAt (blend (ray u) (ray v) (1-t) t) :=
  positive_link h _ _ (by grind) ht (by grind)

end FourIntervals.Segments
