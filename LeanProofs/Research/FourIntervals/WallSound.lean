import LeanProofs.Research.FourIntervals.WallCheck

namespace FourIntervals
open Std Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem dot_six (row : Row) (s : Nat → K) :
    dot row (six s) = total (fun k => (row.getD k 0 : K) * s k) 6 := by
  simp [six, dot, total, List.getD, List.headD]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem sample_value (c : Cone) (s : Nat → K) (r : Fin 7) :
    value (matrixCone (sample c)) s r = value c s r := by
  have row : (sample c).getD r [] = six (c r) := by
    simp only [sample, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true,
      Option.getD_some]
  simp only [value, matrixCone, row]
  rfl

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem in_cut {m : Matrix} {point : Fin 7 → K} {i j p q : Nat}
    (h : InCone (child (matrixCone m) i j p q) point) : InCone (matrixCone (cut m i j p q)) point := by
  obtain ⟨s, hs, eq⟩ := h
  exact ⟨s, hs, fun r => (sample_value _ _ _).trans (eq r)⟩

/-- A successful certificate bounds the excess for every point in its cone. -/
theorem Checked.nonpositive {m : Matrix} (h : Checked m) {point : Fin 7 → K}
    (hp : InCone (matrixCone m) point) :
    excess (point 0) (point 1) (point 2) (point 3) (point 4) (point 5) (point 6) ≤ 0 := by
  induction h with
  | @leaf m h =>
    obtain ⟨s, hs, e⟩ := hp
    have hn : ∀ k ∈ six s, 0 ≤ k := by simp [six, hs]
    have hleaf := nonposLeaf_sound _ _ _ _ _ _ _ (six s) hn h
    have row (r : Fin 7) : dot (m.getD r []) (six s) = point r :=
      (dot_six _ _).trans (e r)
    rw [← row 0, ← row 1, ← row 2, ← row 3, ← row 4, ← row 5, ← row 6]
    exact hleaf
  | @fork m i j p q valid _ _ il ir =>
    obtain ⟨hi,hj,hne,hp',hq⟩ := _root_.of_decide_eq_true valid
    rcases split_covers _ hp hi hj hne hp' hq with hl | hr
    · exact il (in_cut hl)
    · exact ir (in_cut hr)

end FourIntervals
