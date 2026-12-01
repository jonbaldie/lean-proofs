import LeanProofs.Research.RollThree.dihedral
import LeanProofs.Research.RollThree.character
import LeanProofs.Research.RollThree.Markers

namespace RollThree.Readout

open Lean.Grind RollSpectrum Cells

private def transpose [CommRing K] (A : Mat K) : Mat K := ⟨A.a, A.c, A.b, A.d⟩

private theorem transpose_mul [CommRing K] (A B : Mat K) :
    transpose (A.mul B) = (transpose B).mul (transpose A) := by
  apply Mat.ext_mat <;> simp only [transpose, Mat.mul] <;> grind

private theorem reverse_transpose [CommRing K] (f : α → Mat K) (w : List α) :
    monodromy f w.reverse = transpose (monodromy (fun b => transpose (f b)) w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, monodromy_append, monodromy_singleton, ih, monodromy_cons, transpose_mul]
    rfl

/-- A reversal need not give the same matrix. It gives the same character,
    even when the two letters do not have equal diagonal entries. -/
theorem orbit_trace [CommRing K] {A B : Mat K} (hA : A.det = 1) (hB : B.det = 1)
    (h₀ : A.trace = 0) {v w : List Bool} (ho : Dihedral.InOrbit v w) :
    (monodromy (Character.letter A B) w).trace = (monodromy (Character.letter A B) v).trace := by
  rcases ho with ⟨i, h | h⟩ <;> rw [h, Dihedral.trace_rotateLeft]
  rw [reverse_transpose]
  have letters : (fun b => transpose (Character.letter A B b)) =
      Character.letter (transpose A) (transpose B) := by funext b; cases b <;> rfl
  have det (M : Mat K) : (transpose M).det = M.det := by simp only [transpose, Mat.det]; grind
  have tr (M : Mat K) : (transpose M).trace = M.trace := rfl
  rw [tr, letters, Character.trace_coordinates ((det A).trans hA) ((det B).trans hB) h₀,
    Character.trace_coordinates hA hB h₀, ← transpose_mul, tr, tr, Mat.trace_mul_comm B A]

private theorem periodList_of_word {word : List Bool} (hw : word.length = 24) :
    Dihedral.periodList (wordOfList word) = word := by
  apply List.ext_getElem
  · simp [Dihedral.periodList, hw]
  · intro i h₁ h₂
    simp [Dihedral.periodList, wordOfList, Nat.mod_eq_of_lt h₂, h₂]

/-- Pair counts select the fiber, a single quartet selects the polynomial.
    Both measurements are on physical cells and sum over unknown initial phase.
    Once selected, the law applies simultaneously to *all* determinant-one
    macro pairs on the trace-zero slice, not just the calibrated cell alphabet. -/
theorem discriminant_readout {K : Type u} [CommRing K] (k n : Nat) (word : List Bool) (hw : word.length = 24)
    (data : (List.range 13).map (fun l => Markers.measurement k n word [0,l]) = Fiber.target) :
    let m := Markers.measurement k n word [0,1,2,3]
    (m = 0 ∨ m = 1) ∧ ∀ A B : Mat K, A.det = 1 → B.det = 1 → A.trace = 0 →
      let y := B.trace
      let z := (A.mul B).trace
      (monodromy (Character.letter A B) word).trace = Character.quietDiscriminant y z +
        (if m = 0 then 0 else Character.discriminantGap y z) := by
  dsimp only
  let w := wordOfList word
  have hp : CellPeriodic 24 w := hw ▸ wordOfList_periodic word
  have table : Fiber.lagTable w = Fiber.target := by
    simpa only [Fiber.lagTable, Markers.pair_readout, hw, w] using data
  have four : Markers.measurement k n word [0,1,2,3] = Fiber.fourCount w := by
    rw [Markers.four_readout, hw]; rfl
  have orbCount {v : BinaryWord} (hv : CellPeriodic 24 v) (ho : Fiber.InOrbit w v) :
      Fiber.fourCount w = Fiber.fourCount v := by
    obtain ⟨a,r,e⟩ := ho
    exact e ▸ Fiber.fourCount_reindex hv a r
  rcases (Fiber.exact_inverse_fiber w hp).mp table with ⟨ho,_⟩ | ⟨ho,_⟩
  · have m := four.trans ((orbCount Fiber.quiet_periodic ho).trans Fiber.quiet_fourCount)
    refine ⟨Or.inl m, fun A B ha hb h₀ => ?_⟩
    have h := Dihedral.quiet_list_orbit ho
    rw [show Dihedral.periodList w = word from periodList_of_word hw] at h
    rw [orbit_trace ha hb h₀ h, m, ite_eq_left rfl, AddCommMonoid.add_zero]
    exact (Character.word_discriminants ha hb h₀).1
  · have m := four.trans ((orbCount Fiber.growing_periodic ho).trans Fiber.growing_fourCount)
    refine ⟨Or.inr m, fun A B ha hb h₀ => ?_⟩
    have h := Dihedral.growing_list_orbit ho
    rw [show Dihedral.periodList w = word from periodList_of_word hw] at h
    rw [orbit_trace ha hb h₀ h, m, ite_eq_right (by decide)]
    obtain ⟨hq, hg⟩ := Character.word_discriminants ha hb h₀
    exact hg.trans (congrArg (· + _) hq)

end RollThree.Readout
