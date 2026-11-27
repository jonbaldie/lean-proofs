import LeanProofs.Research.TwoOmissions.Bound
import LeanProofs.Research.TwoOmissions.Normalization

namespace TwoOmissions

/-- The image of the full state set under a word. -/
def wordImage (a b : S → S) (w : List Bool) (z : S) : Prop :=
  ∃ s, runWord a b w s = z

/-- Every inhabited target is the image of some binary word. -/
def WordComplete (a b : S → S) : Prop :=
  ∀ T : S → Prop, (∃ z, T z) → ∃ w, wordImage a b w = T

def twoOmissionTarget (x y : S) : S → Prop := fun z => z ≠ x ∧ z ≠ y

private theorem image_iff {a b : S → S} {w : List Bool} {z : S} :
    wordImage a b w z ↔ ¬ wordHoles a b w z := by
  classical
  simp [wordImage, wordHoles]

private theorem wordComplete_iff {a b : S → S} : WordComplete a b ↔ BinaryComplete a b := by
  constructor
  · intro hc H h
    obtain ⟨w, hw⟩ := hc (fun z => ¬ H z) h
    refine ⟨w.length, binaryReach_iff_word.mpr ⟨w, rfl, ?_⟩⟩
    funext z
    have he := congrFun hw z
    have hd := @image_iff _ a b w z
    apply propext
    have same := (Iff.of_eq he).symm.trans hd
    change (¬ H z ↔ ¬ wordHoles a b w z) at same
    grind
  · intro hc T h
    obtain ⟨z, hz⟩ := h
    obtain ⟨k, h⟩ := hc (fun z => ¬ T z) ⟨z, fun he => he hz⟩
    obtain ⟨w, _, hw⟩ := binaryReach_iff_word.mp h
    refine ⟨w, funext fun z => propext ?_⟩
    rw [image_iff, ← hw]
    exact Classical.not_not

private theorem image_eq_target {a b : Q n → Q n} {w : List Bool} {x y : Q n} :
    wordImage a b w = twoOmissionTarget x y ↔ pair x y = wordHoles a b w := by
  constructor
  · intro h
    funext z
    have ht := Iff.of_eq (congrFun h z)
    change wordImage a b w z ↔ z ≠ x ∧ z ≠ y at ht
    rw [image_iff] at ht
    apply propext
    change (z = x ∨ z = y) ↔ _
    grind
  · intro h
    funext z
    apply propext
    rw [image_iff, ← h]
    simp [pair, twoOmissionTarget, not_or]

private theorem rawUpper {a b : Q n → Q n} (hn : 3 ≤ n) (hc : BinaryComplete a b)
    (x y : Q n) (hne : x ≠ y) : ∃ k ≤ threshold n, BinaryReach a b k (pair x y) := by
  obtain ⟨A, L, hi, hs, hca, h⟩ := binary_normalize hn hc
  obtain ⟨u, rfl⟩ := hs x
  obtain ⟨v, rfl⟩ := hs y
  obtain ⟨k, hk, hr⟩ := normalizedUpper hn A hca u v (fun e => hne (congrArg L e))
  have eql : (fun i => pair (L u) (L v) (L i)) = pair u v := by
    funext i
    exact propext (or_congr (Iff.intro (fun he => hi he) (congrArg L)) (Iff.intro (fun he => hi he) (congrArg L)))
  exact ⟨k, hk, (h _ _).mpr (eql.symm ▸ hr)⟩

/-- For every order at least three, the bound holds for all complete binary
automata, and one complete automaton and target attain it as their minimum. -/
theorem exactTwoOmissionThreshold {n : Nat} (hn : 3 ≤ n) :
    (∀ (a b : Q n → Q n), WordComplete a b → ∀ x y : Q n, x ≠ y →
      ∃ w : List Bool, w.length ≤ threshold n ∧ wordImage a b w = twoOmissionTarget x y) ∧
    (∃ (a b : Q n → Q n) (x y : Q n), WordComplete a b ∧ x ≠ y ∧
      (∃ w : List Bool, w.length = threshold n ∧ wordImage a b w = twoOmissionTarget x y) ∧
      ∀ w : List Bool, wordImage a b w = twoOmissionTarget x y → threshold n ≤ w.length) := by
  constructor
  · intro a b hc x y hxy
    obtain ⟨k, hk, hr⟩ := rawUpper hn (wordComplete_iff.mp hc) x y hxy
    obtain ⟨w, hw, hh⟩ := binaryReach_iff_word.mp hr
    exact ⟨w, hw ▸ hk, image_eq_target.mpr hh⟩
  · obtain ⟨A, x, y, hc, hxy, hr, hmin⟩ := normalizedAttainment hn
    let b := fun z : Q n => rot z 1
    have hc' : BinaryComplete A.a b := by
      intro H hH
      obtain ⟨k, hk⟩ := hc _ hH
      exact ⟨k, (normalizedBinaryReach A).mpr hk⟩
    obtain ⟨w, hw, he⟩ := binaryReach_iff_word.mp ((normalizedBinaryReach A).mpr hr)
    refine ⟨A.a, b, x, y, wordComplete_iff.mpr hc', hxy, ⟨w, hw, image_eq_target.mpr he⟩, ?_⟩
    intro v hv
    exact hmin _ ((normalizedBinaryReach A).mp
      (binaryReach_iff_word.mpr ⟨v, rfl, image_eq_target.mp hv⟩))

end TwoOmissions
