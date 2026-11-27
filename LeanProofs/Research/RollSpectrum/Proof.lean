import LeanProofs.Research.RollSpectrum.GuardCells
import LeanProofs.Research.RollSpectrum.LocalObservers
import LeanProofs.Research.RollSpectrum.WeakCells
import LeanProofs.Research.RollSpectrum.WeakThreshold
import LeanProofs.Research.RollSpectrum.Damping

namespace RollSpectrum
open Lean.Grind Std Cells GuardCells

abbrev quiet (k n : Nat) := guardedRealize k n WeakCells.stableWord
abbrev growing (k n : Nat) := guardedRealize k n WeakCells.unstableWord

/-- A pair of windows may overlap or be arbitrarily far apart. The predicate may
    inspect every entry of both windows jointly. No linearity is assumed. -/
def SameTwoWindowData (k : Nat) (u v : List Cell) : Prop :=
  u.length = v.length ∧ ∀ i j : Nat, i ≤ k → j ≤ k → ∀ lag (p : List Cell → List Cell → Bool),
    LocalObservers.windowPairCount u.length (periodicStream .j u) i j lag p =
    LocalObservers.windowPairCount v.length (periodicStream .j v) i j lag p

theorem indistinguishable (k n : Nat) : SameTwoWindowData k (quiet k n) (growing k n) := by
  have hu : (quiet k n).length = 8 * guardedStride k n := guardedRealize_length ..
  have hv : (growing k n).length = 8 * guardedStride k n := guardedRealize_length ..
  refine ⟨hu.trans hv.symm, fun i j hi hj lag p => ?_⟩
  rw [hu,hv, show periodicStream .j (quiet k n) = _ from funext (guardedRealize_stream k n WeakCells.stableWord),
    show periodicStream .j (growing k n) = _ from funext (guardedRealize_stream k n WeakCells.unstableWord)]
  exact LocalObservers.substitute_windowPairCount_eq (guardedStride_pos k n)
    (show k ≤ guardedStride k n by unfold guardedStride; omega) hi hj witness_pairCountsEq _
    (fun j hj => guardedProfile_eq_of_lt k n false true (by omega)) lag p

section Field
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast

/-- The same three cell matrices are used by both actual physical lists. -/
abbrev periodMap (h : Nat) (s : K) := WeakCells.transfer (WeakCells.q h) (WeakCells.r h) s

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem unguard (h : Nat) (s : K) (k n : Nat) (word : List Bool) :
    periodMap h s (guardedRealize k n word) = periodMap h s (realize n word) :=
  monodromy_guardedRealize _ Cells.J_pow_four k n word

/-- Opposite Floquet behavior, even after arbitrary paired local observations.
    The positive prefactor is independent of observer length and stride parameter. -/
theorem hidden_instability (arch : WeakThreshold.Archimedean K) (sqrt : WeakThreshold.HasSquareRoots K)
    {s : K} (hs : 0 < s) (hs2 : s*s = 3) (h : Nat) :
    ∃ c : K, 0 < c ∧ ∃ N : Nat, ∀ n ≥ N, ∀ k : Nat,
      SameTwoWindowData k (quiet k n) (growing k n) ∧
      (periodMap h s (quiet k n)).pow 3 = Mat.one ∧
      ∃ gain : K, 1 < gain ∧ c * (WeakCells.q h)^(4*n) ≤ gain ∧
        ∃ v : K × K, v ≠ (0,0) ∧ ∀ j : Nat,
          ((periodMap h s (growing k n)).pow j).act v = Mat.scale ((-gain)^j) v := by
  let q : K := WeakCells.q h
  let r : K := WeakCells.r h
  obtain ⟨hr,_,hq⟩ := WeakCells.ratio_order (K := K) h
  have q0 : q ≠ 0 := by change WeakCells.q h ≠ (0 : K); grind
  have r0 : r ≠ 0 := Preorder.ne_of_gt hr
  obtain ⟨c,hc,N,hN⟩ := WeakThreshold.supercritical_gain (q := q) (r := r) (s := s) (a := 1)
    arch sqrt hq hr hs (by grind) (by simpa only [Semiring.one_pow, Semiring.mul_one] using hq)
  refine ⟨c,hc,N,fun n hn k => ?_⟩
  obtain ⟨l,hl,hroot,hgain,hlow⟩ := hN n hn
  simp only [WeakThreshold.cycleGain, Semiring.one_pow, Semiring.one_mul, Semiring.mul_one] at hgain hlow
  refine ⟨indistinguishable k n, ?_, l^2,hgain,hlow,?_⟩
  · rw [quiet, unguard]; exact WeakCells.stable_cube q0 r0 hs2 n
  · rw [growing, unguard]
    let M := periodMap h s (realize n WeakCells.unstableWord)
    have hd : M.det = 1 := WeakCells.unstable_det q0 r0 hs2 n
    have ht : M.trace = 2 - (WeakThreshold.traceMagnitude q r s n)^2 := by
      rw [WeakThreshold.traceMagnitude_sq n hs2]; exact WeakCells.unstable_trace q0 r0 hs2 n
    have l0 : l ≠ 0 := by grind
    have inv := Field.mul_inv_cancel l0
    obtain ⟨v,hv,ev⟩ := Damping.has_mode (M := M) (e := -(l^2)) (by rw [ht,hd,← hroot]; grind)
    exact ⟨v,hv,Mat.act_pow_of_eigen ev⟩

end Field
end RollSpectrum
