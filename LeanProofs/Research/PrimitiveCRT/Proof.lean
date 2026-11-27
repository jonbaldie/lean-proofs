import LeanProofs.Research.PrimitiveCRT.Threshold
import LeanProofs.Research.PrimitiveCRT.Reflection
import LeanProofs.Research.PrimitiveCRT.Dilation
import LeanProofs.Research.PrimitiveCRT.Two
import LeanProofs.Research.PrimitiveCRT.Endpoint

namespace LeanProofs.Research.PrimitiveCRT

/-- The least length of a prefix admitting the given primitive size, for coprime 0 < p < q. -/
def horizon? (p q k : Nat) : Option Nat :=
  if k = 0 ∨ p < k then none
  else if k = 1 then some (p*q+1)
  else if k = p then some (p+q)
  else if k = 2 then some (p+q+1)
  else some (2*q + firstOffset p q k)

theorem exactSpectrum {p q k n : Nat} (hp : 0 < p) (hpq : p < q) (co : Nat.Coprime p q) :
    HasPrimitive p q n k ↔ ∃ h, horizon? p q k = some h ∧ h ≤ n := by
  unfold horizon?
  split <;> rename_i h
  · simp
    rintro ⟨U,V,H,hk,_,_⟩
    have := H.nonempty
    have := H.size_le (by omega : 0 < p)
    omega
  · split <;> rename_i h1
    · subst k
      simpa [HasPrimitive,Nat.succ_le_iff] using
        (singletonHorizon (n := n) (by omega : 0 < p) (by omega : 0 < q) co)
    · split <;> rename_i hfull
      · subst k
        simpa [HasPrimitive] using
          (fullSizeHorizon (n := n) (by omega : 2 ≤ p) (Nat.le_of_lt hpq) co)
      · split <;> rename_i h2
        · subst k
          rw [primitive_iff_cycle (by decide), two_iff co (by omega) hpq]
          simp [Nat.succ_le_iff]
        · simpa using (firstHorizon (n := n) co hpq (by omega : 3 ≤ k) (by omega : k < p))

/-- The least horizon for positive ordered moduli, including moduli with a common factor. -/
def primitiveHorizon? (p q k : Nat) : Option Nat :=
  let g := p.gcd q
  (horizon? (p/g) (q/g) k).map fun h => g*(h-1)+1

theorem primitiveHorizon_spec {p q k n : Nat} (hp : 0 < p) (hpq : p < q) :
    HasPrimitive p q n k ↔ ∃ h, primitiveHorizon? p q k = some h ∧ h ≤ n := by
  let g := p.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have gp : g*(p/g) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gq : g*(q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hp' := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hg
  have hpq' : p/g < q/g := Nat.lt_of_mul_lt_mul_left (by rwa [gp,gq])
  have co := Nat.coprime_div_gcd_div_gcd (m := p) (n := q) hg
  have eq := dilation_iff (p := p/g) (q := q/g) (n := n) (k := k) hg
  rw [gp,gq] at eq
  rw [eq,exactSpectrum hp' hpq' co]
  change (∃ h, horizon? (p/g) (q/g) k = some h ∧ _) ↔
      ∃ h, (horizon? (p/g) (q/g) k).map (fun x => g*(x-1)+1) = some h ∧ h ≤ n
  cases he : horizon? (p/g) (q/g) k with
  | none => simp
  | some h =>
    simp only [Option.map_some,Option.some.injEq,exists_eq_left']
    have pos : 0 < h := by
      apply Classical.byContradiction
      intro hn
      have h0 : h ≤ 0 := by omega
      obtain ⟨U,V,H,_,bound,_⟩ := (exactSpectrum hp' hpq' co).mpr ⟨_,he,h0⟩
      cases U with
      | nil => have := H.nonempty; simp at this
      | cons a xs => exact Nat.not_lt_zero _ (bound a (List.mem_cons_self ..))
    rw [show h ≤ (n+g-1)/g ↔ h-1 < (n+g-1)/g by omega,
      Nat.lt_div_iff_mul_lt hg, Nat.mul_comm (h-1) g]
    omega

theorem consecutiveHorizon {p q n k : Nat} (hq : q%p = 1) (hpq : p < q)
    (hk : 3 ≤ k) (hkp : k < p) :
    HasPrimitive p q n k ↔ 2*q + min (k-2) (2*(p-k)-1) ≤ n := by
  have co : Nat.Coprime p q := by
    change p.gcd q = 1
    rw [Nat.gcd_rec, hq, Nat.gcd_one_left]
  rw [firstHorizon co hpq hk hkp]
  obtain ⟨bound,hit,least⟩ := firstOffset_spec (q := q) (k := k) (by omega : 2 ≤ p)
  have upper := least _ (Nat.le_trans (Nat.min_le_left ..) (by omega))
    ((consecutive_criterion hq hk hkp (by omega)).mpr (Nat.le_refl _))
  have lower := (consecutive_criterion hq hk hkp bound).mp hit
  omega

theorem firstHorizons_11_13 :
    (List.range 13).map (fun k => primitiveHorizon? 11 13 k) =
      [none,some 144,some 25,some 27,some 29,some 31,some 33,
       some 32,some 31,some 28,some 27,some 24,none] := by decide

theorem triangle_11_13 : PrimitivePair 11 13 [0,15,24] [26,2,11] := by
  let C : SiteCycle 11 13 27 3 := {
    pos := by decide
    A := fun i => [0,15,24][i.val]'i.isLt
    B := fun i => [26,2,11][i.val]'i.isLt
    boundA := by decide
    boundB := by decide
    colMatch := by decide
    rowNext := by decide
    rowInj := by decide
    colInj := by decide }
  exact C.primitivePair (by decide)

/-- All feasible sizes at the first triple column for moduli eleven and thirteen. -/
theorem spectrum_11_13_27 (k : Nat) :
    HasPrimitive 11 13 27 k ↔ k ∈ [2,3,10,11] := by
  rw [exactSpectrum (by decide : 0 < 11) (by decide : 11 < 13) (by decide)]
  by_cases big : 11 < k
  · simp [horizon?,big]; omega
  · have small : ∀ i : Fin 12,
        ((horizon? 11 13 i.val).any (· ≤ 27)) = decide (i.val ∈ [2,3,10,11]) := by decide
    have eq := small ⟨k,by omega⟩
    have he := congrArg (· = true) eq
    cases h : horizon? 11 13 k <;> simpa [h] using Iff.of_eq he

end LeanProofs.Research.PrimitiveCRT
