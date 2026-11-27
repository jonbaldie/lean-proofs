import LeanProofs.Research.PrimitiveCRT.Threshold

namespace LeanProofs.Research.PrimitiveCRT

private theorem belowCeiling {g n x : Nat} (hg : 0 < g) :
    x < (n+g-1)/g ↔ g*x < n := by
  rw [Nat.lt_div_iff_mul_lt hg, Nat.mul_comm x g]
  omega

private theorem quotientBound {g n x : Nat} (hg : 0 < g) (hx : x < n) :
    x/g < (n+g-1)/g :=
  (belowCeiling hg).mpr (Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) hx)

private theorem smallMod {a b g m : Nat} (e : a%(g*m) = b%(g*m)) : a%g = b%g := by
  simpa only [Nat.mod_mul_right_mod] using congrArg (· % g) e

private theorem largeMod {a b g m : Nat} (e : a%(g*m) = b%(g*m)) : a/g%m = b/g%m := by
  simpa only [Nat.mod_mul_right_div_self] using congrArg (· / g) e

private theorem constantAlongCycle {k : Nat} {f : Fin k → Nat} (hk : 0 < k)
    (step : ∀ i, f i = f (next hk i)) (i j : Fin k) : f i = f j := by
  cases k with
  | zero => omega
  | succ k =>
    have fromZero (a : Fin (k+1)) : f 0 = f a := by
      refine Fin.induction (motive := fun u => f 0 = f u) rfl (fun t h => h.trans ?_) a
      have eq : next hk t.castSucc = t.succ :=
        Fin.ext (Nat.mod_eq_of_lt (by change t.val+1 < k+1; omega))
      simpa [eq] using step t.castSucc
    exact (fromZero i).symm.trans (fromZero j)

/-- The two congruences force every edge of the alternating cycle into one residue class. -/
theorem SiteCycle.sameFiber (C : SiteCycle (g*p) (g*q) n k) (i j : Fin k) :
    C.A i % g = C.A j % g ∧ C.A i % g = C.B j % g := by
  have edge (i : Fin k) := smallMod (C.colMatch i)
  have step (i : Fin k) := (edge i).trans (smallMod (C.rowNext i))
  have same := constantAlongCycle (f := fun i => C.A i % g) C.pos step i j
  exact ⟨same,same.trans (edge j)⟩

private def SiteCycle.quotient (C : SiteCycle (g*p) (g*q) n k) (hg : 0 < g) :
    SiteCycle p q ((n+g-1)/g) k where
  pos := C.pos
  A i := C.A i / g
  B i := C.B i / g
  boundA i := quotientBound hg (C.boundA i)
  boundB i := quotientBound hg (C.boundB i)
  colMatch i := largeMod (C.colMatch i)
  rowNext i := largeMod (C.rowNext i)
  rowInj i j eq := C.rowInj i j (by
    rw [Nat.mod_mul, Nat.mod_mul, (C.sameFiber i j).1, eq])
  colInj i j eq := C.colInj i j (by
    rw [Nat.mod_mul, Nat.mod_mul, (C.sameFiber i j).1, eq])

private def SiteCycle.dilate (C : SiteCycle p q ((n+g-1)/g) k) (hg : 0 < g) :
    SiteCycle (g*p) (g*q) n k where
  pos := C.pos
  A i := g*C.A i
  B i := g*C.B i
  boundA i := (belowCeiling hg).mp (C.boundA i)
  boundB i := (belowCeiling hg).mp (C.boundB i)
  colMatch i := by simp only [Nat.mul_mod_mul_left, C.colMatch]
  rowNext i := by simp only [Nat.mul_mod_mul_left, C.rowNext]
  rowInj i j eq := C.rowInj i j (Nat.mul_left_cancel hg (by simpa only [Nat.mul_mod_mul_left] using eq))
  colInj i j eq := C.colInj i j (Nat.mul_left_cancel hg (by simpa only [Nat.mul_mod_mul_left] using eq))

private theorem one_iff {p q n : Nat} :
    HasPrimitive p q n 1 ↔ ∃ a b, a<n ∧ b<n ∧ a ≠ b ∧ a%p=b%p ∧ a%q=b%q := by
  constructor
  · rintro ⟨U,V,H,hl,hu,hv⟩
    have hvlen := H.rows.length_eq
    simp only [List.length_map, hl] at hvlen
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hvlen.symm
    exact ⟨a,b,hu _ (by simp),hv _ (by simp),by simpa using H.disjoint a (by simp),
      by simpa [SameResidues] using H.rows,by simpa [SameResidues] using H.cols⟩
  · rintro ⟨a,b,ha,hb,ne,hr,hc⟩
    refine ⟨[a],[b],?_,rfl,by simpa using ha,by simpa using hb⟩
    refine ⟨by simp,by simp,by simpa using ne,by simp,
      by simpa [SameResidues] using hr,by simpa [SameResidues] using hc,?_⟩
    intro S T _ _ _ _ hS _ _
    change 1 ≤ S.length
    omega

/-- Removing a common factor compresses the horizon to its ceiling quotient. -/
theorem dilation_iff {g p q n k : Nat} (hg : 0 < g) :
    HasPrimitive (g*p) (g*q) n k ↔ HasPrimitive p q ((n+g-1)/g) k := by
  cases k with
  | zero =>
    have impossible (u v m : Nat) : ¬ HasPrimitive u v m 0 := by
      rintro ⟨U,V,H,hl,_,_⟩
      have := H.nonempty
      omega
    exact iff_of_false (impossible _ _ _) (impossible _ _ _)
  | succ k =>
    cases k with
    | zero =>
      rw [one_iff,one_iff]
      constructor
      · rintro ⟨a,b,ha,hb,ne,hr,hc⟩
        exact ⟨a/g,b/g,quotientBound hg ha,quotientBound hg hb,
          fun he => ne (Nat.ext_div_mod he (smallMod hr)),largeMod hr,largeMod hc⟩
      · rintro ⟨a,b,ha,hb,ne,hr,hc⟩
        exact ⟨g*a,g*b,(belowCeiling hg).mp ha,(belowCeiling hg).mp hb,
          fun he => ne (Nat.mul_left_cancel hg he),by simp [Nat.mul_mod_mul_left, hr],
          by simp [Nat.mul_mod_mul_left,hc]⟩
    | succ k =>
      rw [primitive_iff_cycle (by omega), primitive_iff_cycle (by omega)]
      exact ⟨fun ⟨C⟩ => ⟨C.quotient hg⟩,fun ⟨C⟩ => ⟨C.dilate hg⟩⟩

theorem dilated_firstHorizon {g p q n k : Nat} (hg : 0 < g) (co : Nat.Coprime p q)
    (hpq : p < q) (hk : 3 ≤ k) (hkp : k < p) :
    HasPrimitive (g*p) (g*q) n k ↔ g*(2*q+firstOffset p q k-1)+1 ≤ n := by
  rw [dilation_iff hg,firstHorizon co hpq hk hkp]
  have enough : 0 < 2*q+firstOffset p q k := by omega
  rw [show 2*q+firstOffset p q k ≤ (n+g-1)/g ↔
      2*q+firstOffset p q k-1 < (n+g-1)/g by omega, belowCeiling hg]
  omega

end LeanProofs.Research.PrimitiveCRT
