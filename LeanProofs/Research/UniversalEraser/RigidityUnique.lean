import LeanProofs.Research.UniversalEraser.RigidityFront

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

private theorem block_continuation {s t : Word} {n i : Nat}
    (hs : TightCut s n) (ht : TightCut t n) (lo : 3 ≤ i) (hi : i+3 ≤ n)
    (prev : s[5*(i-1)]? = t[5*(i-1)]?) (start : s[5*i]? = t[5*i]?) :
    ∀ j, 5*i ≤ j → j ≤ 5*(i+1) → s[j]? = t[j]? := by
  obtain ⟨x,y,z,p,h₀,h₁,h₂,h₃,h₄,h₅,xy,xz,yz⟩ := tight_interior_block hs lo hi
  obtain ⟨u,v,r,q,k₀,k₁,k₂,k₃,k₄,k₅,uv,ur,vr⟩ := tight_interior_block ht lo hi
  obtain rfl : x = u := Option.some.inj (h₀.symm.trans (start.trans k₀))
  obtain rfl : y = v := Option.some.inj (p.symm.trans (prev.trans q))
  have eq : z = r := by cases x <;> cases y <;> cases z <;> cases r <;> simp_all
  subst r
  intro j lower upper
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
    j=5*i ∨ j=5*i+1 ∨ j=5*i+2 ∨ j=5*i+3 ∨ j=5*i+4 ∨ j=5*(i+1) := by omega
  all_goals simp_all

private theorem agree_through_interior {s t : Word} {n : Nat} (hs : TightCut s n) (ht : TightCut t n)
    (head : s.take 16 = t.take 16) (j : Nat) (hj : j ≤ 5*(n-2)) :
    s[j]? = t[j]? := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases small : j < 16
    · simpa [List.getElem?_take,small] using congrArg (fun w : Word => w[j]?) head
    · let i := (j-1)/5
      have lo : 3 ≤ i := by dsimp [i]; omega
      have hi : i+3 ≤ n := by dsimp [i]; omega
      exact block_continuation hs ht lo hi
        (ih _ (by dsimp [i]; omega) (by dsimp [i]; omega))
        (ih _ (by dsimp [i]; omega) (by dsimp [i]; omega))
        j (by dsimp [i]; omega) (by dsimp [i]; omega)

private theorem end_names {s t : Word} {n : Nat} (hs : TightCut s n) (ht : TightCut t n)
    (hn : 5 ≤ n) (head : s.take 16 = t.take 16) (back : Bool)
    {x y z u v r : Letter}
    (sb : s.reverse.take 16 = (tightFront back x y z).take 16)
    (tb : t.reverse.take 16 = (tightFront back u v r).take 16) : x=u ∧ y=v ∧ z=r := by
  have ls := hs.length_eq
  have lt := ht.length_eq
  have eq (j : Nat) (lo : 13 ≤ j) (hi : j ≤ 15) :
      (tightFront back x y z)[j]? = (tightFront back u v r)[j]? := by
    have aeq := congrArg (fun w : Word => w[j]?) sb
    have beq := congrArg (fun w : Word => w[j]?) tb
    simp only [List.getElem?_take,show j < 16 by omega,ite_true] at aeq beq
    rw [List.getElem?_reverse (by omega)] at aeq beq
    rw [ls] at aeq
    rw [lt] at beq
    exact aeq.symm.trans ((agree_through_interior hs ht head _ (by omega)).trans beq)
  have j₁ := eq 13 (by decide) (by decide)
  have j₂ := eq 14 (by decide) (by decide)
  have j₃ := eq 15 (by decide) (by decide)
  cases back <;> simp_all [tightFront]

/-- For a specified alphabet naming, the two first-sixteen patterns at each end
    determine at most one word of length `5*n+4`. -/
theorem tight_cut_unique {s t : Word} {n : Nat} (hs : TightCut s n) (ht : TightCut t n)
    (hn : 5 ≤ n) (head : s.take 16 = t.take 16) (back : Bool)
    {x y z u v r : Letter}
    (sb : s.reverse.take 16 = (tightFront back x y z).take 16)
    (tb : t.reverse.take 16 = (tightFront back u v r).take 16) : s = t := by
  obtain ⟨rfl,rfl,rfl⟩ := end_names hs ht hn head back sb tb
  have suffixEq := sb.trans tb.symm
  apply List.ext_getElem?
  intro j
  have ls := hs.length_eq
  have lt := ht.length_eq
  by_cases left : j ≤ 5*(n-2)
  · exact agree_through_interior hs ht head j left
  by_cases past : 5*n+4 ≤ j
  · simp [List.getElem?_eq_none_iff.mpr (show s.length ≤ j by omega),
      List.getElem?_eq_none_iff.mpr (show t.length ≤ j by omega)]
  let k := 5*n+3-j
  have e := congrArg (fun w : Word => w[k]?) suffixEq
  simp only [List.getElem?_take, show k < 16 by dsimp [k]; omega,ite_true] at e
  rw [List.getElem?_reverse (by dsimp [k]; omega), List.getElem?_reverse (by dsimp [k]; omega)] at e
  simpa only [show s.length-1-k = j by dsimp [k]; omega,show t.length-1-k = j by dsimp [k]; omega] using e

end LeanProofs.Research.UniversalEraser
