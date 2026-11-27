import LeanProofs.Research.UniversalEraser.Rigidity
import LeanProofs.Research.UniversalEraser.Hard

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

/-- Ignore the final gap and permit every internal gap longer than eight letters. -/
private def readFront (w : Word) : Word → Bool
  | [] => true
  | x :: xs => (List.range w.length).any fun i =>
      w[i]? == some x && (decide (8 < i) || reaches (w.take i) []) &&
      readFront (w.drop (i+1)) xs

private theorem readFront_of_steps {w t : Word} (h : Steps w t) (extra : Word) :
    readFront (w ++ extra) t := by
  replace h := steps_iff_gapRun.mp h
  induction h with
  | nil => rfl
  | @cons g r xs x gap _ ih =>
    apply List.any_eq_true.mpr
    refine ⟨g.length, List.mem_range.mpr (by simp), ?_⟩
    simp [List.append_assoc, reaches_iff, gap, ih]

/-- An order-`n` host of length `5*n+4` must fit every three-letter prefix
    before position eighteen, even when its remaining target is chosen adversarially. -/
theorem early_three {s : Word} {n : Nat} (adj : AdjFrom none s) (hc : TopCovers s n)
    (len : s.length = 5*n+4) (large : 4 ≤ n) (t : Word) (ht : t.length = 3) :
    ∃ pre post, s = pre ++ post ∧ pre.length ≤ 18 ∧ Steps pre t := by
  let v := hardWord s.reverse (n-3)
  have lv : v.length = n-3 := hardWord_length ..
  have hne : v ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨tail,x,eq⟩ := (List.eq_nil_or_concat v).resolve_left hne
  rw [List.concat_eq_append] at eq
  have hl : (t ++ x :: tail.reverse).length = n := by simp [eq] at lv; simp [ht]; omega
  obtain ⟨i,keep,hr,hs⟩ := middle_endpoint (hc _ hl)
  rw [← eq] at hr
  have bound := hard_bound (protected_reverse adj) (topCovers_reverse hc) (k := n-3)
    (by omega) (by omega)
  have := hard_least hr
  obtain ⟨pre,post,hi,split,keep⟩ := Ends.snoc_iff.mp keep
  exact ⟨pre, x::post,split,by dsimp [v] at *; omega,keep⟩

private theorem readFront_three {s : Word} {n : Nat} (adj : AdjFrom none s) (hc : TopCovers s n)
    (len : s.length = 5*n+4) (large : 4 ≤ n) (x y z : Letter) :
    readFront (s.take 18) [x,y,z] := by
  obtain ⟨pre,post,rfl,short,keep⟩ := early_three adj hc len large [x,y,z] rfl
  rw [List.take_append, List.take_of_length_le short]
  exact readFront_of_steps keep _

/-- The two possible eighteen-letter beginnings, with a freely chosen alphabet naming. -/
def tightFront (alt : Bool) (x y t : Letter) : Word :=
  let u := if alt then x else t
  let v := if alt then t else x
  [x,y,x,y,x,t,x,t,x,t,y,u,y,u,y,v,y,v]

private def candidateFront (x y t u z w v q r extra : Letter) : Word :=
  [x,y,x,y,x,t,u,z,u,t,w,v,q,v,w,r,extra,r]

private theorem extract_front {s : Word} {n : Nat} (cut : TightCut s n) (hn : 5 ≤ n)
    (adj : AdjFrom none s) {x y t : Letter} (first : s.take 6 = [x,y,x,y,x,t]) :
    ∃ u z w v q r extra, s.take 18 = candidateFront x y t u z w v q r extra ∧ extra ≠ r ∧
      t ≠ u ∧ t ≠ w ∧ u ≠ w ∧ (z = t ∨ z = w) ∧
      w ≠ v ∧ w ≠ r ∧ v ≠ r ∧ (q = w ∨ q = r) := by
  obtain ⟨m,u,z,w,h₅,h₆,h₇,h₈,h₉,h₁₀,mu,mw,uw,zs⟩ := cut.forward 1 (by omega)
  obtain ⟨v₀,v,q,r,k₁₀,k₁₁,k₁₂,k₁₃,k₁₄,k₁₅,nv,nr,vr,qs⟩ := cut.forward 2 (by omega)
  obtain ⟨_,a₀,_,_,_,p₁₇,p₁₆,p₁₅,_,_,_,_,_,zcase⟩ := cut.backward (n-3) (by omega)
  have len := cut.length_eq
  rw [List.getElem?_reverse (by omega), show s.length-1-(5*(n-3)+1) = 17 by omega] at p₁₇
  rw [List.getElem?_reverse (by omega), show s.length-1-(5*(n-3)+2) = 16 by omega] at p₁₆
  rw [List.getElem?_reverse (by omega), show s.length-1-(5*(n-3)+3) = 15 by omega] at p₁₅
  have e0 := congrArg (fun l : Word => l[0]?) first
  simp only [List.getElem?_take] at e0
  dsimp at e0
  have e1 := congrArg (fun l : Word => l[1]?) first
  simp only [List.getElem?_take] at e1
  dsimp at e1
  have e2 := congrArg (fun l : Word => l[2]?) first
  simp only [List.getElem?_take] at e2
  dsimp at e2
  have e3 := congrArg (fun l : Word => l[3]?) first
  simp only [List.getElem?_take] at e3
  dsimp at e3
  have e4 := congrArg (fun l : Word => l[4]?) first
  simp only [List.getElem?_take] at e4
  dsimp at e4
  have e5 := congrArg (fun l : Word => l[5]?) first
  simp only [List.getElem?_take] at e5
  dsimp at e5
  obtain rfl : m = t := Option.some.inj (h₅.symm.trans e5)
  obtain rfl : v₀ = w := Option.some.inj (k₁₀.symm.trans h₁₀)
  obtain rfl : a₀ = r := Option.some.inj (p₁₅.symm.trans k₁₅)
  refine ⟨_,_,_,_,_,_,_,?_,fun e => adj_index adj 15 k₁₅ (p₁₆.trans (congrArg some e)),mu,mw,uw,zs,nv,nr,vr,qs⟩
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  by_cases hj : j < 18
  · simp only [hj,ite_true]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
    all_goals first | assumption | rfl
  · simp only [hj,ite_false]
    exact (List.getElem?_eq_none_iff.mpr (by simpa [candidateFront] using Nat.le_of_not_gt hj)).symm

private theorem other_pair {x y t u w : Letter}
    (xy : x ≠ y) (xt : x ≠ t) (yt : y ≠ t) (tu : t ≠ u) (tw : t ≠ w) (uw : u ≠ w) :
    (u=x ∧ w=y) ∨ (u=y ∧ w=x) := by
  cases x <;> cases y <;> cases t <;> cases u <;> cases w <;> simp_all

private theorem other_letter {x y t d : Letter} (xy : x ≠ y) (xt : x ≠ t)
    (yt : y ≠ t) (dt : d ≠ t) : d=x ∨ d=y := by
  cases x <;> cases y <;> cases t <;> cases d <;> simp_all

private theorem screen_front {x y t u z w v q r extra : Letter} (xy : x ≠ y) (xt : x ≠ t) (yt : y ≠ t)
    (tu : t ≠ u) (tw : t ≠ w) (uw : u ≠ w) (zs : z = t ∨ z = w)
    (wv : w ≠ v) (wr : w ≠ r) (vr : v ≠ r) (qs : q = w ∨ q = r) (er : extra ≠ r)
    (reads : ∀ h j k : Letter, readFront (candidateFront x y t u z w v q r extra) [h,j,k]) :
    ∃ alt, (candidateFront x y t u z w v q r extra).take 16 = (tightFront alt x y t).take 16 := by
  have ends := other_letter wv wr vr er
  rcases other_pair xy xt yt tu tw uw with ⟨hu,hw⟩ | ⟨hu,hw⟩ <;> subst u <;> subst w
  · rcases other_pair xt xy yt.symm wv wr vr with ⟨hv,hr⟩ | ⟨hv,hr⟩ <;> subst v <;> subst r
    · rcases zs with hz | hz <;> subst z <;> rcases qs with hq | hq <;> subst q
      · exact ⟨true,rfl⟩
      · rcases ends with he | he <;> subst extra
        · have h := reads t x x
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads t y t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads y t x
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads y t y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads x x x
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads y y y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
    · rcases zs with hz | hz <;> subst z <;> rcases qs with hq | hq <;> subst q
      · exact ⟨false,rfl⟩
      · rcases ends with he | he <;> subst extra
        · have h := reads t t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads t t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads y y t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads y y y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads x t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads x t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
  · rcases other_pair yt xy.symm xt.symm wv wr vr with ⟨hv,hr⟩ | ⟨hv,hr⟩ <;> subst v <;> subst r
    · rcases zs with hz | hz <;> subst z <;> rcases qs with hq | hq <;> subst q
      · rcases ends with he | he <;> subst extra
        · have h := reads y y y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads y y y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads y y y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads y y y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads x t y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads x t x
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads x t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads x t x
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
    · rcases zs with hz | hz <;> subst z <;> rcases qs with hq | hq <;> subst q
      · rcases ends with he | he <;> subst extra
        · have h := reads y y y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads y y x
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads y y y
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads y y x
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads x t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads x t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
      · rcases ends with he | he <;> subst extra
        · have h := reads x t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)
        · have h := reads x t t
          exact False.elim (by revert h; cases x <;> cases y <;> cases t <;> first | contradiction | decide +kernel)

theorem tight_front_classification {s : Word} {n : Nat} (cut : TightCut s n) (hn : 5 ≤ n)
    (adj : AdjFrom none s) (hc : TopCovers s n) {x y t : Letter}
    (first : s.take 6 = [x,y,x,y,x,t]) (xy : x ≠ y) (xt : x ≠ t) (yt : y ≠ t) :
    ∃ alt, s.take 16 = (tightFront alt x y t).take 16 := by
  obtain ⟨u,z,w,v,q,r,extra,eq,ne,tu,tw,uw,zs,wv,wr,vr,qs⟩ := extract_front cut hn adj first
  have reads (h j k : Letter) := readFront_three adj hc cut.length_eq (by omega) h j k
  simp only [eq] at reads
  obtain ⟨alt,e⟩ := screen_front xy xt yt tu tw uw zs wv wr vr qs ne reads
  exact ⟨alt,by simpa [List.take_take] using (congrArg (List.take 16) eq).trans e⟩

end LeanProofs.Research.UniversalEraser
