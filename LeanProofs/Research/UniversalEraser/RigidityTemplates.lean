import LeanProofs.Research.UniversalEraser.AtThreshold
import LeanProofs.Research.UniversalEraser.RigidityUnique
import LeanProofs.Research.UniversalEraser.Templates

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

private def oriented (rev : Bool) (s : Word) : Word := if rev then s.reverse else s

private def sample (alt variant rev : Bool) (k r d : Nat) : Letter :=
  if rev then templateLetter alt variant (r+k) (5*(r:Int)+3-d)
  else templateLetter alt variant (k+r) (5*(k:Int)+d)

private theorem sample_phase (alt variant rev : Bool) {d : Nat} (bounded : d ≤ 15) (k r : Nat) :
    sample alt variant rev k r d = sample alt variant rev (phase k) (phase r) d := by
  cases rev
  · exact template_local alt variant k r d (by omega) (by omega)
  · simpa [sample,Int.add_sub_assoc] using
      template_local alt variant r k (3-(d:Int)) (by omega) (by omega)

private theorem template_index (alt var : Bool) {n j : Nat} (bound : j < 5*n+4) :
    (template alt var n)[j]? = some (templateLetter alt var n j) := by
  simp [template,readLetters,bound]

private theorem sample_index (alt var rev : Bool) (k r d : Nat) (bound : d < 5*r+4) :
    (oriented rev (template alt var (k+r)))[5*k+d]? = some (sample alt var rev k r d) := by
  cases rev
  · rw [show oriented false (template alt var (k+r)) = template alt var (k+r) by rfl,
        template_index _ _ (by omega)]
    simp [sample]
  · simp only [oriented,ite_true]
    rw [List.getElem?_reverse (by simp; omega),template_length,template_index _ _ (by omega)]
    simp only [sample,ite_true]
    congr 2 <;> omega

private def windowOK (g : Nat → Letter) : Bool :=
  g 3 == g 1 && g 4 == g 0 && g 0 != g 1 && g 0 != g 5 && g 1 != g 5 &&
  (g 2 == g 0 || g 2 == g 5)

private theorem checkedWindows : ∀ (alt var rev : Bool) (k r : Fin 18),
    5 ≤ k.val+r.val → 3 ≤ r.val → windowOK (sample alt var rev k.val r.val) := by
  decide +kernel

private theorem template_windows (alt var rev : Bool) (n i : Nat) (hn : 5 ≤ n) (hi : i+3 ≤ n) :
    TightWindow (oriented rev (template alt var n)) (5*i) := by
  let r := n-i
  have total : i+r = n := by dsimp [r]; omega
  have ⟨pi,_,iCases⟩ := phase_spec i
  have ⟨pr,_,rCases⟩ := phase_spec r
  have ready := checkedWindows alt var rev ⟨phase i,pi⟩ ⟨phase r,pr⟩
    (by change 5 ≤ phase i + phase r; rcases iCases with h|h <;> rcases rCases with g|g <;> omega)
    (by change 3 ≤ phase r; rcases rCases with g|g <;> omega)
  let g := sample alt var rev i r
  have read (d : Nat) (hd : d ≤ 5) :
      (oriented rev (template alt var n))[5*i+d]? = some (g d) :=
    total ▸ sample_index alt var rev i r d (by omega)
  have check : windowOK g := by
    simpa only [windowOK,g,sample_phase alt var rev (d:=0) (by decide) i r,
      sample_phase alt var rev (d:=1) (by decide) i r,sample_phase alt var rev (d:=2) (by decide) i r,
      sample_phase alt var rev (d:=3) (by decide) i r,sample_phase alt var rev (d:=4) (by decide) i r,
      sample_phase alt var rev (d:=5) (by decide) i r] using ready
  simp only [windowOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at check
  obtain ⟨⟨⟨⟨⟨h₃,h₄⟩,h₀₁⟩,h₀₅⟩,h₁₅⟩,h₂⟩ := check
  exact ⟨g 0,g 1,g 2,g 5,read 0 (by decide),read 1 (by decide),read 2 (by decide),
    (read 3 (by decide)).trans (congrArg some h₃),(read 4 (by decide)).trans (congrArg some h₄),
    read 5 (by decide),h₀₁,h₀₅,h₁₅,h₂⟩

theorem template_tight_cut (alt var : Bool) {n : Nat} (hn : 5 ≤ n) :
    TightCut (template alt var n) n :=
  ⟨template_length ..,fun i hi => template_windows alt var false n i hn hi,
    fun i hi => template_windows alt var true n i hn hi⟩

private theorem checkedEnds : ∀ (alt var rev : Bool) (n : Fin 18), 5 ≤ n.val →
    let g := sample alt var rev 0 n
    let front := if rev then tightFront var (g 0) (g 1) (g 5) else tightFront alt .a .b .c
    ∀ j : Fin 16, front[j.val]? = some (g j.val) := by decide +kernel

private theorem template_ends (alt var rev : Bool) {n : Nat} (hn : 5 ≤ n) :
    let g := sample alt var rev 0 n
    let front := if rev then tightFront var (g 0) (g 1) (g 5) else tightFront alt .a .b .c
    (oriented rev (template alt var n)).take 16 = front.take 16 := by
  obtain ⟨bound,_,pCases⟩ := phase_spec n
  have transport (d : Nat) (hd : d ≤ 15) :
      sample alt var rev 0 n d = sample alt var rev 0 (phase n) d :=
    sample_phase alt var rev hd 0 n
  dsimp only
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take]
  by_cases small : j < 16
  · simp only [small,ite_true]
    have he := checkedEnds alt var rev ⟨phase n,bound⟩
      (by change 5 ≤ phase n; rcases pCases with h|h <;> omega) ⟨j,small⟩
    have hp := sample_index alt var rev 0 n j (by omega)
    simp only [Nat.zero_add,Nat.mul_zero] at hp
    rw [hp]
    simp only [transport _ (show j ≤ 15 by omega),transport 0 (by decide),
      transport 1 (by decide),transport 5 (by decide)]
    exact he.symm
  · simp [small]

private theorem map_window {s : Word} {p : Nat} {f : Letter → Letter}
    (hf : ∀ x y, f x = f y → x=y) (h : TightWindow s p) : TightWindow (s.map f) p := by
  obtain ⟨x,y,z,t,h₀,h₁,h₂,h₃,h₄,h₅,xy,xt,yt,zs⟩ := h
  refine ⟨f x,f y,f z,f t,?_,?_,?_,?_,?_,?_,fun e => xy (hf _ _ e),
    fun e => xt (hf _ _ e),fun e => yt (hf _ _ e),zs.elim (fun e => Or.inl (congrArg f e)) (fun e => Or.inr (congrArg f e))⟩
  all_goals simp [List.getElem?_map,h₀,h₁,h₂,h₃,h₄,h₅]

private theorem map_cut {s : Word} {n : Nat} {f : Letter → Letter}
    (hf : ∀ x y, f x = f y → x=y) (h : TightCut s n) : TightCut (s.map f) n :=
  ⟨by simpa using h.length_eq,fun i hi => map_window hf (h.forward i hi),
    fun i hi => by simpa using map_window hf (h.backward i hi)⟩

private def nameLetters (x y z : Letter) : Letter → Letter
  | .a => x | .b => y | .c => z

private theorem map_front (f : Letter → Letter) (back : Bool) (x y z : Letter) :
    (tightFront back x y z).map f = tightFront back (f x) (f y) (f z) := by
  cases back <;> rfl

/-- Every host at the threshold is a relabeling of one of the four explicit templates. -/
theorem templates_necessary {s : Word} {n : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hn : 5 ≤ n) (len : s.length = 5*n+4) :
    ∃ (alt variant : Bool) (f : Letter → Letter),
      (∀ x y, f x = f y → x=y) ∧ s = (template alt variant n).map f := by
  have front {w : Word} (hw : AdjFrom none w) (cov : TopCovers w n) (length : w.length = 5*n+4) :
      ∃ alt x y z, w.take 16 = (tightFront alt x y z).take 16 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    have cut := threshold_tight_cut hw cov hn length
    obtain ⟨x,y,z,head,xy,xz,yz⟩ := threshold_first_block hw cov (by omega)
      (by simp [length,show n ≠ 3 by omega])
    obtain ⟨alt,he⟩ := tight_front_classification cut hn hw cov head xy xz yz
    exact ⟨alt,x,y,z,he,xy,xz,yz⟩
  obtain ⟨alt,x,y,z,head,xy,xz,yz⟩ := front ha hc len
  obtain ⟨back,u,v,r,tail,_,_,_⟩ := front (protected_reverse ha) (topCovers_reverse hc) (by simpa using len)
  let f := nameLetters x y z
  have inj : ∀ a' b', f a' = f b' → a'=b' := by
    intro a' b'; cases a' <;> cases b' <;> simp [f,nameLetters,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  have first := congrArg (List.map f) (template_ends alt back false hn)
  have last := congrArg (List.map f) (template_ends alt back true hn)
  simp only [oriented,Bool.false_eq_true,ite_false,List.map_take,map_front] at first
  simp only [oriented,ite_true,List.map_take,List.map_reverse,map_front] at last
  exact ⟨alt,back,f,inj,tight_cut_unique (threshold_tight_cut ha hc hn len)
    (map_cut inj (template_tight_cut alt back hn)) hn (head.trans first.symm) back tail last⟩

end LeanProofs.Research.UniversalEraser
