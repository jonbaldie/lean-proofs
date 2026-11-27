import LeanProofs.Research.ButterflyRewiring.Incidence
import LeanProofs.Research.ButterflyRewiring.Medians
import LeanProofs.Research.ButterflyRewiring.Projection

namespace ButterflyRewiring

def leftVertices : List LeftVertex := [.a,.b,.c,.d]

private def pairKind : LeftVertex → LeftVertex → Kind
  | .a,.b | .b,.a => .ab
  | .c,.d | .d,.c => .cd
  | .a,.c | .c,.a => .ac
  | .b,.d | .d,.b => .bd
  | .a,.d | .d,.a => .ad
  | .b,.c | .c,.b => .bc
  | _,_ => .ab

def Kind.rename (f : LeftVertex → LeftVertex) : Kind → Kind
  | .ab => pairKind (f .a) (f .b)
  | .cd => pairKind (f .c) (f .d)
  | .ac => pairKind (f .a) (f .c)
  | .bd => pairKind (f .b) (f .d)
  | .ad => pairKind (f .a) (f .d)
  | .bc => pairKind (f .b) (f .c)

/-- Relabel the four left vertices and reorder the list of right labels. -/
def Isomorphic (u v : List Kind) : Prop :=
  ∃ f : LeftVertex → LeftVertex, (leftVertices.map f).Perm leftVertices ∧ (u.map (Kind.rename f)).Perm v

private def shiftVertex : LeftVertex → LeftVertex → LeftVertex
  | .a, x => x
  | .b,.a => .b | .b,.b => .a | .b,.c => .d | .b,.d => .c
  | .c,.a => .c | .c,.b => .d | .c,.c => .a | .c,.d => .b
  | .d,.a => .d | .d,.b => .c | .d,.c => .b | .d,.d => .a

/-- Fix vertex a and permute b,c,d so that the induced action on counts is p.act. -/
private def fixFirst : Order6 → LeftVertex → LeftVertex
  | _, .a => .a
  | .abc,x => x
  | .bac,.b => .c | .bac,.c => .b | .bac,.d => .d
  | .acb,.b => .b | .acb,.c => .d | .acb,.d => .c
  | .bca,.b => .d | .bca,.c => .b | .bca,.d => .c
  | .cab,.b => .c | .cab,.c => .d | .cab,.d => .b
  | .cba,.b => .d | .cba,.c => .c | .cba,.d => .b

private def row (o : LeftVertex) (p : Order6) (v : LeftVertex) := shiftVertex o (fixFirst p v)

private def orders : List Order6 := [.abc,.bac,.acb,.bca,.cab,.cba]

private theorem row_complete (f : LeftVertex → LeftVertex)
    (h : (leftVertices.map f).Perm leftVertices) : ∃ o p, f = row o p := by
  have covers (w x y z : LeftVertex) : [w,x,y,z].Perm leftVertices →
      leftVertices.any (fun o => orders.any (fun p => leftVertices.map (row o p) == [w,x,y,z])) := by
    cases w <;> cases x <;> cases y <;> cases z <;> decide
  have all := covers (f .a) (f .b) (f .c) (f .d) h
  simp only [List.any_eq_true, beq_iff_eq] at all
  obtain ⟨o,_,p,_,eq⟩ := all
  simp only [leftVertices, List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
  exact ⟨o,p,funext fun v => by cases v <;> simp_all⟩

theorem rename_neighbors {f : LeftVertex → LeftVertex} (h : (leftVertices.map f).Perm leftVertices)
    (k : Kind) : (k.neighbors.map f).Perm ((Kind.rename f k).neighbors) := by
  obtain ⟨o,p,rfl⟩ := row_complete f h
  cases o <;> cases p <;> cases k <;> decide

private theorem row_perm (o : LeftVertex) (p : Order6) :
    (leftVertices.map (row o p)).Perm leftVertices := by cases o <;> cases p <;> decide

private def kinds : List Kind := [.ab,.cd,.ac,.bd,.ad,.bc]

private theorem rename_bij (o : LeftVertex) (p : Order6) :
    (kinds.map (Kind.rename (row o p))).Perm kinds := by cases o <;> cases p <;> decide

private theorem count_image (f : Kind → Kind) (h : (kinds.map f).Perm kinds) (x : Kind)
    (w : List Kind) : (w.map f).count (f x) = w.count x := by
  have nd : (kinds.map f).Nodup := h.nodup_iff.mpr (by decide)
  have inj (a b : Kind) (eq : f a = f b) : a = b := by
    simp [kinds] at nd
    cases a <;> cases b <;> simp_all
  induction w with
  | nil => rfl
  | cons a w ih =>
      by_cases ha : a = x
      · subst a; simp [ih]
      · have hn : f a ≠ f x := fun eq => ha (inj a x eq)
        simp [ha,hn,ih]

private theorem row_realizes {u : List Kind} {s : Triple} (hu : Realizes u s)
    (o : LeftVertex) (p : Order6) : Realizes (u.map (Kind.rename (row o p))) (p.act s) := by
  intro k
  have hp := rename_bij o p
  have all : k ∈ kinds := by cases k <;> decide
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr all)
  rw [count_image _ hp, hu]
  cases o <;> cases p <;> cases j <;> rfl

private theorem iso_orbit {u v : List Kind} {d b} (hu : Fiber d b u) (hv : Fiber d b v) :
    Isomorphic u v ↔ ∃ p : Order6, signature v = p.act (signature u) := by
  constructor
  · rintro ⟨f,hf,hw⟩
    obtain ⟨o,p,rfl⟩ := row_complete f hf
    exact ⟨p,realizes_signature (fun k => (hw.count_eq k).symm.trans
      (row_realizes (realizes_regular hu.1) o p k))⟩
  · rintro ⟨p,hp⟩
    refine ⟨row .a p,row_perm _ _,List.perm_iff_count.mpr fun k => ?_⟩
    rw [row_realizes (realizes_regular hu.1), realizes_regular hv.1, hp]

def InClass (w : List Kind) (s : Triple) : Prop :=
  Sorted s ∧ ∃ p : Order6, signature w = p.act s

private theorem composeAct (p r : Order6) (s : Triple) : ∃ k : Order6, k.act s = p.act (r.act s) := by
  cases p <;> cases r <;> first
    | exact ⟨.abc,rfl⟩ | exact ⟨.bac,rfl⟩ | exact ⟨.acb,rfl⟩
    | exact ⟨.bca,rfl⟩ | exact ⟨.cab,rfl⟩ | exact ⟨.cba,rfl⟩

private theorem betweenOrders (p r : Order6) (s : Triple) : ∃ k : Order6, k.act (p.act s) = r.act s := by
  cases p <;> cases r <;> first
    | exact ⟨.abc,rfl⟩ | exact ⟨.bac,rfl⟩ | exact ⟨.acb,rfl⟩
    | exact ⟨.bca,rfl⟩ | exact ⟨.cab,rfl⟩ | exact ⟨.cba,rfl⟩

theorem isomorphic_iff_common_class {u v : List Kind} {d b} (hu : Fiber d b u) (hv : Fiber d b v) :
    Isomorphic u v ↔ ∃ s, InClass u s ∧ InClass v s := by
  rw [iso_orbit hu hv]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨s,hs,r,hr⟩ := sorted_rep (signature u)
    obtain ⟨k,hk⟩ := composeAct p r s
    exact ⟨s,⟨hs,r,hr.symm⟩,hs,k,by rw [hk,hr,hp]⟩
  · rintro ⟨s,⟨_,p,hp⟩,_,r,hr⟩
    obtain ⟨k,hk⟩ := betweenOrders p r s
    exact ⟨k,by rw [hp,hr,hk]⟩

theorem inClass_unique {w s t} (hs : InClass w s) (ht : InClass w t) : s = t := by
  obtain ⟨⟨sa,sb⟩,p,hp⟩ := hs
  obtain ⟨⟨ta,tb⟩,r,hr⟩ := ht
  have same := hp.symm.trans hr
  cases s; cases t
  cases p <;> cases r <;> simp only [Order6.act, Triple.mk.injEq] at * <;> omega

def OccupiedClass (d b : Nat) (s : Triple) : Prop :=
  ∃ w, Fiber d b w ∧ InClass w s

private theorem classSpectral {d b w s} (h : Fiber d b w) (hs : InClass w s) :
    Spectral d (b+d) s := by
  obtain ⟨_,p,hp⟩ := hs
  exact (p.spectral_iff s).mp (hp ▸ spectral_of_fiber h)

theorem occupiedClass_iff {d b s} : OccupiedClass d b s ↔ Spectral d (b+d) s ∧ Sorted s := by
  constructor
  · rintro ⟨w,hw,hs⟩
    exact ⟨classSpectral hw hs,hs.1⟩
  · rintro ⟨h,hs⟩
    exact ⟨blocks s,fiber_of_realizes (realizes_blocks s) h,hs,.abc,realizes_signature (realizes_blocks s)⟩

/-- One positive-size swap between labeled representatives of the two classes. -/
def ClassStep (d b q : Nat) (s t : Triple) : Prop :=
  ∃ u v n, Fiber d b u ∧ InClass u s ∧ Fiber d b v ∧ InClass v t ∧
    0 < n ∧ n ≤ q ∧ Nonempty (SwapWitness n u v)

def UnlabeledConnected (d b q : Nat) : Prop :=
  ∀ s t, OccupiedClass d b s → OccupiedClass d b t → Path (ClassStep d b q) s t

private theorem classStep_bound {d b q s t} (h : ClassStep d b q s t) :
    Spectral d (b+d) t ∧ Sorted t ∧ s.dist t ≤ q := by
  obtain ⟨u,v,n,hu,cs,hv,ct,_,cost,sw⟩ := h
  have hs := classSpectral hu cs
  have ht := classSpectral hv ct
  have len := (fiber_length hu).trans (fiber_length hv).symm
  have he := (swapWitness_iff hu.1 hv.1 len).mp sw
  obtain ⟨ss,p,hp⟩ := cs
  obtain ⟨st,r,hr⟩ := ct
  have bound := dist_le_removed (realizes_regular hu.1) (realizes_regular hv.1) len
  rw [hp, hr, he] at bound
  exact ⟨ht,st,Nat.le_trans (sorted_dist_le_permuted ss st hs ht p r) (Nat.le_trans bound cost)⟩

private theorem classPath_of_sorted {d b q s t} (hs : Spectral d (b+d) s) (ss : Sorted s)
    (path : SortedPath d (b+d) q s t) : Path (ClassStep d b q) s t := by
  suffices res : Spectral d (b+d) t ∧ Sorted t ∧ Path (ClassStep d b q) s t from res.2.2
  induction path with
  | refl => exact ⟨hs,ss,.refl _⟩
  | @tail x y _ edge ih =>
      obtain ⟨hy,sy,small⟩ := edge
      obtain ⟨hx,sx,p⟩ := ih
      refine ⟨hy,sy,?_⟩
      by_cases eq : x = y
      · exact eq ▸ p
      have pos : 0 < x.dist y := by
        obtain ⟨xa,xb,xc⟩ := x
        obtain ⟨ya,yb,yc⟩ := y
        dsimp [Triple.dist]
        simp only [Triple.mk.injEq] at eq
        omega
      obtain ⟨u,v,hu,hv,cost⟩ := exists_optimal x y (hx.1.trans hy.1.symm)
      have fu := fiber_of_realizes hu hx
      have fv := fiber_of_realizes hv hy
      have len := (fiber_length fu).trans (fiber_length fv).symm
      exact p.tail ⟨u,v,_,fu,⟨sx,.abc,realizes_signature hu⟩,fv,⟨sy,.abc,realizes_signature hv⟩,
        pos,small,(swapWitness_iff fu.1 fv.1 len).mpr cost⟩

theorem unlabeled_cutoff (d b q : Nat) :
    UnlabeledConnected d b q ↔ 2*medianGap d (b+d) ≤ q := by
  rw [← sorted_connected_iff_gap]
  constructor
  · intro hc s t hs ht ss st
    exact (hc s t (occupiedClass_iff.mpr ⟨hs,ss⟩)
      (occupiedClass_iff.mpr ⟨ht,st⟩)).map classStep_bound
  · intro hc s t hs ht
    obtain ⟨hs,ss⟩ := occupiedClass_iff.mp hs
    obtain ⟨ht,st⟩ := occupiedClass_iff.mp ht
    exact classPath_of_sorted hs ss (hc s t hs ht ss st)

end ButterflyRewiring
