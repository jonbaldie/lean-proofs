import LeanProofs.Research.DirectedCompletion.GadgetModel

namespace DirectedCompletion.Betweenness

structure Triple (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  deriving DecidableEq

def Triple.reverse (t : Triple n) : Triple n :=
  ⟨t.c, t.b, t.a, Ne.symm t.bc, Ne.symm t.ac, Ne.symm t.ab⟩

abbrev Block (n : Nat) := GadgetKind × Triple n

def allTriples (n : Nat) : List (Triple n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    (List.finRange n).filterMap fun c =>
      if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then some ⟨a,b,c,h.1,h.2.1,h.2.2⟩ else none

theorem mem_allTriples (t : Triple n) : t ∈ allTriples n := by
  rcases t with ⟨a,b,c,hab,hac,hbc⟩
  simp only [allTriples, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨a,b,List.mem_filterMap.mpr ⟨c, List.mem_finRange _, by simp [hab,hac,hbc]⟩⟩

private theorem flatMap_bound {l : List A} {f : A → List B}
    (h : ∀ x, (f x).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x
    omega

theorem count_allTriples (n : Nat) : (allTriples n).length ≤ n * (n*n) := by
  apply Nat.le_trans (flatMap_bound (m := n*n) ?_)
  · simp
  · intro a
    apply Nat.le_trans (flatMap_bound (m := n) ?_)
    · simp
    · intro b
      exact Nat.le_trans (List.length_filterMap_le ..) (by simp)

def blocks (n : Nat) (cs : List (Triple n)) : List (Block n) :=
  (allTriples n).map (fun t => (.acyclic,t)) ++
    cs.flatMap (fun t => [(.extreme,t),(.extreme,t.reverse)])

theorem count_blocks (cs : List (Triple n)) :
    (blocks n cs).length ≤ n * (n*n) + cs.length * 2 := by
  simp only [blocks,List.length_append,List.length_map]
  exact Nat.add_le_add (count_allTriples n) (flatMap_bound (by simp))

def Between (R : Rel Nat) (t : Triple n) : Prop :=
  (R t.a t.b ∧ R t.b t.c) ∨ (R t.c t.b ∧ R t.b t.a)

def TransitiveOn (R : Rel Nat) (U : List Nat) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, R x y → R y z → R x z

def Tournament (n : Nat) (R : Rel Nat) := Completion (fun _ _ => False) R (List.range n)

def Satisfiable (cs : List (Triple n)) : Prop :=
  ∃ R, Tournament n R ∧ TransitiveOn R (List.range n) ∧ ∀ t ∈ cs, Between R t

def Accepts (R : Rel Nat) (p : Block n) :=
  GadgetOK p.1 (R p.2.a p.2.b) (R p.2.a p.2.c) (R p.2.b p.2.c)

private theorem flip {R} (tour : Tournament n R) {a b : Fin n} (ne : a ≠ b) :
    R b a ↔ ¬ R a b := by
  have ha := List.mem_range.mpr a.isLt
  have hb := List.mem_range.mpr b.isLt
  have both := tour.both _ ha _ hb
  have tot := tour.total _ ha _ hb (fun eq => ne (Fin.ext eq))
  grind

theorem blocks_iff {R} (cs : List (Triple n)) (tour : Tournament n R) :
    (∀ p ∈ blocks n cs, Accepts R p) ↔
      TransitiveOn R (List.range n) ∧ ∀ t ∈ cs, Between R t := by
  constructor
  · intro ok
    constructor
    · intro x hx y hy z hz xy yz
      let a : Fin n := ⟨x,List.mem_range.mp hx⟩
      let b : Fin n := ⟨y,List.mem_range.mp hy⟩
      let c : Fin n := ⟨z,List.mem_range.mp hz⟩
      have ab : a ≠ b := by
        intro e; have eq : x = y := congrArg Fin.val e; exact tour.loopless y hy (eq ▸ xy)
      have bc : b ≠ c := by
        intro e; have eq : y = z := congrArg Fin.val e; exact tour.loopless z hz (eq ▸ yz)
      have ac : a ≠ c := by
        intro e
        have eq : x = z := congrArg Fin.val e
        exact (flip tour ab).mp (show R y x by simpa [eq] using yz) xy
      let t : Triple n := ⟨a,b,c,ab,ac,bc⟩
      have ht := ok (.acyclic,t) (List.mem_append_left _ (List.mem_map.mpr ⟨t,mem_allTriples t,rfl⟩))
      change (¬ (R x y ∧ R y z ∧ ¬R x z)) ∧ _ at ht
      exact Classical.byContradiction (fun h => ht.1 ⟨xy,yz,h⟩)
    · intro t ht
      have ext1 := ok (.extreme,t) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,by simp⟩))
      have ext2 := ok (.extreme,t.reverse) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,by simp⟩))
      change R t.a t.b ↔ R t.a t.c at ext1
      change R t.c t.b ↔ R t.c t.a at ext2
      simp only [Between, flip tour t.ab, flip tour t.ac, flip tour t.bc] at *
      grind
  · rintro ⟨tr,between⟩ p hp
    have trans' (a b c : Fin n) := tr a (List.mem_range.mpr a.isLt) b
      (List.mem_range.mpr b.isLt) c (List.mem_range.mpr c.isLt)
    rcases List.mem_append.mp hp with left | right
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp left
      change (¬ (_ ∧ _ ∧ ¬ _)) ∧ (¬ (¬ _ ∧ ¬ _ ∧ _))
      refine ⟨fun ⟨ab,bc,ac⟩ => ac (trans' t.a t.b t.c ab bc), ?_⟩
      rintro ⟨ab,bc,ac⟩
      exact (flip tour t.ac).mp (trans' t.c t.b t.a ((flip tour t.bc).mpr bc) ((flip tour t.ab).mpr ab)) ac
    · obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp right
      have h := between t ht
      have abc := trans' t.a t.b t.c
      have cba := trans' t.c t.b t.a
      simp only [Between, flip tour t.ab, flip tour t.ac, flip tour t.bc] at h cba
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl
      · change R t.a t.b ↔ R t.a t.c
        grind
      · change R t.c t.b ↔ R t.c t.a
        simp only [flip tour t.bc, flip tour t.ac]
        grind

end DirectedCompletion.Betweenness
