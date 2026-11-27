import LeanProofs.Research.PrimitiveCRT.Chord

namespace PrimitiveCRT.Chord

/-- The best packing on a path, and the best after removing its last vertex. -/
def pathScores (good : Nat → Bool) (start : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n+1 =>
    let (best, previous) := pathScores good start n
    (if good (start+n) then max best (previous+1) else best, best)

private def Packing (good : Nat → Bool) (s n : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, s ≤ x ∧ x < s+n ∧ good x ∧ x+1 ∉ xs

private theorem scores_prev (g : Nat → Bool) (s n : Nat) :
    (pathScores g s n).2 = (pathScores g s (n-1)).1 := by
  cases n <;> simp [pathScores]

private theorem packing_step (g : Nat → Bool) (s n t : Nat) :
    (∃ xs, Packing g s (n+1) xs ∧ xs.length = t) ↔
      (∃ xs, Packing g s n xs ∧ xs.length = t) ∨
      (g (s+n) ∧ ∃ xs, Packing g s (n-1) xs ∧ xs.length+1 = t) := by
  constructor
  · rintro ⟨xs, ⟨nd, h⟩, rfl⟩
    by_cases last : s+n ∈ xs
    · right
      refine ⟨(h _ last).2.2.1, xs.erase (s+n), ⟨nd.erase _, ?_⟩, ?_⟩
      · intro x hx
        have hx' := List.mem_of_mem_erase hx
        obtain ⟨lo,hi,good,skip⟩ := h x hx'
        have ne : x ≠ s+n := fun e => nd.not_mem_erase (e ▸ hx)
        have ne' : x+1 ≠ s+n := fun e => skip (e ▸ last)
        exact ⟨lo,by omega,good,fun he => skip (List.mem_of_mem_erase he)⟩
      · rw [List.length_erase_of_mem last]
        have := List.length_pos_of_mem last
        omega
    · left
      refine ⟨xs, ⟨nd, ?_⟩, rfl⟩
      intro x hx
      have := h x hx
      have : x ≠ s+n := fun e => last (e ▸ hx)
      exact ⟨by grind,by grind,by grind⟩
  · rintro (⟨xs, ⟨nd,h⟩, rfl⟩ | ⟨good,xs,⟨nd,h⟩,rfl⟩)
    · refine ⟨xs,⟨nd,fun x hx => ?_⟩,rfl⟩
      obtain ⟨lo,hi,hg,hs⟩ := h x hx
      exact ⟨lo,by omega,hg,hs⟩
    · have lt (x : Nat) (hx : x ∈ xs) := (h x hx).2.1
      refine ⟨(s+n)::xs, ⟨List.nodup_cons.mpr ⟨fun hx => by have := lt _ hx; omega,nd⟩, ?_⟩,rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨by omega,by omega,good,?_⟩
        intro he
        rcases List.mem_cons.mp he with he|he
        · omega
        · have := lt _ he; omega
      · obtain ⟨lo,hi,hg,skip⟩ := h x hx
        refine ⟨lo,by omega,hg,?_⟩
        intro he
        rcases List.mem_cons.mp he with he|he
        · omega
        · exact skip he

private theorem packing_iff_score (g : Nat → Bool) (s n t : Nat) :
    (∃ xs, Packing g s n xs ∧ xs.length = t) ↔ t ≤ (pathScores g s n).1 := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [pathScores, Nat.le_zero]
      constructor
      · rintro ⟨xs,⟨_,h⟩,rfl⟩
        cases xs with
        | nil => rfl
        | cons x xs => have := h x (List.mem_cons_self ..); omega
      · rintro rfl
        exact ⟨[],by simp [Packing], rfl⟩
    | succ n =>
      rw [packing_step, ih n (by omega)]
      have eq : (∃ xs, Packing g s (n-1) xs ∧ xs.length+1=t) ↔
          0 < t ∧ t-1 ≤ (pathScores g s (n-1)).1 := by
        constructor
        · rintro ⟨xs, hh, rfl⟩
          exact ⟨by omega,(ih _ (by omega) _).mp ⟨xs,hh,by omega⟩⟩
        · rintro ⟨ht,hh⟩
          obtain ⟨xs,hx,he⟩ := (ih _ (by omega) _).mpr hh
          exact ⟨xs,hx,by omega⟩
      rw [eq]
      simp only [pathScores, scores_prev]
      cases g (s+n) <;> simp <;> omega

private def before {p : Nat} (y : Fin p) := advance y (p-1)

private theorem before_iff {p : Nat} (x y : Fin p) :
    advance x 1 = y ↔ x = before y := by
  have hp := x.isLt
  have idp (z : Fin p) : advance z p = z := Fin.ext (by simp [advance, Nat.mod_eq_of_lt z.isLt])
  constructor
  · rintro rfl
    simp only [before, advance_add, show 1+(p-1)=p by omega, idp]
  · rintro rfl
    simp only [before, advance_add, show p-1+1=p by omega, idp]

private def goodOmission (p : Nat) (test : Fin p → Bool) (x : Nat) : Bool :=
  if h : x < p then test (before ⟨x,h⟩) else false

/-- A circular packing omits at least one endpoint of the displayed linear order. -/
def circleScore (p : Nat) (test : Fin p → Bool) : Nat :=
  max (pathScores (goodOmission p test) 0 (p-1)).1
      (pathScores (goodOmission p test) 1 (p-1)).1

theorem separated_iff_score {p t : Nat} (hp : 2 ≤ p) (test : Fin p → Bool) :
    Separated (fun x => test x = true) t ↔ t ≤ circleScore p test := by
  let g := goodOmission p test
  change _ ↔ t ≤ max (pathScores g 0 (p-1)).1 (pathScores g 1 (p-1)).1
  rw [show ∀ a b : Nat, t ≤ max a b ↔ t ≤ a ∨ t ≤ b from fun a b => by omega, ← packing_iff_score, ← packing_iff_score]
  have good (x : Fin p) : g x.val = true ↔ ∃ z, test z = true ∧ advance z 1 = x := by
    simp only [g,goodOmission,dite_eq_left x.isLt,before_iff]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  constructor
  · rintro ⟨os,nd,len,h⟩
    let ns := os.map Fin.val
    have hn : ns.Nodup := List.Pairwise.map _ (fun _ _ ne e => ne (Fin.ext e)) nd
    have build (s : Nat) (bound : ∀ x ∈ os, s ≤ x.val ∧ x.val < s+(p-1)) :
        ∃ xs, Packing g s (p-1) xs ∧ xs.length=t := by
      refine ⟨ns,⟨hn,?_⟩,by simpa [ns] using len⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨lo,hi⟩ := bound _ hx
      refine ⟨lo,hi,(good x).mpr (h x hx).1,?_⟩
      intro hm
      obtain ⟨y,hy,ey⟩ := List.mem_map.mp hm
      have eq : advance x 1 = y := Fin.ext (by simp [advance, ← ey,Nat.mod_eq_of_lt y.isLt])
      exact (h x hx).2 (eq ▸ hy)
    by_cases last : (⟨p-1,by omega⟩ : Fin p) ∈ os
    · right
      apply build
      intro x hx
      have hz := (h _ last).2
      have z : x.val ≠ 0 := by
        intro e
        apply hz
        have eq : advance (⟨p-1,by omega⟩ : Fin p) 1 = x := Fin.ext (by
          simp [advance,show p-1+1=p by omega,e])
        exact eq ▸ hx
      have := x.isLt
      omega
    · left
      apply build
      intro x hx
      have hx' := x.isLt
      have : x.val ≠ p-1 := fun e => last ((show x = ⟨p-1, by omega⟩ from Fin.ext e) ▸ hx)
      omega
  · have convert (s : Nat) (hs : s ≤ 1) (xs : List Nat) (h : Packing g s (p-1) xs)
        (len : xs.length = t) : Separated (fun x => test x = true) t := by
      have bound (x : Nat) (hx : x ∈ xs) : x < p := by have := (h.2 x hx).2.1; omega
      let os := xs.pmap (fun x (hx : x < p) => (⟨x,hx⟩ : Fin p)) bound
      have mem (y : Fin p) : y ∈ os ↔ y.val ∈ xs := by
        constructor
        · intro hm
          obtain ⟨a,ha,e⟩ := List.mem_pmap.mp hm
          exact (congrArg Fin.val e) ▸ ha
        · intro hm
          exact List.mem_pmap.mpr ⟨y.val,hm,rfl⟩
      refine ⟨os,List.pairwise_pmap _ |>.mpr (h.1.imp (by
        intro a b hab ha hb eq
        exact hab (congrArg Fin.val eq))),by simpa [os] using len,?_⟩
      intro y hy
      have hy' := (mem y).mp hy
      obtain ⟨yl,yu,yg,ys⟩ := h.2 y.val hy'
      refine ⟨(good y).mp yg,?_⟩
      intro hz
      have hz' := (mem _).mp hz
      change (y.val+1)%p ∈ xs at hz'
      by_cases mid : y.val+1 < p
      · rw [Nat.mod_eq_of_lt mid] at hz'
        exact ys hz'
      · have e : y.val+1 = p := by have := y.isLt; omega
        rw [e,Nat.mod_self] at hz'
        have := (h.2 _ hz').1
        omega
    rintro (⟨xs,hh,he⟩|⟨xs,hh,he⟩)
    · exact convert 0 (by decide) xs hh he
    · exact convert 1 (by decide) xs hh he

end PrimitiveCRT.Chord
