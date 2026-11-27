import LeanProofs.Research.TwoOmissions.Basic

namespace TwoOmissions

/-- The last occurrence of the singular letter and its trailing rotations. -/
private theorem lastA {A : Automaton n} {H : Q n → Prop} (h : Reach A k H)
    (nonempty : ∃ x, H x) :
    ∃ l j G, Reach A l G ∧ k = l+1+j ∧
      ∀ x, H (rot x j) ↔ stepA A G x := by
  induction h with
  | start => obtain ⟨_, hx⟩ := nonempty; exact False.elim hx
  | @a l G h _ =>
    exact ⟨l, 0, G, h, rfl, fun x => by rw [rot_zero]⟩
  | @b l G h ih =>
    obtain ⟨y, hy⟩ := nonempty
    obtain ⟨x, rfl⟩ := rot_surj y 1
    obtain ⟨s, j, F, hs, hl, hf⟩ := ih ⟨x, (stepB_rot G x).mp hy⟩
    refine ⟨s, j+1, F, hs, by omega, fun z => ?_⟩
    rw [← rot_add, stepB_rot, hf]

theorem initialCost {A : Automaton n} {H : Q n → Prop} (h : Reach A k H)
    (nonempty : ∃ x, H x) (low : ∀ x, H x → b ≤ x.val) : b+1 ≤ k := by
  obtain ⟨l, j, G, _, hk, hG⟩ := lastA h nonempty
  have hlow := low _ ((hG (zero A)).mpr (stepA_zero A G))
  have hj : (rot (zero A) j).val = j % n := by simp [rot, zero]
  have := Nat.mod_le j n
  omega

/-- The final block of rotations starts with hole zero. Either endpoint of
the target pair can therefore be its translated image. -/
theorem pairPredecessor {A : Automaton n} {u v : Q n}
    (huv : u.val < v.val) (h : Reach A k (pair u v)) :
    ∃ l G, Reach A l G ∧
      ((l+1+u.val ≤ k ∧ ∀ x, stepA A G x ↔ x.val = 0 ∨ x.val = v.val-u.val) ∨
       (l+1+v.val ≤ k ∧ ∀ x, stepA A G x ↔ x.val = 0 ∨ x.val = n-v.val+u.val)) := by
  obtain ⟨l, j, G, hl, hk, hG⟩ := lastA h ⟨u, Or.inl rfl⟩
  rcases (hG (zero A)).mpr (stepA_zero A G) with hu | hv
  all_goals
    have hj : (rot (zero A) j).val = j % n := by simp [rot, zero]
    have hjle := Nat.mod_le j n
    have hult := u.isLt
    have hvlt := v.isLt
    refine ⟨l, G, hl, ?_⟩
  · have hj' : j % n = u.val := hj.symm.trans (congrArg Fin.val hu)
    left
    refine ⟨by omega, fun x => ?_⟩
    rw [← hG]
    change (rot x j = u ∨ rot x j = v) ↔ _
    have hr : (rot x j).val = (x.val + j%n) % n :=
      (Nat.add_mod_mod _ _ _).symm
    simp only [Fin.ext_iff, hr, hj']
    have hx := x.isLt
    by_cases hs : x.val + u.val < n
    · rw [Nat.mod_eq_of_lt hs]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hj' : j % n = v.val := hj.symm.trans (congrArg Fin.val hv)
    right
    refine ⟨by omega, fun x => ?_⟩
    rw [← hG]
    change (rot x j = u ∨ rot x j = v) ↔ _
    have hr : (rot x j).val = (x.val + j%n) % n :=
      (Nat.add_mod_mod _ _ _).symm
    simp only [Fin.ext_iff, hr, hj']
    have hx := x.isLt
    by_cases hs : x.val + v.val < n
    · rw [Nat.mod_eq_of_lt hs]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem ordinaryMissing {A : Automaton n} {G : Q n → Prop} {x : Q n}
    (hx : G x) (ht : A.a x ≠ A.t) : stepA A G (A.a x) := by
  intro z hz
  exact (uniqueInput ht hz) ▸ hx

theorem beforeDuplicate {A : Automaton n} {G : Q n → Prop}
    (post : ∀ x, stepA A G x ↔ x.val = 0 ∨ x.val = A.t.val) :
    G = pair A.p A.q := by
  funext x
  apply propext
  constructor
  · intro hx
    by_cases ht : A.a x = A.t
    · exact (A.dup x).mp ht
    · rcases (post _).mp (ordinaryMissing hx ht) with hz | he
      · exact False.elim (A.miss x hz)
      · exact False.elim (ht (Fin.ext he))
  · intro h
    have ht := (post A.t).mpr (Or.inr rfl)
    exact ht x ((A.dup x).mpr h)

private theorem beforeOrdinary {A : Automaton n} {G : Q n → Prop}
    (h : Reach A l G) (w : Q n) (hw : A.a w ≠ A.t)
    (post : ∀ x, stepA A G x ↔ x.val = 0 ∨ x.val = (A.a w).val)
    (hp : w.val ≤ A.p.val) (hq : w.val ≤ A.q.val) : w.val+1 ≤ l := by
  have hgw := (post (A.a w)).mpr (Or.inr rfl)
  apply initialCost h ⟨w, hgw w rfl⟩
  intro x hx
  by_cases ht : A.a x = A.t
  · rcases (A.dup x).mp ht with rfl | rfl <;> assumption
  · rcases (post _).mp (ordinaryMissing hx ht) with hz | he
    · exact False.elim (A.miss x hz)
    · have heq := uniqueInput hw (Fin.ext he)
      simp [heq]

/-- Every word reaching the last antipodal pair has length at least
`5*m-3` when the last four input states realize the indicated fibers. -/
theorem lower_bound {m : Nat} (hm : 4 ≤ m) (A : Automaton (2*m))
    (hp : A.p.val = 2*m-2) (hq : A.q.val = 2*m-1) (ht : A.t.val = m)
    (hx : ∀ x : Q (2*m), x.val = 2*m-3 → (A.a x).val = 1)
    (hy : ∀ x : Q (2*m), x.val = 2*m-4 → (A.a x).val = 2*m-1)
    {u v : Q (2*m)} (hu : u.val = m-1) (hv : v.val = 2*m-1)
    {k : Nat} (h : Reach A k (pair u v)) : 5*m-3 ≤ k := by
  obtain ⟨l, G, hl, post⟩ := pairPredecessor (by omega) h
  have mid : l+1+(m-1) ≤ k ∧ G = pair A.p A.q := by
    rcases post with ⟨hlen, hpost⟩ | ⟨hlen, hpost⟩
    all_goals
      refine ⟨by omega, beforeDuplicate (fun x => ?_)⟩
      rw [hpost]
      omega
  rw [mid.2] at hl
  obtain ⟨s, F, hs, pre⟩ := pairPredecessor (by omega) hl
  rcases pre with ⟨hlen, hpost⟩ | ⟨hlen, hpost⟩
  · let w : Q (2*m) := ⟨2*m-3, by omega⟩
    have hw := hx w rfl
    have hvw : w.val = 2*m-3 := rfl
    have ht' : A.a w ≠ A.t := fun he => by have := congrArg Fin.val he; omega
    have := beforeOrdinary hs w ht' (fun z => by rw [hpost]; omega) (by omega) (by omega)
    omega
  · let w : Q (2*m) := ⟨2*m-4, by omega⟩
    have hw := hy w rfl
    have hvw : w.val = 2*m-4 := rfl
    have ht' : A.a w ≠ A.t := fun he => by have := congrArg Fin.val he; omega
    have := beforeOrdinary hs w ht' (fun z => by rw [hpost]; omega) (by omega) (by omega)
    omega

end TwoOmissions
