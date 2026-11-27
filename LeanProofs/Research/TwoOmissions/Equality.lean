import LeanProofs.Research.TwoOmissions.Collision
import LeanProofs.Research.TwoOmissions.Rigidity
import LeanProofs.Research.TwoOmissions.Shortcut

namespace TwoOmissions

/-- The two local obstructions to equality. These differences use ordinary integer
order on the cycle labels. -/
def ShortcutAt {m : Nat} (hm : 4 ≤ m) (A : Automaton (2*m)) (r s : Q (2*m)) :=
  (s.val+2 ≤ r.val ∧ (A.a (zero A)).val = r.val-s.val) ∨
  (s.val+3 = r.val ∧ (A.a ⟨1, by omega⟩).val = 3)

private theorem collisionEquality {m : Nat} (hm : 4 ≤ m) (A : Automaton (2*m))
    (hc : Complete A) (ht : A.t.val = m) (x y : Q (2*m))
    (hx : A.a x = gap A.p A.q) (hy : A.a y = gap A.q A.p)
    (hsx : A.p.val+x.val = 4*m-5) (hsy : A.q.val+y.val = 4*m-5) :
    (∀ k, Reach A k (pair A.p A.q) → 4*m-3 ≤ k) ↔
      ∀ r, (r = x ∨ r = y) → ∀ s, (s = A.p ∨ s = A.q) → ¬ ShortcutAt hm A r s := by
  obtain ⟨hg,hh,_⟩ := collisionGaps A ht (separated_of_complete (by omega) A hc ht)
  have hxt : A.a x ≠ A.t := fun h => hg (hx.symm.trans h)
  have hyt : A.a y ≠ A.t := fun h => hh (hy.symm.trans h)
  have hshort := collisionShortcuts hm A x y hx hy hxt hyt hsx hsy
  have scale : 2*(2*m) = 4*m := by omega
  obtain ⟨hp,hq,hxl,hyl⟩ := topFour A.p.isLt A.q.isLt x.isLt y.isLt
    (scale.symm ▸ hsx) (scale.symm ▸ hsy)
  have localIff (r : Q (2*m)) (hr : r = x ∨ r = y) (s : Q (2*m)) (hs : s = A.p ∨ s = A.q) :
      (∃ k ≤ r.val, Reach A k (pair r s)) ↔ ShortcutAt hm A r s := by
    have hr' : A.a r ≠ A.t := hr.elim (fun h => h ▸ hxt) (fun h => h ▸ hyt)
    have hne : r ≠ s := fun h => hr' ((A.dup _).mpr (h ▸ hs))
    exact earlyPair_iff hm A hp hq r s
      (by rcases hr with rfl | rfl <;> omega) (by rcases hs with rfl | rfl <;> omega) hne
  constructor
  · intro hmin r hr s hs short
    have pre : EarlyPredecessor A r := ⟨s, hs, (localIff _ hr _ hs).mpr short⟩
    have early : EarlyPredecessor A x ∨ EarlyPredecessor A y :=
      hr.elim (fun h => .inl (h ▸ pre)) (fun h => .inr (h ▸ pre))
    obtain ⟨k, hk, reach⟩ := hshort.mpr early
    exact Nat.not_lt_of_ge (hmin k reach) hk
  · intro noshort k reach
    apply Nat.le_of_not_gt
    intro hk
    have bad (r : Q (2*m)) (hr : r = x ∨ r = y) (h : EarlyPredecessor A r) : False := by
      obtain ⟨s, hs, pre⟩ := h
      exact noshort r hr s hs ((localIff r hr s hs).mp pre)
    exact (hshort.mp ⟨k,hk,reach⟩).elim (bad _ (.inl rfl)) (bad _ (.inr rfl))

/-- In cycle coordinates, a finite test on the singular letter classifies every
automaton and sorted omitted pair attaining the even-order maximum, for n ≥ 8. -/
theorem extremalPair_iff {m : Nat} (hm : 4 ≤ m) (A : Automaton (2*m)) (hc : Complete A)
    (u v : Q (2*m)) (huv : u.val < v.val) :
    (Reach A (5*m-3) (pair u v) ∧ ∀ k, Reach A k (pair u v) → 5*m-3 ≤ k) ↔
      u.val = m-1 ∧ v.val = 2*m-1 ∧ A.t.val = m ∧
      ∃ x y, A.a x = gap A.p A.q ∧ A.a y = gap A.q A.p ∧
        A.p.val+x.val = 4*m-5 ∧ A.q.val+y.val = 4*m-5 ∧
        ∀ r, (r = x ∨ r = y) → ∀ s, (s = A.p ∨ s = A.q) → ¬ ShortcutAt hm A r s := by
  constructor
  · rintro ⟨_, hmin⟩
    obtain ⟨hu,hv,ht,hcol,x,y,hx,hy,hsx,hsy⟩ := rigidity hm A hc u v huv hmin
    exact ⟨hu,hv,ht,x,y,hx,hy,hsx,hsy,(collisionEquality hm A hc ht x y hx hy hsx hsy).mp hcol⟩
  · rintro ⟨hu,hv,ht,x,y,hx,hy,hsx,hsy,hlocal⟩
    have hmin := (lastAntipodal_iff hm ht hu hv).mpr
      ((collisionEquality hm A hc ht x y hx hy hsx hsy).mpr hlocal)
    have hne : u ≠ v := fun e => Nat.ne_of_lt huv (congrArg Fin.val e)
    obtain ⟨k,hk,hr⟩ := evenUpper (by omega) A (separated_of_complete (by omega) A hc) u v hne
    exact ⟨Nat.le_antisymm hk (hmin k hr) ▸ hr, hmin⟩

end TwoOmissions
