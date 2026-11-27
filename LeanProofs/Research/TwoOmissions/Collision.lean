import LeanProofs.Research.TwoOmissions.Lower
import LeanProofs.Research.TwoOmissions.Upper

namespace TwoOmissions

private theorem ordinaryForm {A : Automaton n} {H : Q n → Prop} (r : Q n)
    (ht : A.a r ≠ A.t) :
    stepA A H = pair (zero A) (A.a r) ↔
      H = one r ∨ H = pair r A.p ∨ H = pair r A.q := by
  have hrp : r ≠ A.p := fun h => ht (h ▸ pImage A)
  have hrq : r ≠ A.q := fun h => ht (h ▸ qImage A)
  have shape : stepA A H = pair (zero A) (A.a r) ↔
      H r ∧ (∀ z, H z → z = r ∨ z = A.p ∨ z = A.q) ∧ ¬(H A.p ∧ H A.q) := by
    constructor
    · intro post
      have hr : stepA A H (A.a r) := by rw [post]; exact Or.inr rfl
      refine ⟨hr r rfl, ?_, ?_⟩
      · intro z hz
        by_cases hd : A.a z = A.t
        · exact Or.inr ((A.dup _).mp hd)
        · have hm := ordinaryMissing hz hd
          rw [post] at hm
          rcases hm with h | h
          · exact (A.miss _ (congrArg Fin.val h)).elim
          · exact Or.inl (uniqueInput ht h)
      · intro ⟨hp, hq⟩
        have hm : stepA A H A.t := fun z hz => ((A.dup _).mp hz).elim
          (fun h => h ▸ hp) (fun h => h ▸ hq)
        rw [post] at hm
        rcases hm with h | h
        · exact A.miss A.p (congrArg Fin.val ((pImage A).trans h))
        · exact ht h.symm
    · rintro ⟨hr, hs, hdup⟩
      funext y
      apply propext
      constructor
      · intro hy
        by_cases hz : y.val = 0
        · exact .inl (Fin.ext hz)
        · by_cases hd : y = A.t
          · subst y
            exact (hdup ⟨hy _ (pImage _), hy _ (qImage _)⟩).elim
          · obtain ⟨z, hzy, _⟩ := A.single y hz hd
            rcases hs z (hy z hzy) with rfl | hd'
            · exact .inr hzy.symm
            · exact (hd (hzy.symm.trans ((A.dup z).mpr hd'))).elim
      · rintro (rfl | rfl)
        · exact stepA_zero _ _
        · exact ordinaryMissing hr ht
  rw [shape]
  classical
  constructor
  · rintro ⟨hr, hsub, hdup⟩
    by_cases hp : H A.p
    · right; left
      have hq : ¬ H A.q := fun h => hdup ⟨hp, h⟩
      funext z
      specialize hsub z
      simp only [pair]
      apply propext
      grind
    · by_cases hq : H A.q
      · right; right
        funext z
        specialize hsub z
        simp only [pair]
        apply propext
        grind
      · left
        funext z
        specialize hsub z
        simp only [one]
        apply propext
        grind
  · have hpq := A.ne
    rintro (rfl | rfl | rfl) <;> simp only [one, pair] <;> grind

/-- The final singular letter starts one of the two orientations of the target pair. -/
private theorem pairOrientation {A : Automaton n} {u v : Q n} (hne : u ≠ v)
    {k} (hr : Reach A k (pair u v)) :
    ∃ l H, Reach A l H ∧
      ((l+1+u.val ≤ k ∧ stepA A H = pair (zero A) (gap u v)) ∨
       (l+1+v.val ≤ k ∧ stepA A H = pair (zero A) (gap v u))) := by
  have sorted {u v : Q n} (h : u.val < v.val) (hR : Reach A k (pair u v)) :
      ∃ l H, Reach A l H ∧
        ((l+1+u.val ≤ k ∧ stepA A H = pair (zero A) (gap u v)) ∨
         (l+1+v.val ≤ k ∧ stepA A H = pair (zero A) (gap v u))) := by
    obtain ⟨l,H,hl, hc⟩ := pairPredecessor h hR
    refine ⟨l,H,hl, ?_⟩
    rcases hc with ⟨hb,he⟩ | ⟨hb,he⟩
    · left
      refine ⟨hb, funext fun z => propext ?_⟩
      simpa [pair, zero, gap, Nat.le_of_lt h, Fin.ext_iff] using he z
    · right
      refine ⟨hb, funext fun z => propext ?_⟩
      simpa [pair, zero, gap, Nat.not_le_of_lt h, Fin.ext_iff] using he z
  by_cases h : u.val < v.val
  · exact sorted h hr
  · have hn : u.val ≠ v.val := fun e => hne (Fin.ext e)
    obtain ⟨l,H,hl,hs⟩ := sorted (show v.val < u.val by omega) (pair_swap _ _ ▸ hr)
    exact ⟨l,H,hl,hs.elim Or.inr Or.inl⟩

def EarlyPredecessor (A : Automaton n) (r : Q n) :=
  ∃ s, (s = A.p ∨ s = A.q) ∧ ∃ k ≤ r.val, Reach A k (pair r s)

/-- Once both direct routes have saturated their budgets, a shorter word exists
exactly when it reaches one of four predecessor pairs early. -/
theorem collisionShortcuts {m : Nat} (hm : 4 ≤ m) (A : Automaton (2*m))
    (x y : Q (2*m)) (hx : A.a x = gap A.p A.q) (hy : A.a y = gap A.q A.p)
    (hxt : A.a x ≠ A.t) (hyt : A.a y ≠ A.t)
    (hsx : A.p.val+x.val = 4*m-5) (hsy : A.q.val+y.val = 4*m-5) :
    (∃ k < 4*m-3, Reach A k (pair A.p A.q)) ↔ EarlyPredecessor A x ∨ EarlyPredecessor A y := by
  constructor
  · rintro ⟨k,hk,hr⟩
    obtain ⟨l,H,hl,ho⟩ := pairOrientation A.ne hr
    have early {r : Q (2*m)} (ht : A.a r ≠ A.t) (hlen : l ≤ r.val)
        (he : stepA A H = pair (zero A) (A.a r)) : EarlyPredecessor A r := by
      rcases (ordinaryForm r ht).1 he with he | he | he
      · subst H
        have := initialCost hl ⟨r, rfl⟩ (fun z (h : z = r) => Nat.le_of_eq (congrArg Fin.val h.symm))
        omega
      · exact ⟨A.p, Or.inl rfl, l, hlen, he ▸ hl⟩
      · exact ⟨A.q, Or.inr rfl, l, hlen, he ▸ hl⟩
    rcases ho with ⟨hb,he⟩ | ⟨hb,he⟩
    · exact Or.inl (early hxt (by omega) (hx ▸ he))
    · exact Or.inr (early hyt (by omega) (hy ▸ he))
  · have route {r u v : Q (2*m)} (hE : EarlyPredecessor A r) (ht : A.a r ≠ A.t)
        (hi : A.a r = gap u v) (hs : u.val+r.val = 4*m-5) :
        ∃ k < 4*m-3, Reach A k (pair u v) := by
      obtain ⟨s,hs',k,hk,hr⟩ := hE
      have he : stepA A (pair r s) = pair (zero A) (A.a r) := (ordinaryForm r ht).mpr
        (hs'.elim (fun h => .inr (.inl (h ▸ rfl))) (fun h => .inr (.inr (h ▸ rfl))))
      have hr' := Reach.a hr
      rw [he, hi] at hr'
      have h := rotatePair (j := u.val) hr'
      rw [rot_zero_to, gap_rotate] at h
      exact ⟨_, by omega, h⟩
    rintro (h | h)
    · exact route h hxt hx hsx
    · obtain ⟨k,hk,hr⟩ := route h hyt hy hsy
      exact ⟨k,hk,pair_swap _ _ ▸ hr⟩

end TwoOmissions
