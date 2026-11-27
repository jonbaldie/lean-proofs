import LeanProofs.Research.TwoOmissions.Bound

namespace TwoOmissions

private theorem finishAntipodal {m : Nat} {A : Automaton (2*m)} {u v : Q (2*m)}
    (ht : A.t.val = m) (huv : u.val + m = v.val) {k : Nat} (h : Reach A k (pair A.p A.q)) :
    Reach A (k+1+u.val) (pair u v) := by
  have hg : gap u v = A.t := by
    apply Fin.ext
    simp [gap, (show u.val ≤ v.val by omega), ht]
    omega
  have hr := rotatePair (j := u.val) (dupReach A h)
  rwa [rot_zero_to, ← hg, gap_rotate] at hr

theorem lastAntipodal_iff {m : Nat} (hm : 4 ≤ m) {A : Automaton (2*m)}
    {u v : Q (2*m)} (ht : A.t.val = m) (hu : u.val = m-1) (hv : v.val = 2*m-1) :
    (∀ k, Reach A k (pair u v) → 5*m-3 ≤ k) ↔
    (∀ k, Reach A k (pair A.p A.q) → 4*m-3 ≤ k) := by
  constructor
  · intro target k hk
    have h := target _ (finishAntipodal ht (show u.val+m=v.val by omega) hk)
    omega
  · intro collision k hk
    obtain ⟨l, G, hr, hcases⟩ := pairPredecessor (by omega) hk
    rcases hcases with ⟨hlen, hp⟩ | ⟨hlen, hp⟩
    all_goals
      have he : G = pair A.p A.q := beforeDuplicate (fun x => by rw [hp]; omega)
      have := collision l (he ▸ hr)
      omega

private theorem sumsOfFour {m p q x y : Nat}
    (hp : p < 2*m) (hq : q < 2*m) (hx : x < 2*m) (hy : y < 2*m)
    (hpq : p ≠ q) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) (hxy : x ≠ y)
    (h₁ : 4*m-3 ≤ 2+x+p) (h₂ : 4*m-3 ≤ 2+y+q) :
    p+x = 4*m-5 ∧ q+y = 4*m-5 := by omega

/-- Saturating both orientation sums puts every label in the final four positions. -/
theorem topFour {n p q x y : Nat} (hp : p < n) (hq : q < n) (hx : x < n) (hy : y < n)
    (h₁ : p+x = 2*n-5) (h₂ : q+y = 2*n-5) :
    n-4 ≤ p ∧ n-4 ≤ q ∧ n-4 ≤ x ∧ n-4 ≤ y := by omega

/-- Equality determines the target, the duplicate output, the collision cost and both
    oriented preimage sums in the cycle coordinates. -/
theorem rigidity {m : Nat} (hm : 4 ≤ m) (A : Automaton (2*m)) (hc : Complete A)
    (u v : Q (2*m)) (huv : u.val < v.val) (target : ∀ k, Reach A k (pair u v) → 5*m-3 ≤ k) :
    u.val = m-1 ∧ v.val = 2*m-1 ∧ A.t.val = m ∧
    (∀ k, Reach A k (pair A.p A.q) → 4*m-3 ≤ k) ∧
    ∃ x y, A.a x = gap A.p A.q ∧ A.a y = gap A.q A.p ∧
      A.p.val + x.val = 4*m-5 ∧ A.q.val + y.val = 4*m-5 := by
  have hne : u ≠ v := fun h => Nat.ne_of_lt huv (congrArg Fin.val h)
  have forced : ¬ (gap u v ≠ A.t ∨ gap v u ≠ A.t) := by
    intro h
    obtain ⟨k, hk, hr⟩ := ordinary A u v hne h
    have := target k hr
    omega
  have h₁ : gap u v = A.t := Classical.byContradiction (fun h => forced (Or.inl h))
  have h₂ : gap v u = A.t := Classical.byContradiction (fun h => forced (Or.inr h))
  have hsum := gap_sum hne
  rw [h₁, h₂] at hsum
  have ht : A.t.val = m := by omega
  have hd : u.val+m=v.val := by
    have h := congrArg Fin.val h₁
    simp [gap, Nat.le_of_lt huv, ht] at h
    omega
  have sep := separated_of_complete (by omega) A hc ht
  obtain ⟨k, hk, hr⟩ := collisionReach A ht sep
  have hbudget := target _ (finishAntipodal ht hd hr)
  have hlast := v.isLt
  have hu : u.val = m-1 := by omega
  have hv : v.val = 2*m-1 := by omega
  have collision := (lastAntipodal_iff hm ht hu hv).mp target
  obtain ⟨hg, hg', distinct⟩ := collisionGaps A ht sep
  obtain ⟨x, hxp, hxq, hx, rx⟩ := direct_route A A.p A.q A.ne hg
  obtain ⟨y, hyp, hyq, hy, ry⟩ := direct_route A A.q A.p (Ne.symm A.ne) hg'
  have xy : x.val ≠ y.val :=
    fun h => distinct (hx.symm.trans ((congrArg A.a (Fin.ext h)).trans hy))
  exact ⟨hu, hv, ht, collision, x, y, hx, hy,
    sumsOfFour A.p.isLt A.q.isLt x.isLt y.isLt
      (fun h => A.ne (Fin.ext h)) (fun h => hxp (Fin.ext h.symm)) (fun h => hyp (Fin.ext h.symm))
      (fun h => hxq (Fin.ext h.symm)) (fun h => hyq (Fin.ext h.symm)) xy
      (collision _ rx) (collision _ (pair_swap _ _ ▸ ry))⟩

end TwoOmissions
