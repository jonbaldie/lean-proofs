import LeanProofs.Research.TwoOmissions.Basic

namespace TwoOmissions

variable {n : Nat}

def gap (x y : Q n) : Q n :=
  if h : x.val ≤ y.val then ⟨y.val - x.val, by omega⟩
  else ⟨n - x.val + y.val, by omega⟩

private theorem gap_pos {x y : Q n} (hne : x ≠ y) : (gap x y).val ≠ 0 := by
  have h : x.val ≠ y.val := fun he => hne (Fin.ext he)
  unfold gap
  split <;> simp only <;> omega

theorem gap_sum {x y : Q n} (hne : x ≠ y) :
    (gap x y).val + (gap y x).val = n := by
  have h : x.val ≠ y.val := fun he => hne (Fin.ext he)
  unfold gap
  split <;> split <;> simp only <;> omega

theorem gap_rotate (x y : Q n) : rot (gap x y) x.val = y := by
  apply Fin.ext
  change ((gap x y).val + x.val) % n = y.val
  unfold gap
  split <;> simp only
  · rw [show y.val - x.val + x.val = y.val by omega, Nat.mod_eq_of_lt y.isLt]
  · rw [show n - x.val + y.val + x.val = y.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

theorem rot_zero_to (A : Automaton n) (x : Q n) : rot (zero A) x.val = x := by
  apply Fin.ext
  change (0 + x.val) % n = x.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt x.isLt]

theorem pair_swap (x y : Q n) : pair y x = pair x y := by
  funext z
  exact propext Or.comm

/-- The ordinary route uses the unique preimage of the oriented distance between the holes. -/
theorem direct_route (A : Automaton n) (x y : Q n) (hne : x ≠ y)
    (h : gap x y ≠ A.t) :
    ∃ s, s ≠ A.p ∧ s ≠ A.q ∧ A.a s = gap x y ∧
      Reach A (2 + s.val + x.val) (pair x y) := by
  obtain ⟨s, hs, _⟩ := A.single _ (gap_pos hne) h
  have ht : A.a s ≠ A.t := fun he => h (hs.symm.trans he)
  have hp : s ≠ A.p := fun he => ht ((A.dup s).2 (Or.inl he))
  have hq : s ≠ A.q := fun he => ht ((A.dup s).2 (Or.inr he))
  refine ⟨s, hp, hq, hs, ?_⟩
  have hr := rotatePair (j := x.val) (pairReach A s hp hq)
  rwa [rot_zero_to, hs, gap_rotate] at hr

/-- If one orientation has a simple preimage, two uses of the singular letter suffice. -/
theorem ordinary (A : Automaton n) (x y : Q n) (hne : x ≠ y)
    (h : gap x y ≠ A.t ∨ gap y x ≠ A.t) :
    ∃ k ≤ 2 * n, Reach A k (pair x y) := by
  rcases h with h | h
  · obtain ⟨s, _, _, _, hr⟩ := direct_route A x y hne h
    exact ⟨_, by have := s.isLt; have := x.isLt; omega, hr⟩
  · obtain ⟨s, _, _, _, hr⟩ := direct_route A y x (Ne.symm hne) h
    exact ⟨_, by have := s.isLt; have := y.isLt; omega, pair_swap x y ▸ hr⟩

/-- Every two-hole target on an odd cycle can be reached within twice the cycle length. -/
theorem oddUpper {m : Nat} (A : Automaton (2 * m + 1)) (x y : Q (2 * m + 1))
    (hne : x ≠ y) : ∃ k ≤ 2 * (2 * m + 1), Reach A k (pair x y) := by
  apply ordinary A x y hne
  have hs := gap_sum hne
  by_cases h : gap x y = A.t
  · right
    intro he
    rw [h, he] at hs
    omega
  · exact Or.inl h

/-- The two orientations of the collision pair use four distinct state labels.
    At least one orientation saves five turns from the sum of two full cycles. -/
private theorem collision_budget (m p q s r : Nat)
    (hp : p < 2*m) (hq : q < 2*m) (hs : s < 2*m) (hr : r < 2*m)
    (hpq : p ≠ q) (hps : p ≠ s) (hpr : p ≠ r) (hqs : q ≠ s) (hqr : q ≠ r)
    (hsr : s ≠ r) : 2 + s + p ≤ 4*m-3 ∨ 2 + r + q ≤ 4*m-3 := by
  omega

theorem collisionGaps {m : Nat} (A : Automaton (2*m))
    (ht : A.t.val = m)
    (separated : ¬ (A.p.val + m = A.q.val ∨ A.q.val + m = A.p.val)) :
    gap A.p A.q ≠ A.t ∧ gap A.q A.p ≠ A.t ∧ gap A.p A.q ≠ gap A.q A.p := by
  have sum := gap_sum A.ne
  have hd : (gap A.p A.q).val ≠ m := by
    unfold gap
    split <;> simp only <;> omega
  have he : (gap A.q A.p).val ≠ m := by omega
  exact ⟨fun h => hd ((congrArg Fin.val h).trans ht), fun h => he ((congrArg Fin.val h).trans ht),
    fun h => by have := congrArg Fin.val h; omega⟩

theorem collisionReach {m : Nat} (A : Automaton (2*m))
    (ht : A.t.val = m)
    (separated : ¬ (A.p.val + m = A.q.val ∨ A.q.val + m = A.p.val)) :
    ∃ k ≤ 4*m-3, Reach A k (pair A.p A.q) := by
  obtain ⟨hd, he, hdiff⟩ := collisionGaps A ht separated
  obtain ⟨s, hsp, hsq, hsg, hs⟩ :=
    direct_route A A.p A.q A.ne hd
  obtain ⟨r, hrp, hrq, hrg, hr⟩ :=
    direct_route A A.q A.p (Ne.symm A.ne) he
  have hsr : s.val ≠ r.val := by
    intro h
    exact hdiff (hsg.symm.trans ((congrArg A.a (Fin.ext h)).trans hrg))
  rcases collision_budget m _ _ _ _ A.p.isLt A.q.isLt s.isLt r.isLt
      (fun h => A.ne (Fin.ext h)) (fun h => hsp (Fin.ext h.symm))
      (fun h => hrp (Fin.ext h.symm)) (fun h => hsq (Fin.ext h.symm))
      (fun h => hrq (Fin.ext h.symm)) hsr with h | h
  · exact ⟨_, h, hs⟩
  · exact ⟨_, h, pair_swap A.p A.q ▸ hr⟩

private theorem evenOrdered {m : Nat} (hm : 2 ≤ m) (A : Automaton (2*m))
    (separated : A.t.val = m → ¬ (A.p.val + m = A.q.val ∨ A.q.val + m = A.p.val))
    (x y : Q (2*m)) (hxy : x.val < y.val) :
    ∃ k ≤ max (4*m) (5*m-3), Reach A k (pair x y) := by
  have hne : x ≠ y := fun h => (Nat.ne_of_lt hxy) (congrArg Fin.val h)
  by_cases direct : gap x y ≠ A.t ∨ gap y x ≠ A.t
  · obtain ⟨k, hk, hr⟩ := ordinary A x y hne direct
    exact ⟨k, by omega, hr⟩
  · have h₁ : gap x y = A.t := Classical.byContradiction (fun h => direct (Or.inl h))
    have h₂ : gap y x = A.t := Classical.byContradiction (fun h => direct (Or.inr h))
    have sum := gap_sum hne
    rw [h₁, h₂] at sum
    have ht : A.t.val = m := by omega
    have gval : (gap x y).val = y.val - x.val := by simp [gap, Nat.le_of_lt hxy]
    have hd := congrArg Fin.val h₁
    have hx : x.val < m := by have := y.isLt; omega
    obtain ⟨k, hk, hr⟩ := collisionReach A ht (separated ht)
    have hfinal := rotatePair (j := x.val) (dupReach A hr)
    rw [rot_zero_to, ← h₁, gap_rotate] at hfinal
    exact ⟨_, by omega, hfinal⟩

/-- The ordinary route and the antipodal route have different length budgets. -/
theorem evenUpperMax {m : Nat} (hm : 2 ≤ m) (A : Automaton (2*m))
    (separated : A.t.val = m → ¬ (A.p.val + m = A.q.val ∨ A.q.val + m = A.p.val))
    (x y : Q (2*m)) (hne : x ≠ y) : ∃ k ≤ max (4*m) (5*m-3), Reach A k (pair x y) := by
  have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
  by_cases h : x.val < y.val
  · exact evenOrdered hm A separated x y h
  · obtain ⟨k, hk, hr⟩ := evenOrdered hm A separated y x (by omega)
    exact ⟨k, hk, pair_swap x y ▸ hr⟩

theorem evenUpper {m : Nat} (hm : 3 ≤ m) (A : Automaton (2*m))
    (separated : A.t.val = m → ¬ (A.p.val + m = A.q.val ∨ A.q.val + m = A.p.val))
    (x y : Q (2*m)) (hne : x ≠ y) : ∃ k ≤ 5*m-3, Reach A k (pair x y) := by
  obtain ⟨k, hk, hr⟩ := evenUpperMax (by omega) A separated x y hne
  exact ⟨k, by omega, hr⟩

end TwoOmissions
