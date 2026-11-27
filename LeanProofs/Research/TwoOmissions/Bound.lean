import LeanProofs.Research.TwoOmissions.Lower
import LeanProofs.Research.TwoOmissions.Upper
import LeanProofs.Research.TwoOmissions.Cerny
import LeanProofs.Research.TwoOmissions.Complete
import LeanProofs.Research.TwoOmissions.Witness

namespace TwoOmissions

theorem separated_of_complete {m : Nat} (hm : 2 ≤ m) (A : Automaton (2*m))
    (hc : Complete A) (ht : A.t.val = m) :
    ¬ (A.p.val + m = A.q.val ∨ A.q.val + m = A.p.val) := by
  intro hpq
  obtain ⟨z, hp, hq⟩ := thirdState (by omega) A.p A.q
  obtain ⟨k, hk⟩ := hc (pair A.p A.q) ⟨z, fun h => h.elim hp hq⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have prev {u v : Q (2*m)} (huv : u.val + m = v.val) (hr : Reach A k (pair u v)) :
        ∃ l < k, Reach A l (pair A.p A.q) := by
      obtain ⟨l, G, hG, hcases⟩ := pairPredecessor (by omega) hr
      rcases hcases with ⟨hl, hpost⟩ | ⟨hl, hpost⟩
      all_goals
        have eqn : G = pair A.p A.q := beforeDuplicate (fun x => by rw [hpost]; omega)
        exact ⟨l, by omega, eqn ▸ hG⟩
    obtain ⟨l, hlt, hr⟩ : ∃ l < k, Reach A l (pair A.p A.q) := by
      rcases hpq with h | h
      · exact prev h hk
      · have he : pair A.p A.q = pair A.q A.p := funext fun _ => propext Or.comm
        exact prev h (he ▸ hk)
    exact ih l hlt hr

/-- Worst-case shortest length for a target omitting precisely two states, for n ≥ 3. -/
def threshold (n : Nat) := if n % 2 = 0 then max (2*n) (5*(n/2)-3) else 2*n

theorem normalizedUpper {n : Nat} (hn : 3 ≤ n) (A : Automaton n) (hc : Complete A)
    (x y : Q n) (hne : x ≠ y) : ∃ k ≤ threshold n, Reach A k (pair x y) := by
  by_cases hp : n%2 = 0
  · generalize he : n/2 = m at *
    have en : n = 2*m := by omega
    subst n
    obtain ⟨k, hb, hr⟩ := evenUpperMax (by omega) A (separated_of_complete (by omega) A hc) x y hne
    exact ⟨k, by simp [threshold, hp]; omega, hr⟩
  · generalize he : n/2 = m at *
    have en : n = 2*m+1 := by omega
    subst n
    simpa [threshold, hp] using oddUpper A x y hne

theorem normalizedAttainment {n : Nat} (hn : 3 ≤ n) :
    ∃ (A : Automaton n) (x y : Q n), Complete A ∧ x ≠ y ∧
      Reach A (threshold n) (pair x y) ∧
      ∀ k, Reach A k (pair x y) → threshold n ≤ k := by
  suffices w : ∃ (A : Automaton n) (x y : Q n), Complete A ∧ x ≠ y ∧
      ∀ k, Reach A k (pair x y) → threshold n ≤ k by
    obtain ⟨A, x, y, hc, hxy, hmin⟩ := w
    obtain ⟨k, hk, hr⟩ := normalizedUpper hn A hc x y hxy
    exact ⟨A, x, y, hc, hxy, Nat.le_antisymm hk (hmin k hr) ▸ hr, hmin⟩
  by_cases he : n % 2 = 0 ∧ 8 ≤ n
  · generalize eqn : n / 2 = m at *
    have en : n = 2*m := by omega
    subst n
    have hm : 4 ≤ m := by omega
    let u : Q (2*m) := ⟨m-1, by omega⟩
    let v : Q (2*m) := ⟨2*m-1, by omega⟩
    have huv : u ≠ v := by
      intro h
      have e : m-1 = 2*m-1 := congrArg Fin.val h
      omega
    refine ⟨witness m hm, u, v, complete_of_unitEdge (witnessUnitEdge m hm), huv, ?_⟩
    intro k hr
    have h := lower_bound hm _ rfl rfl rfl (witness_one_preimage hm)
      (witness_last_preimage hm) (show u.val = m-1 from rfl) (show v.val = 2*m-1 from rfl) hr
    simp [threshold, he.1]
    omega
  · obtain ⟨x, y, hxy, hl⟩ := cernyLower hn
    refine ⟨cerny (by omega), x, y, complete_of_unitEdge (cernyUnitEdge _), hxy, ?_⟩
    intro k hk
    have h := hl k hk
    unfold threshold
    split <;> omega

end TwoOmissions
