import LeanProofs.Research.ButterflyRewiring.Chambers
import LeanProofs.Research.ButterflyRewiring.Medians
import LeanProofs.Research.ButterflyRewiring.Walls
import LeanProofs.Research.ButterflyRewiring.Lifting
import LeanProofs.Research.ButterflyRewiring.Sharp
import LeanProofs.Research.ButterflyRewiring.ComponentLifting
import LeanProofs.Research.ButterflyRewiring.Isomorphism
import LeanProofs.Research.ButterflyRewiring.Support

namespace ButterflyRewiring

def leastGap (gap : Triple → Nat) (d e : Nat) :=
  (((occupied d e).map gap).min?).getD 0

def lowerGap := leastGap (fun t => t.b - t.a)
def upperGap := leastGap (fun t => t.c - t.b)

private theorem occupied_iff {d e} : occupied d e ≠ [] ↔ ∃ t, Spectral d e t := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨t,(mem_occupied.mp ht).1⟩
  · rintro ⟨t,ht⟩ empty
    obtain ⟨s,ss,p,rfl⟩ := sorted_rep t
    have hm := mem_occupied.mpr ⟨(p.spectral_iff s).mp ht,ss⟩
    simp [empty] at hm

private theorem leastGap_iff {d e q} (gap : Triple → Nat) (h : occupied d e ≠ []) :
    2*leastGap gap d e ≤ q ↔ ∃ t, Spectral d e t ∧ Sorted t ∧ 2*gap t ≤ q := by
  unfold leastGap
  cases hh : ((occupied d e).map gap).min? with
  | none => simp_all
  | some n =>
    obtain ⟨hn,hle⟩ := List.min?_eq_some_iff.mp hh
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hn
    constructor
    · intro bound
      exact ⟨s,(mem_occupied.mp hs).1,(mem_occupied.mp hs).2,bound⟩
    · rintro ⟨t,ht,st,small⟩
      have hn := hle _ (List.mem_map.mpr ⟨t,mem_occupied.mpr ⟨ht,st⟩,rfl⟩)
      simpa using Nat.le_trans (Nat.mul_le_mul_left 2 hn) small

/-- Exact cutoff in the ordered matching-multiplicity space. -/
theorem ordered_cutoff {d e q} (hn : ∃ t, Spectral d e t) :
    QuotConnected d e q ↔ 2 * max (medianGap d e) (max (lowerGap d e) (upperGap d e)) ≤ q := by
  have h := occupied_iff.mpr hn
  have lo := leastGap_iff (q := q) (fun t => t.b-t.a) h
  have hi := leastGap_iff (q := q) (fun t => t.c-t.b) h
  change 2*lowerGap d e ≤ q ↔ _ at lo
  change 2*upperGap d e ≤ q ↔ _ at hi
  constructor
  · intro hc
    have := medianGap_le_of_connected hc
    have := lo.mpr (lower_wall hc hn)
    have := hi.mpr (upper_wall hc hn)
    omega
  · intro bound
    exact connected_of_chambers (sorted_path_of_gap (by omega)) (lo.mp (by omega)) (hi.mp (by omega))

/-- S is the common left degree and B is the number of butterflies. -/
def cutoff (S B : Nat) :=
  let e := B + S
  if S = 0 ∨ occupied S e = [] then 0
  else 2 * max 1 (max (medianGap S e) (max (lowerGap S e) (upperGap S e)))

theorem exact_cutoff (S B q : Nat) : SwapConnected S B q ↔ cutoff S B ≤ q := by
  rw [swapConnected_iff]
  unfold cutoff
  dsimp only
  split
  next trivialCase =>
    constructor
    · intro _; omega
    · intro _
      rcases trivialCase with rfl | empty
      · exact connected_zero _ _
      · intro u v hu
        exact False.elim ((occupied_iff.mpr ⟨_,spectral_of_fiber hu⟩) empty)
  next nontrivial =>
    have hd : 0 < S := by omega
    have hn := occupied_iff.mp (fun eq => nontrivial (Or.inr eq))
    have ho := ordered_cutoff (q := q) hn
    constructor
    · intro hc
      obtain ⟨t,ht⟩ := hn
      have := two_le_of_connected ht hd hc
      have := ho.mp (connected_quotient hc)
      omega
    · intro bound
      exact connected_of_quotient (by omega) (ho.mpr (by omega))

theorem dyadic_butterfly_energy (k : Nat) : 18*4^k - 6*2^k + 6*2^k = 18*4^k := by
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 4) k
  omega

theorem dyadic_cutoff_value (k : Nat) :
    cutoff (6*2^k) (18*4^k - 6*2^k) = 4*2^k := by
  let m := 2^k
  have pos : 0 < m := Nat.pow_pos (by decide)
  have hl := (dyadic_sorted_iff k ⟨m,m,4*m⟩).mpr (.inl rfl)
  have hu := (dyadic_sorted_iff k ⟨0,3*m,3*m⟩).mpr (.inr rfl)
  have occ := occupied_iff.mpr ⟨_,hl.2⟩
  have lower : 2 * lowerGap (6*m) (18*4^k) ≤ 0 :=
    (leastGap_iff _ occ).mpr ⟨_,hl.2,hl.1,by dsimp; omega⟩
  have upper : 2 * upperGap (6*m) (18*4^k) ≤ 0 :=
    (leastGap_iff _ occ).mpr ⟨_,hu.2,hu.1,by dsimp; omega⟩
  unfold cutoff
  rw [dyadic_butterfly_energy]
  change (if 6*m = 0 ∨ occupied (6*m) (18*4^k) = [] then 0 else _) = 4*m
  rw [ite_eq_right (not_or_intro (by omega) occ), dyadic_medianGap]
  change 2 * max 1 (max (2*m) (max (lowerGap (6*m) (18*4^k)) (upperGap (6*m) (18*4^k)))) = 4*m
  omega

/-- With 24 times 2^k graph edges, the least sufficient move changes 4 times 2^k. -/
theorem dyadic_swap_cutoff (k q : Nat) :
    SwapConnected (6*2^k) (18*4^k - 6*2^k) q ↔ 4*2^k ≤ q := by
  rw [exact_cutoff, dyadic_cutoff_value]

theorem unlabeled_at_one_sixth (S B : Nat) : UnlabeledConnected S B (4*S/6) := by
  apply (unlabeled_cutoff ..).mpr
  have := medianGap_third_bound S (B+S)
  omega

theorem dyadic_unlabeled_cutoff (k q : Nat) :
    UnlabeledConnected (6*2^k) (18*4^k - 6*2^k) q ↔ 4*2^k ≤ q := by
  rw [unlabeled_cutoff, dyadic_butterfly_energy, dyadic_medianGap]
  omega

end ButterflyRewiring
