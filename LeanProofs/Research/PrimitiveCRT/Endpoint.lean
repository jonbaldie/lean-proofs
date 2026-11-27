import LeanProofs.Research.PrimitiveCRT.Primitive
import LeanProofs.Research.PrimitiveCRT.Projection

namespace LeanProofs.Research.PrimitiveCRT

private theorem at_least_one_period {a b q : Nat} (ha : a < b) (hc : a % q = b % q) :
    a % q + q ≤ b := by
  by_cases hb : b < q
  · rw [Nat.mod_eq_of_lt (by omega : a < q), Nat.mod_eq_of_lt hb] at hc
    omega
  · have h : q ≤ b := by omega
    rw [hc, Nat.mod_eq_sub_mod h]
    have := Nat.mod_le (b-q) q
    omega

theorem SiteCycle.columnLowerBound (C : SiteCycle p q n k) (hk : 2 ≤ k) : q+k ≤ n := by
  have small (i : Fin k) : C.A i % q < n-q := by
    have ne : C.A i ≠ C.B i := by
      intro e
      exact next_ne_self hk i (C.rowInj _ _ (by rw [← C.rowNext, e]))
    have ha := C.boundA i
    have hb := C.boundB i
    by_cases hlt : C.A i < C.B i
    · have := at_least_one_period hlt (C.colMatch i)
      omega
    · have h := at_least_one_period (by omega : C.B i < C.A i) (C.colMatch i).symm
      rw [← C.colMatch] at h
      omega
  let cols := (List.finRange k).map (fun i => C.A i % q)
  have nd : cols.Nodup := List.Pairwise.map _ (fun i j he eq => he (C.colInj i j eq))
    (List.nodup_finRange k)
  have le := nd.length_le_of_subset (l₂ := List.range (n-q)) (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (small i))
  simp [cols] at le
  omega

def fullRowCycle {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) (co : p.Coprime q) :
    SiteCycle p q (p+q) p where
  pos := hp
  A i := row p q i.val
  B i := row p q i.val + q
  boundA i := by have := Nat.mod_lt (i.val*q) hp; unfold row; omega
  boundB i := by have := Nat.mod_lt (i.val*q) hp; unfold row; omega
  colMatch i := by simp
  rowNext i := by
    change (row p q i.val + q)%p = row p q ((i.val+1)%p)%p
    rw [row_mod, row_add]
    simp
  rowInj i j he := by
    apply Fin.ext
    apply row_inj co i.isLt j.isLt
    simpa [row] using he
  colInj i j he := by
    apply Fin.ext
    apply row_inj co i.isLt j.isLt
    have h (i : Fin p) : row p q i.val < q := Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpq
    simpa only [Nat.mod_eq_of_lt (h _)] using he

theorem fullSizeHorizon {p q n : Nat} (hp : 2 ≤ p) (hpq : p ≤ q) (co : p.Coprime q) :
    (∃ U V : List Nat, PrimitivePair p q U V ∧ U.length = p ∧
      (∀ a ∈ U, a < n) ∧ (∀ b ∈ V, b < n)) ↔ p+q ≤ n := by
  constructor
  · rintro ⟨U,V,H,hk,hU,hV⟩
    obtain ⟨C,_,_⟩ := H.exists_siteCycle hU hV
    have := C.columnLowerBound (by omega)
    omega
  · intro he
    let C := (fullRowCycle (by omega : 0 < p) hpq co).weaken he
    refine ⟨_, _, C.primitivePair hp, List.length_ofFn, ?_, ?_⟩
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact C.boundA i
    · intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact C.boundB i

theorem SiteCycle.size_le (C : SiteCycle p q n k) (hp : 0 < p) : k ≤ p := by
  let rows := (List.finRange k).map (fun i => C.A i % p)
  have nd : rows.Nodup := List.Pairwise.map _ (fun i j he eq => he (C.rowInj i j eq))
    (List.nodup_finRange k)
  have le := nd.length_le_of_subset (l₂ := List.range p) (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (Nat.mod_lt _ hp))
  simpa [rows] using le

theorem PrimitivePair.size_le (H : PrimitivePair p q U V) (hp : 0 < p) :
    U.length ≤ p := by
  have le := H.uniqueRows.length_le_of_subset (l₂ := List.range p) (by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ hp))
  simpa using le

private theorem singletonSeparation {p q a b : Nat} (co : p.Coprime q) (ha : a < b)
    (hp : a%p = b%p) (hq : a%q = b%q) : p*q ≤ b-a :=
  Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hp.symm))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hq.symm)))

theorem singletonHorizon {p q n : Nat} (hp : 0 < p) (hq : 0 < q) (co : p.Coprime q) :
    (∃ U V : List Nat, PrimitivePair p q U V ∧ U.length = 1 ∧
      (∀ a ∈ U, a < n) ∧ (∀ b ∈ V, b < n)) ↔ p*q < n := by
  constructor
  · rintro ⟨U,V,H,hl,hu,hv⟩
    have hvlen := H.rows.length_eq
    simp only [List.length_map, hl] at hvlen
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hvlen.symm
    have ne : a ≠ b := by simpa using H.disjoint a (by simp)
    have hr : a%p = b%p := by simpa [SameResidues] using H.rows
    have hc : a%q = b%q := by simpa [SameResidues] using H.cols
    have an := hu a (by simp)
    have bn := hv b (by simp)
    by_cases h : a < b
    · have := singletonSeparation co h hr hc
      omega
    · have := singletonSeparation co (by omega : b < a) hr.symm hc.symm
      omega
  · intro hn
    have hprod := Nat.mul_pos hp hq
    refine ⟨[0], [p*q], ?_, rfl, ?_, ?_⟩
    · refine ⟨by simp, by simp, by simp [Nat.ne_of_lt hprod], by decide,
          by simp [SameResidues], by simp [SameResidues], ?_⟩
      intro S T _ _ _ _ hS _ _
      change 1 ≤ S.length; omega
    · simp; omega
    · simpa using hn

end LeanProofs.Research.PrimitiveCRT
