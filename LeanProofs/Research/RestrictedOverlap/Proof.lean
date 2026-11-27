import LeanProofs.Research.RestrictedOverlap.Cycles
import LeanProofs.Research.RestrictedOverlap.Maximum
import LeanProofs.Research.RestrictedOverlap.Interval
import LeanProofs.Research.RestrictedOverlap.Upper
import LeanProofs.Research.RestrictedOverlap.RateLower
import LeanProofs.Research.RestrictedOverlap.Sync

namespace RestrictedOverlap

private theorem strict_gap {D n q} {C : Word q → Bool} (hc : Safe D n C)
    (S : Packing D) (hs : Optimal S) (hq : 0 < q)
    (hu : 0 < weight S.bits S.period) (huv : weight S.bits S.period < S.period) :
    S.period * size q n C < weight S.bits S.period * q^n ∧
    q^n ≤ (n+1) * (weight S.bits S.period*q^n - S.period*size q n C) := by
  obtain ⟨N,_,le,hN,bound⟩ := strict_cyclic_upper hc S hs hq hu huv
  have h : N*(S.period*size q n C) + q^n ≤ N*(weight S.bits S.period*q^n) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound
  have pos : 0 < q^n := Nat.pow_pos hq
  have strict : S.period * size q n C < weight S.bits S.period * q^n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=N)
    omega
  refine ⟨strict,Nat.le_trans ?_ (Nat.mul_le_mul_right _ le)⟩
  rw [Nat.mul_sub]; omega

/-- Two finite bounds on the gap between the two attained optima.
Divide the gap by v*q^n to obtain the deficit in normalized density. -/
theorem sharp_density_of_optimal (S : Packing D) (hs : Optimal S) (hd : d ∈ D)
    (hb : 0 < b) (hD : ∀ j ∈ D, 0 < j ∧ j ≤ b) (hq : 2 ≤ q) (hn : 128 ≤ n) :
    let u := weight S.bits S.period
    let v := S.period
    let M := codeMaximum D q n
    v*M < u*q^n ∧ q^n ≤ (n+1)*(u*q^n-v*M) ∧
      n*(u*q^n-v*M) ≤ 2*(2*b+1)*u*q^n := by
  dsimp only
  obtain ⟨C,hc,eq⟩ := maximumSize_attained (n:=n) (q:=q) (F:=Safe D n)
    (by intro _ _ _ _ h; contradiction)
  have upper := strict_gap hc S hs (by omega) (optimal_weight_positive hb hD S hs)
    (packing_weight_proper hd S)
  rw [eq] at upper
  refine ⟨upper.1,upper.2,?_⟩
  obtain ⟨A,ha,achieved⟩ := rate_lower S hq hn (fun j hj => (hD j hj).2)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.mul_le_mul_left _ (le_maximumSize ha)) _)) achieved

/-- A finite positive distance set alone determines a computable limiting fraction
and a sharp 1/n deficit, uniformly for all alphabets of size at least two. -/
theorem sharp_restricted_overlap (D : List Nat) (hne : D ≠ []) (hpos : ∀ d ∈ D, 0 < d)
    {q n : Nat} (hq : 2 ≤ q) (hn : 128 ≤ n) :
    let b := D.max hne
    let S := maximizingPacking D b
    let u := weight S.bits S.period
    let v := S.period
    let M := codeMaximum D q n
    Optimal S ∧ v*M < u*q^n ∧ q^n ≤ (n+1)*(u*q^n-v*M) ∧
      n*(u*q^n-v*M) ≤ 2*(2*b+1)*u*q^n := by
  let b := D.max hne
  have hm := D.max_mem hne
  have hb := hpos _ hm
  have hD : ∀ j ∈ D, 0 < j ∧ j ≤ b := fun j hj => ⟨hpos j hj,List.le_max_of_mem hj⟩
  have opt := maximizingPacking_optimal hb hD
  exact ⟨opt,sharp_density_of_optimal _ opt hm hb hD hq hn⟩

theorem interval_density {a b q n : Nat} (ha : 0 < a) (hab : a ≤ b)
    (hq : 2 ≤ q) (hn : 128 ≤ n) :
    let M := codeMaximum (List.range' a (b-a+1)) q n
    (a+b)*M < a*q^n ∧ q^n ≤ (n+1)*(a*q^n-(a+b)*M) ∧
      n*(a*q^n-(a+b)*M) ≤ 2*(2*b+1)*a*q^n := by
  have h := sharp_density_of_optimal _ (intervalPacking_optimal a b ha hab)
    ((mem_interval hab).mpr (show a ≤ a ∧ a ≤ b from ⟨Nat.le_refl _,hab⟩))
    (b:=b) (by omega) (fun j hj => by have := (mem_interval hab).mp hj; omega) hq hn
  dsimp only at h ⊢
  change (a+b)*_ < weight (intervalPacking a b ha hab).bits (a+b)*_ ∧ _ at h
  simpa only [show (intervalPacking a b ha hab).period = a+b from rfl,
    intervalPacking_weight] using h

noncomputable abbrev syncMaximum (B L q n : Nat) := maximumSize q n (Identifies B L n)

/-- Offsets range from L-B to L. Each extra edge symbol is free, so the lower
bound uses the density of a code at length n-B. -/
theorem sharp_synchronization {B L q n : Nat} (hB : 0 < B) (hL : L ≤ B)
    (hq : 2 ≤ q) (hn : 128+B ≤ n) :
    let M := syncMaximum B L q n
    (1+B)*M < q^n ∧ q^n ≤ (n+1)*(q^n-(1+B)*M) ∧
      (n-B)*(q^n-(1+B)*M) ≤ 2*(2*B+1)*q^n := by
  let k := n-B
  have nk : n = k+B := by dsimp [k]; omega
  have hlen : 128 ≤ k := by dsimp [k]; omega
  have hr : B-1+1 = B := by omega
  have interval (j : Nat) (hj : 128 ≤ j) :
      let M := codeMaximum (List.range' 1 B) q j
      (1+B)*M < q^j ∧ q^j ≤ (j+1)*(q^j-(1+B)*M) ∧
        j*(q^j-(1+B)*M) ≤ 2*(2*B+1)*q^j := by
    simpa only [hr,Nat.one_mul,Nat.mul_one] using
      interval_density (a:=1) (b:=B) (by decide) hB hq hj
  obtain ⟨R,hR,eqR⟩ := maximumSize_attained (q:=q) (n:=n) (F:=Identifies B L n)
    (by rintro y i j _ _ ⟨s,_,_,_,hs⟩; contradiction)
  have le : syncMaximum B L q n ≤ codeMaximum (List.range' 1 B) q n := by
    change maximumSize q n _ ≤ _
    rw [← eqR]
    exact le_maximumSize (safe_of_identifies (by omega) hR)
  have up := interval n (by omega)
  have mulLe := Nat.mul_le_mul_left (1+B) le
  refine ⟨Nat.lt_of_le_of_lt mulLe up.1,Nat.le_trans up.2.1
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left mulLe _)),?_⟩
  obtain ⟨C,hc,eq⟩ := maximumSize_attained (q:=q) (n:=k) (F:=Safe (List.range' 1 B) k)
    (by intro _ _ _ _ h; contradiction)
  have paddedLe := le_maximumSize (n:=k+B) (identifies_padded hL hc)
  rw [size_padded _ _ _ _ hL,eq,← nk] at paddedLe
  have pow : q^n = q^B*q^k := by rw [← Nat.pow_add]; congr 1; omega
  have low := (interval k hlen).2.2
  change k*(q^n-(1+B)*syncMaximum B L q n) ≤ _
  calc
    _ ≤ k*(q^n-(1+B)*(q^B*codeMaximum (List.range' 1 B) q k)) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ paddedLe) _)
    _ = q^B*(k*(q^k-(1+B)*codeMaximum (List.range' 1 B) q k)) := by
      rw [pow,show (1+B)*(q^B*codeMaximum (List.range' 1 B) q k) =
        q^B*((1+B)*codeMaximum (List.range' 1 B) q k) by ac_rfl,← Nat.mul_sub]; ac_rfl
    _ ≤ _ := by
      rw [pow]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left (q^B) low

/-- At one step in either direction the overlap and observer predicates agree
at the original word length. This gives the finite bounds for the 1/3 limit. -/
theorem bidirectional_one_density (hq : 2 ≤ q) (hn : 128 ≤ n) :
    let M := syncMaximum 2 1 q n
    3*M < q^n ∧ q^n ≤ (n+1)*(q^n-3*M) ∧ n*(q^n-3*M) ≤ 10*q^n := by
  have same : (@Identifies q 2 1 n) = Safe [1,2] n :=
    funext fun C => propext (bidirectional_one_iff (by omega) (by omega) C)
  unfold syncMaximum
  rw [same]
  simpa only [show List.range' 1 (2-1+1) = [1,2] by decide,
    show 1+2=3 from rfl,show 2*(2*2+1)=10 from rfl,Nat.one_mul,Nat.mul_one] using
    interval_density (a:=1) (b:=2) (by decide) (by decide) hq hn

end RestrictedOverlap
