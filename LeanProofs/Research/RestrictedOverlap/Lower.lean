import LeanProofs.Research.RestrictedOverlap.Collision
import LeanProofs.Research.RestrictedOverlap.Ranking

namespace RestrictedOverlap

private theorem weight_split (P : Nat → Bool) (a b : Nat) :
    weight P (a+b) = weight P a + weight (fun i => P (a+i)) b := by
  simp [weight, List.range_add, ← List.countP_eq_length_filter, Function.comp_def]

private theorem translated_weight (S : Packing D) (j : Nat) :
    weight (fun i => S.bits (j+i)) S.period = weight S.bits S.period := by
  have eq := weight_split S.bits j S.period
  rw [Nat.add_comm j S.period,weight_split] at eq
  have rep : (fun i => S.bits (S.period+i)) = S.bits := funext (fun i => by rw [Nat.add_comm, S.repeats])
  rw [rep] at eq
  omega

private theorem factors_injective {w : List α} {m k : Nat} (hd : (factors m k w).Nodup)
    {i j : Nat} (hi : i < m) (hj : j < m) (he : factor k w i = factor k w j) : i = j := by
  apply List.nodup_iff_eq_of_getElem_eq.mp hd i j (by simpa [factors]) (by simpa [factors])
  simpa [factors] using he

private def selects [DecidableEq α] (rank : List α → Nat) (m k : Nat) (pos : List Nat) (w : List α) :=
  ((pos.map (factor k w)).any fun x => (factors m k w).all fun y => decide (y = x ∨ rank x < rank y))

private def selected [DecidableEq α] (rank : List α → Nat) (m k : Nat) (pos : List Nat) (w : List α) :=
  decide (factors m k w).Nodup && selects rank m k pos w

private theorem selected_witness [DecidableEq α] {rank : List α → Nat} {m k : Nat} {pos : List Nat} {w : List α}
    (hw : selected rank m k pos w) (hb : ∀ i ∈ pos, i < m) :
    ∃ i ∈ pos, ∀ j < m, j ≠ i → rank (factor k w i) < rank (factor k w j) := by
  obtain ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨x,hx,hmin⟩ := List.any_eq_true.mp hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  refine ⟨i,hi,fun j hj hji => ?_⟩
  have H := of_decide_eq_true (List.all_eq_true.mp hmin (factor k w j)
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  exact H.resolve_left (fun he => hji (factors_injective (of_decide_eq_true hd) hj (hb i hi) he))

private theorem factor_in_window (s : List α) (d n k j : Nat) (hj : j+k ≤ n) :
    factor k ((s.drop d).take n) j = factor k s (d+j) := by
  simp [factor, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega : k ≤ n-j)]

private theorem selected_safe (S : Packing D) (rank : Word q → Nat) {n m k b shift : Nat}
    (pos : List Nat) (hb : ∀ d ∈ D, d ≤ b) (hm : m+k ≤ n+1)
    (fits : ∀ i ∈ pos, b ≤ i ∧ i+b < m ∧ S.bits (i-b+shift)) :
    Safe D n (selected rank m k pos) := by
  intro s d hd _ hL hR
  have dleb := hb d hd
  have inside (i) (hi : i ∈ pos) : i < m := by have := fits i hi; omega
  obtain ⟨i,hi,L⟩ := selected_witness hL inside
  obtain ⟨j,hj,R⟩ := selected_witness hR inside
  have fi := fits i hi
  have fj := fits j hj
  have eq : i = d+j := by
    apply Classical.byContradiction
    intro ne
    have l := L (d+j) (by omega) (Ne.symm ne)
    have r := R (i-d) (by omega) (by omega)
    have left (a : Nat) (ha : a+k ≤ n) : factor k (s.take n) a = factor k s a := by
      simpa using factor_in_window s 0 n k a ha
    rw [left i (by omega), left (d+j) (by omega)] at l
    rw [factor_in_window s d n k j (by omega), factor_in_window s d n k (i-d) (by omega),
      show d+(i-d) = i by omega] at r
    omega
  exact S.avoids (j-b+shift) d hd fj.2.2 (by rw [show j-b+shift+d = i-b+shift by omega]; exact fi.2.2)

/-- The finite minimum-factor bound, averaged over the common rank and phase.
Truncating the subtraction at zero handles a vacuous collision estimate. -/
theorem finite_lower_exact (S : Packing D) (q n k b : Nat) (hk : k ≤ n)
    (hb : ∀ d ∈ D, d ≤ b) :
    let m := n-k+1
    ∃ C : Word q → Bool, Safe D n C ∧
      ((m-2*b) * weight S.bits S.period) * (q^n - (m*(m-1)/2)*q^(n-k)) ≤
        S.period * (m * size q n C) := by
  let m := n-k+1
  let r := m-2*b
  have phases : List.range S.period ≠ [] := by
    have := S.positive
    simp; omega
  obtain ⟨shift,_,hshift⟩ := column_average (List.range r) (List.range S.period) phases
    (fun i t => S.bits (i+t)) (fun i _ => by
        rw [List.countP_eq_length_filter]
        exact translated_weight S i)
  let pos := ((List.range r).filter fun j => S.bits (j+shift)).map (b+·)
  have fits (i) (hi : i ∈ pos) : b ≤ i ∧ i+b < m ∧ S.bits (i-b+shift) := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hj,hbit⟩ := List.mem_filter.mp hj
    have hlt := List.mem_range.mp hj
    dsimp [r] at hlt
    exact ⟨by omega,by omega, by simpa using hbit⟩
  have nd : pos.Nodup := by
    apply List.pairwise_map.mpr
    exact ((List.nodup_range (n := r)).filter _).imp (by intro x y h; simp [h])
  have mass : r * weight S.bits S.period ≤ S.period * pos.length := by
    simpa [pos,List.countP_eq_length_filter] using hshift
  let rows := (words q n).filter fun w => decide (factors m k w).Nodup
  have hm : m+k = n+1 := by dsimp [m]; omega
  have his (i) (hi : i ∈ pos) : i < m := by have := fits i hi; omega
  have hlen {w} (hw : w ∈ rows) : w.length = n := mem_words.mp (List.mem_filter.mp hw).1
  have hnd {w} (hw : w ∈ rows) : (factors m k w).Nodup := of_decide_eq_true (List.mem_filter.mp hw).2
  obtain ⟨rank,H⟩ := rank_average rows (words q k) (factors m k)
    (fun w => pos.map (factor k w)) m pos.length (by dsimp [m]; omega) (words_nodup q k)
    (by
      intro w hw
      refine ⟨hnd hw, by simp [factors], ?_⟩
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have hi' := List.mem_range.mp hi
      have := hlen hw
      apply mem_words.mpr
      simp [factor]; omega)
    (by
      intro w hw
      refine ⟨?_,by simp,?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro a c ha hc hac
        simp only [List.getElem_map]
        intro he
        have ea := factors_injective (hnd hw) (his _ (List.getElem_mem ..)) (his _ (List.getElem_mem ..)) he
        have eac := List.nodup_iff_eq_of_getElem_eq.mp nd a c _ _ ea
        omega
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨i,List.mem_range.mpr (his i hi),rfl⟩)
  refine ⟨selected rank m k pos, selected_safe S rank pos hb (by omega) fits, ?_⟩
  change _ ≤ S.period * (m * size q n _)
  have sz : size q n (selected rank m k pos) = rows.countP (selects rank m k pos) := by
    simp only [size, rows, List.countP_eq_length_filter, List.filter_filter, Bool.and_comm]
    rfl
  rw [sz]
  change pos.length * rows.length ≤ m * rows.countP (selects rank m k pos) at H
  have collisions := collision_bound q n m k (by omega)
  exact Nat.le_trans (Nat.mul_le_mul mass collisions) (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ H)

end RestrictedOverlap
