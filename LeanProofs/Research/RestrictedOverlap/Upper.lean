import LeanProofs.Research.RestrictedOverlap.Interval

namespace RestrictedOverlap

private def cyclicBlock (w : List α) (i k : Nat) : List α :=
  if h : 0 < w.length then
    List.ofFn fun t : Fin k => w[(i + t.val) % w.length]'(Nat.mod_lt _ h)
  else []

private theorem block_length {w : List α} (hw : 0 < w.length) (i k : Nat) :
    (cyclicBlock w i k).length = k := by simp [cyclicBlock, hw]

private theorem block_get {w : List α} (hw : 0 < w.length) (i k t : Nat)
    (ht : t < (cyclicBlock w i k).length) :
    (cyclicBlock w i k)[t] = w[(i+t) % w.length]'(Nat.mod_lt _ hw) := by
  simp [cyclicBlock, hw]

private def turn (i : Nat) (w : List α) := cyclicBlock w i w.length

private theorem length_turn (i : Nat) (w : List α) : (turn i w).length = w.length := by
  by_cases hw : 0 < w.length
  · exact block_length hw _ _
  · simp [turn, cyclicBlock, show w.length = 0 by omega]

private theorem turn_get (i : Nat) (w : List α) (hw : 0 < w.length) {t : Nat}
    (ht : t < (turn i w).length) :
    (turn i w)[t] = w[(i+t) % w.length]'(Nat.mod_lt _ hw) :=
  block_get hw i _ _ ht

private theorem turn_undo (i : Nat) (w : List α) :
    turn (w.length - i % w.length) (turn i w) = w := by
  apply List.ext_getElem (by simp [length_turn])
  intro t _ h
  have hw : 0 < w.length := by omega
  have hw' : 0 < (turn i w).length := by simpa [length_turn] using hw
  simp only [turn_get _ _ hw', turn_get _ _ hw, length_turn, Nat.add_mod_mod]
  congr 1
  calc
    _ = (i % w.length + (w.length - i % w.length + t)) % w.length :=
      (Nat.mod_add_mod ..).symm
    _ = t := by rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt i hw)),
                     Nat.add_mod_left, Nat.mod_eq_of_lt h]

private theorem turn_commute (i j : Nat) (w : List α) : turn i (turn j w) = turn j (turn i w) := by
  apply List.ext_getElem (by simp [length_turn])
  intro t h _
  simp only [length_turn] at h
  have hw : 0 < w.length := by omega
  have hw₁ : 0 < (turn i w).length := by simpa [length_turn] using hw
  have hw₂ : 0 < (turn j w).length := by simpa [length_turn] using hw
  simp only [turn_get _ _ hw₂, turn_get _ _ hw₁, turn_get _ _ hw, length_turn, Nat.add_mod_mod]
  congr 1
  rw [Nat.add_left_comm j i t]

private theorem block_take {w : List α} (hw : 0 < w.length) (i n k : Nat) (hk : n ≤ k) :
    (cyclicBlock w i k).take n = cyclicBlock w i n := by
  apply List.ext_getElem (by simp [block_length hw, Nat.min_eq_left hk])
  intros
  simp [List.getElem_take, block_get hw]

private theorem block_drop {w : List α} (hw : 0 < w.length) (i n d : Nat) :
    (cyclicBlock w i (n+d)).drop d = cyclicBlock w (i+d) n := by
  apply List.ext_getElem (by simp [block_length hw])
  intros
  simp [List.getElem_drop, block_get hw, Nat.add_assoc]

private theorem block_period {w : List α} (hw : 0 < w.length) (i n : Nat) :
    cyclicBlock w (i+w.length) n = cyclicBlock w i n := by
  apply List.ext_getElem (by simp [block_length hw])
  intros
  simp [block_get hw, Nat.add_right_comm i w.length]

private def occurrencePacking {D n q} {C : Word q → Bool} (hc : Safe D n C)
    (w : Word q) (hw : 0 < w.length) : Packing D where
  bits i := C (cyclicBlock w i n)
  period := w.length
  positive := hw
  repeats i := congrArg C (block_period hw i n)
  avoids i d hd hi hj := by
    apply hc (cyclicBlock w i (n+d)) d hd (by simp [block_length hw])
    · rwa [block_take hw _ _ _ (by omega)]
    · rwa [block_drop hw, block_take hw _ _ _ (by omega)]


private theorem turn_perm (q N i : Nat) : ((words q N).map (turn i)).Perm (words q N) := by
  apply (List.perm_ext_iff_of_nodup _ (words_nodup q N)).mpr
  · intro w
    constructor
    · rintro hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      simpa [length_turn] using hv
    · intro hw
      refine List.mem_map.mpr ⟨turn (w.length - i % w.length) w, ?_, ?_⟩
      · simpa [length_turn] using hw
      · rw [turn_commute, turn_undo]
  · apply List.pairwise_map.mpr
    apply (words_nodup q N).imp
    intro w v hn h
    have he : w.length = v.length := by simpa only [length_turn] using congrArg List.length h
    apply hn
    calc
      w = turn (w.length-i%w.length) (turn i w) := (turn_undo i w).symm
      _ = v := by rw [h, he, turn_undo]

private def total (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp_all [total]; omega

private theorem total_const (xs : List α) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  simp [total, List.map_const', List.sum_replicate_nat]

private theorem total_mul (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun a => f a * k) = total xs f * k := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp_all [total, Nat.add_mul]

private theorem total_congr {xs : List α} {f g : α → Nat}
    (h : ∀ a ∈ xs, f a = g a) : total xs f = total xs g := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem total_le {xs : List α} {f : α → Nat} {k : Nat}
    (h : ∀ a ∈ xs, f a ≤ k) : total xs f ≤ xs.length * k := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simpa [total, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha ht

private theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil => simp [total, List.map_const']
  | cons a xs ih =>
    change total ys (f a) + total xs _ = total ys (fun b => f a b + total xs _)
    rw [total_add, ih]

private def indicator (b : Bool) : Nat := if b then 1 else 0

private theorem total_indicator (xs : List α) (p : α → Bool) :
    total xs (fun a => indicator (p a)) = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases hp : p a <;> simp_all [total, indicator, Nat.add_comm]

private theorem total_words_succ (q n : Nat) (f : Word q → Nat) :
    total (words q (n+1)) f =
    total (List.finRange q) (fun a => total (words q n) fun w => f (a :: w)) := by
  rw [words]
  generalize List.finRange q = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp_all [List.flatMap_cons, total, List.map_map, Function.comp_def]

private theorem total_prefix (q n k : Nat) (f : Word q → Nat) :
    total (words q (n+k)) (fun w => f (w.take n)) = total (words q n) f * q^k := by
  induction n generalizing f with
  | zero => simp [words, total, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  | succ n ih =>
    rw [Nat.succ_add, total_words_succ, total_words_succ]
    simp only [List.take_succ_cons]
    calc
      _ = total (List.finRange q) (fun a => total (words q n) (fun w => f (a::w)) * q^k) :=
        total_congr (fun a _ => ih (fun w => f (a::w)))
      _ = _ := total_mul ..

private theorem total_block (q n N i : Nat) (hn : n ≤ N) (hN : 0 < N) (f : Word q → Nat) :
    total (words q N) (fun w => f (cyclicBlock w i n)) = total (words q n) f * q^(N-n) := by
  calc
    _ = total (words q N) (fun w => f ((turn i w).take n)) := by
      apply total_congr
      intro w hw
      have he := mem_words.mp hw
      rw [turn, block_take (by omega) _ _ _ (by omega)]
    _ = total ((words q N).map (turn i)) (fun w => f (w.take n)) := by
      simp [total, List.map_map, Function.comp_def]
    _ = total (words q N) (fun w => f (w.take n)) :=
      ((turn_perm q N i).map (fun w : Word q => f (w.take n))).sum_nat
    _ = _ := by
      have h := total_prefix q n (N-n) f
      rwa [Nat.add_sub_of_le hn] at h


/-- Count pairs consisting of a circular word and an accepted start.
    The length condition makes every window a uniform word. -/
theorem cyclic_upper {D n q N} {C : Word q → Bool} (hc : Safe D n C)
    (S : Packing D) (hs : Optimal S) (hq : 0 < q) (hn : n ≤ N) (hN : 0 < N) :
    N * size q n C ≤ (weight S.bits S.period * N / S.period) * q^n := by
  let K := weight S.bits S.period * N / S.period
  let F (w : Word q) (i : Nat) := indicator (C (cyclicBlock w i n))
  have row : ∀ w ∈ words q N, total (List.range N) (F w) ≤ K := by
    intro w hw
    have he := mem_words.mp hw
    have hw' : 0 < w.length := by omega
    have h := hs (occurrencePacking hc w hw')
    change weight (fun i => C (cyclicBlock w i n)) w.length * S.period ≤
      weight S.bits S.period * w.length at h
    rw [he] at h
    exact (total_indicator ..) ▸ ((Nat.le_div_iff_mul_le S.positive).mpr h)
  have col (i : Nat) :
      total (words q N) (fun w => F w i) = size q n C * q^(N-n) := by
    have h := total_block q n N i hn hN (fun w => indicator (C w))
    rw [total_indicator (words q n) C] at h
    exact h
  have havg : N * (size q n C * q^(N-n)) ≤ q^N * K := calc
    _ = total (List.range N) (fun _ => size q n C * q^(N-n)) := by simp [total_const]
    _ = total (List.range N) (fun i => total (words q N) fun w => F w i) :=
      total_congr fun i _ => (col i).symm
    _ = total (words q N) (fun w => total (List.range N) (F w)) := (total_swap ..).symm
    _ ≤ q^N * K := by simpa using total_le row
  have hp : q^N = q^n * q^(N-n) := by rw [← Nat.pow_add, Nat.add_sub_of_le hn]
  apply Nat.le_of_mul_le_mul_right (c := q^(N-n)) _ (Nat.pow_pos hq)
  simpa only [K, hp, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using havg

/-- One of two consecutive circle lengths loses at least one numerator unit
    when its packing bound is rounded down. No reduced-fraction hypothesis is needed. -/
theorem strict_cyclic_upper {D n q} {C : Word q → Bool} (hc : Safe D n C)
    (S : Packing D) (hs : Optimal S) (hq : 0 < q)
    (hu : 0 < weight S.bits S.period) (huv : weight S.bits S.period < S.period) :
    ∃ N, n ≤ N ∧ N ≤ n+1 ∧ 0 < N ∧
      N * size q n C * S.period + q^n ≤ weight S.bits S.period * N * q^n := by
  let u := weight S.bits S.period
  let v := S.period
  have hv : 0 < v := S.positive
  have choose : ∃ N, n ≤ N ∧ N ≤ n+1 ∧ 0 < N ∧ 0 < u*N%v := by
    by_cases h : u*n%v = 0
    · refine ⟨n+1, by omega, by omega, by omega, ?_⟩
      rwa [Nat.mul_succ, Nat.add_mod, h, Nat.zero_add,
           Nat.mod_eq_of_lt huv, Nat.mod_eq_of_lt huv]
    · refine ⟨n, by omega, by omega, ?_, by omega⟩
      cases n with
      | zero => simp at h
      | succ => omega
  obtain ⟨N,h₁,h₂,hN,hr⟩ := choose
  refine ⟨N,h₁,h₂,hN,?_⟩
  have h := cyclic_upper hc S hs hq h₁ hN
  change N * size q n C ≤ (u*N/v)*q^n at h
  have hfloor := Nat.mod_add_div' (u*N) v
  have hh : u*N/v*v+1 ≤ u*N := by omega
  have h₃ := Nat.mul_le_mul_right v h
  have h₄ := Nat.mul_le_mul_right (q^n) hh
  change N * size q n C * v + q^n ≤ u*N*q^n
  calc
    _ ≤ ((u*N/v)*q^n)*v + q^n := Nat.add_le_add_right h₃ _
    _ = (u*N/v*v+1)*q^n := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    _ ≤ _ := h₄


/-- When a length-n window fits on their circle, Blackburn et al.'s first
    bound is valid, with b = n − k. -/
theorem blackburn_valid_range {b n q : Nat} {C : Word q → Bool}
    (hb : 0 < b) (hq : 0 < q) (hn : n ≤ 2*b+1) (hc : Safe (List.range' 1 b) n C) :
    (2*b+1) * size q n C ≤ q^n := by
  have hd : b-1+1 = b := by omega
  rw [← hd] at hc
  have H := cyclic_upper hc (intervalPacking 1 b (by decide) hb)
    (intervalPacking_optimal 1 b (by decide) hb) hq hn (by omega)
  change _ ≤ (weight (intervalPacking 1 b (by decide) hb).bits (1+b) * (2*b+1) / (1+b)) * q^n at H
  have hdiv : (2*b+1)/(1+b) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  simpa only [intervalPacking_weight, Nat.one_mul, hdiv] using H

private theorem last_residue (n u v : Nat) (hv : 1 < v) (cop : Nat.Coprime u v) :
    ∃ N, n ≤ N ∧ N < n+v ∧ u*N%v = v-1 := by
  let rs := (List.range' n v).map fun i => u*i%v
  have nd : rs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (R := (· < ·)) (p := List.pairwise_lt_range' 1)
    intro i j hi hj hij eq
    obtain ⟨a,b,he⟩ := Nat.mod_eq_mod_iff.mp eq
    have hmul : v ∣ u*(j-i) := by
      refine ⟨a-b, ?_⟩
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm v a, Nat.mul_comm v b]
      omega
    have hle := Nat.le_of_dvd (show 0 < j-i by omega) (cop.symm.dvd_of_dvd_mul_left hmul)
    have := List.mem_range'_1.mp hi
    have := List.mem_range'_1.mp hj
    omega
  by_cases h : v-1 ∈ rs
  · obtain ⟨N,hN,he⟩ := List.mem_map.mp h
    exact ⟨N,(List.mem_range'_1.mp hN).1,(List.mem_range'_1.mp hN).2,he⟩
  · have sub : rs ⊆ List.range (v-1) := by
      intro x hx
      obtain ⟨i,_,eq⟩ := List.mem_map.mp hx
      have hlt := Nat.mod_lt (u*i) (by omega : 0 < v)
      have hne : x ≠ v-1 := fun e => h (e ▸ hx)
      exact List.mem_range.mpr (by omega)
    have impossible := nd.length_le_of_subset sub
    simp only [rs,List.length_map,List.length_range',List.length_range] at impossible
    omega

/-- For a reduced presentation u/v, choose the circle with the largest possible
    rounding loss. The loss in density is at least (v−1)/(v N). -/
theorem reduced_cyclic_upper {D n q u v} {C : Word q → Bool} (hc : Safe D n C)
    (S : Packing D) (hs : Optimal S) (hq : 0 < q) (hv : 1 < v) (cop : Nat.Coprime u v)
    (ratio : weight S.bits S.period * v = u*S.period) :
    ∃ N, n ≤ N ∧ N < n+v ∧ u*N%v = v-1 ∧
      N*size q n C*v + (v-1)*q^n ≤ u*N*q^n := by
  obtain ⟨N,hn,hNv,hr⟩ := last_residue n u v hv cop
  refine ⟨N,hn,hNv,hr,?_⟩
  have hN : 0 < N := by
    cases N with
    | zero => simp at hr; omega
    | succ => omega
  let K := weight S.bits S.period * N / S.period
  have floor : K*v ≤ u*N/v*v := by
    apply Nat.mul_le_mul_right
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    apply Nat.le_of_mul_le_mul_right (c:=S.period) _ S.positive
    calc
      K*v*S.period = K*S.period*v := by ac_rfl
      _ ≤ (weight S.bits S.period*N)*v := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = (weight S.bits S.period*v)*N := by ac_rfl
      _ = u*N*S.period := by rw [ratio]; ac_rfl
  have bound := cyclic_upper hc S hs hq hn hN
  change N*size q n C ≤ K*q^n at bound
  have rem := Nat.mod_add_div' (u*N) v
  rw [hr] at rem
  calc
    _ ≤ K*q^n*v + (v-1)*q^n := Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _
    _ = (K*v+(v-1))*q^n := by rw [Nat.add_mul]; ac_rfl
    _ ≤ u*N*q^n := Nat.mul_le_mul_right _ (by omega)

end RestrictedOverlap
