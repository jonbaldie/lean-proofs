import LeanProofs.Research.RestrictedOverlap.Basic

namespace RestrictedOverlap

theorem mem_interval {a b d : Nat} (hab : a ≤ b) :
    d ∈ List.range' a (b-a+1) ↔ a ≤ d ∧ d ≤ b := by
  rw [List.mem_range'_1]
  omega

/-- Compress a block by deleting its forbidden band, measured from the first hit. -/
theorem interval_block_bound {a b : Nat} (ha : 0 < a) (hab : a ≤ b) {P : Nat → Bool}
    (h : Avoids (List.range' a (b-a+1)) P) (s : Nat) :
    weight (fun i => P (s+i)) (a+b) ≤ a := by
  let xs := (List.range (a+b)).filter (fun i => P (s+i))
  change xs.length ≤ a
  cases hj : xs.min? with
  | none => simp [List.min?_eq_none_iff.mp hj]
  | some j =>
    obtain ⟨hjx,hmin⟩ := List.min?_eq_some_iff.mp hj
    have mem {x} (hx : x ∈ xs) : x < a+b ∧ P (s+x) = true := by
      simpa [xs] using hx
    have gap {x y} (hx : x ∈ xs) (hy : y ∈ xs) (hxy : x+a ≤ y) (hyx : y ≤ x+b) : False :=
      h (s+x) (y-x) ((mem_interval hab).mpr (by omega)) (mem hx).2
        (by rw [show s+x+(y-x)=s+y by omega]; exact (mem hy).2)
    let f (x : Nat) := if x < j+a then x-j else x-j-b
    have inj : (xs.map f).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem (l := xs) (R := (· < ·))
        (p := List.pairwise_lt_range.filter _)
      intro x y hx hy hxy he
      have hxj := hmin x hx
      have hyj := hmin y hy
      have late {z} (hz : z ∈ xs) (hza : ¬ z < j+a) : j+b < z :=
        Nat.lt_of_not_ge (gap hjx hz (Nat.le_of_not_gt hza))
      by_cases ex : x < j+a
      · by_cases ey : y < j+a
        · simp only [f, ex, ey, ite_true] at he
          omega
        · have hyl := late hy ey
          simp only [f, ex, ey, ite_true, ite_false] at he
          exact gap hx hy (by omega) (by omega)
      · have hxl := late hx ex
        have ey : ¬ y < j+a := by omega
        simp only [f, ex, ey, ite_false] at he
        omega
    have sub : xs.map f ⊆ List.range a := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have hxlen := (mem hx).1
      apply List.mem_range.mpr
      dsimp [f]
      split <;> omega
    simpa using inj.length_le_of_subset sub

private theorem weight_add (P : Nat → Bool) (m n : Nat) :
    weight P (m+n) = weight P m + weight (fun i => P (m+i)) n := by
  simp [weight, List.range_add, ← List.countP_eq_length_filter, Function.comp_def]

private theorem weight_periods {P : Nat → Bool} {v : Nat} (h : Periodic P v) (k : Nat) :
    weight P (k*v) = k * weight P v := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*v) v, weight_add, Nat.succ_mul, ← ih]
    have he : (fun i => P (v+i)) = P := funext (fun i => by rw [Nat.add_comm, h i])
    simp [he, Nat.add_comm]

theorem interval_weight_bound {a b : Nat} (ha : 0 < a) (hab : a ≤ b)
    (S : Packing (List.range' a (b-a+1))) :
    weight S.bits S.period * (a+b) ≤ a * S.period := by
  have block (k : Nat) : weight S.bits (k*(a+b)) ≤ k*a := by
    induction k with
    | zero => simp [weight]
    | succ k ih =>
      rw [Nat.succ_mul,weight_add,Nat.succ_mul]
      exact Nat.add_le_add ih (interval_block_bound ha hab S.avoids _)
  have h := block S.period
  rw [Nat.mul_comm S.period (a+b), weight_periods S.repeats] at h
  simpa [Nat.mul_comm] using h

def intervalPacking (a b : Nat) (ha : 0 < a) (hab : a ≤ b) :
    Packing (List.range' a (b-a+1)) where
  bits i := decide (i%(a+b) < a)
  period := a+b
  positive := by omega
  repeats i := by simp
  avoids i d hd := by
    obtain ⟨hda,hdb⟩ := (mem_interval hab).mp hd
    simp only [decide_eq_true_eq]
    intro hi
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show i%(a+b)+d < a+b by omega)]
    omega

theorem intervalPacking_weight (a b : Nat) (ha : 0 < a) (hab : a ≤ b) :
    weight (intervalPacking a b ha hab).bits (a+b) = a := by
  unfold weight
  let p (i : Nat) := decide (i%(a+b) < a)
  change ((List.range (a+b)).filter p).length = a
  rw [← List.countP_eq_length_filter, List.range_add, List.countP_append, List.countP_map]
  have lhs : (List.range a).countP p = a := by
    apply Eq.trans _ List.length_range
    apply List.countP_eq_length.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    simp [p, Nat.mod_eq_of_lt (show i < a+b by omega),hi']
  have rhs : (List.range b).countP (p ∘ (fun x => a+x)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    simp [p, Nat.mod_eq_of_lt (show a+i < a+b by omega)]
  rw [lhs,rhs,Nat.add_zero]

theorem intervalPacking_optimal (a b : Nat) (ha : 0 < a) (hab : a ≤ b) :
    Optimal (intervalPacking a b ha hab) := by
  intro S
  change weight S.bits S.period * (a+b) ≤ weight (intervalPacking a b ha hab).bits (a+b) * S.period
  rw [intervalPacking_weight]
  exact interval_weight_bound ha hab S

theorem optimal_weight_positive {D : List Nat} {b : Nat} (hb : 0 < b)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ b) (S : Packing D) (hs : Optimal S) :
    0 < weight S.bits S.period := by
  let P := intervalPacking 1 b (by omega) hb
  let R : Packing D :=
    { bits := P.bits, period := P.period, positive := P.positive, repeats := P.repeats,
      avoids := fun i d hd => P.avoids i d ((mem_interval hb).mpr (hD d hd)) }
  have h := hs R
  change weight P.bits (1+b) * S.period ≤ weight S.bits S.period * (1+b) at h
  rw [intervalPacking_weight, Nat.one_mul] at h
  have hp := S.positive
  cases he : weight S.bits S.period with
  | zero => simp [he] at h; omega
  | succ => omega

theorem packing_weight_proper {D : List Nat} {d : Nat} (hd : d ∈ D) (S : Packing D) :
    weight S.bits S.period < S.period := by
  have le : weight S.bits S.period ≤ S.period := by
    simpa [weight, ← List.countP_eq_length_filter] using
      (List.countP_le_length (p := S.bits) (l := List.range S.period))
  by_cases eq : weight S.bits S.period = S.period
  · have full : (List.range S.period).countP S.bits = (List.range S.period).length := by
      simpa [weight, List.countP_eq_length_filter] using eq
    have every (i : Nat) : S.bits i = true := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases hi : i < S.period
        · exact List.countP_eq_length.mp full i (List.mem_range.mpr hi)
        · have hp := S.positive
          have ht := S.repeats (i-S.period)
          rw [Nat.sub_add_cancel (by omega)] at ht
          exact ht.trans (ih (i-S.period) (by omega))
    exact False.elim (S.avoids 0 d hd (every 0) (every (0+d)))
  · omega

end RestrictedOverlap
