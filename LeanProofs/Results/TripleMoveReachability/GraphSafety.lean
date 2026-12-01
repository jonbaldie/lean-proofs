import LeanProofs.Results.TripleMoveReachability.GraphRounding
import LeanProofs.Results.TripleMoveReachability.GraphOrder

namespace LeanProofs.TripleMoves.GraphSafety

open GraphOrder GraphTie

private theorem sum_floor {xs : List α} (f : α → Int) (b : Int)
    (h : ∀ w ∈ xs, b ≤ f w) :
    b * (xs.length : Int) ≤ (xs.map f).sum ∧
      ((xs.map f).sum = b * (xs.length : Int) → ∀ w ∈ xs, f w = b) := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    obtain ⟨hle, heq⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.length_cons, Int.natCast_succ, Int.mul_add, Int.mul_one,
      List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro hs u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · omega
    · exact heq (by omega) u hu

private theorem sum_count_floor {xs : List α} (p : α → Bool) (f : α → Int) (b : Int)
    (h : ∀ w ∈ xs, if p w then b ≤ f w else f w = 0) :
    b * (xs.countP p : Int) ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    cases hp : p w <;> simp [hp, Int.mul_add] at hw ⊢ <;> omega

private theorem sum_scaled_sub (xs : List α) (f g : α → Int) (a b : Int) :
    (xs.map (fun w => a * f w - b * g w)).sum =
      a * (xs.map f).sum - b * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
    omega

private theorem sum_differences (xs : List α) (f : α → Int) (z : Int) :
    (xs.map (fun w => f w - z)).sum = (xs.map f).sum - (xs.length : Int) * z := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Int.natCast_succ,
      Int.add_mul, Int.one_mul]
    omega

private theorem load_eq_sum {n : Nat} (G : Graph n) (c : Fin n → Int) (v : Fin n) :
    G.load c v = ((G.neighbors v).map (fun w => c w - c v)).sum :=
  (sum_differences _ _ _).symm

private theorem rounded_wall {n : Nat} (G : Graph n) (v : Fin n) (rank : Fin n → Nat)
    (c q : Fin n → Int) (hc : G.Supported c) (D T : Int) (hT : 0 < T) (hTD : T < D)
    (done_ : Fin n → Prop) (hp : ∀ a b, Before c rank a b → done_ b → done_ a)
    (he : ∀ w, let e := 2 * (D * q w - T * c w)
      (c w = 0 → q w = 0) ∧ (-D ≤ e ∧ e ≤ D) ∧
        (e = -D → ¬ High c done_ w) ∧ (e = D → High c done_ w))
    (x wall s : Int) (hs : s = 1 ∨ s = -1) (margin : Nat)
    (ha : G.active v = true → (G.degree v : Int) - 1 ≤ (margin : Int))
    (hb : G.active v = false → G.activeDegree v / 2 ≤ margin)
    (horder : G.active v = true → G.AllNeighborsActive v →
      (margin : Int) = (G.degree v : Int) - 1 →
      ∃ w ∈ G.neighbors v, if s = 1 then rank w < rank v else rank v < rank w)
    (hx : 0 ≤ s * (x - wall) - (margin : Int))
    (hy : 0 ≤ s * (x + G.load c v - wall) - (margin : Int)) :
    0 ≤ s * (x + G.load q v - wall) := by
  let e := fun w => 2 * (D * q w - T * c w)
  let f := fun w => s * (e w - e v)
  let base := 2 * ((D - T) * (s * (x - wall) - (margin : Int)) +
    T * (s * (x + G.load c v - wall) - (margin : Int)))
  let z := s * (x + G.load q v - wall) - (margin : Int)
  have hD : 0 < D := by omega
  have hleft := Int.mul_nonneg (show 0 ≤ D - T by omega) hx
  have hright := Int.mul_nonneg (Int.le_of_lt hT) hy
  have hbase : 0 ≤ base := by dsimp only [base]; omega
  have hzero (w) (h : c w = 0) : e w = 0 := by simp [e, h, (he w).1 h]
  have hbound (w) : -D ≤ e w ∧ e w ≤ D := (he w).2.1
  have hpoint (w) : f w = (2 * D * s) * (q w - q v) - (2 * T * s) * (c w - c v) := by
    dsimp only [f, e]
    grind
  have hsum : ((G.neighbors v).map f).sum =
      (2 * D * s) * G.load q v - (2 * T * s) * G.load c v := by
    have hm : (G.neighbors v).map f = (G.neighbors v).map
        (fun w => (2 * D * s) * (q w - q v) - (2 * T * s) * (c w - c v)) :=
      List.map_congr_left (fun w _ => hpoint w)
    simp only [hm, sum_scaled_sub, load_eq_sum]
  have hrow : (2 * D) * z = base + ((G.neighbors v).map f).sum := by
    rw [hsum]
    dsimp only [z, base]
    grind
  apply Classical.byContradiction
  intro hbad
  have hscaled := Int.mul_le_mul_of_nonneg_left
    (show z ≤ -((margin : Int) + 1) by dsimp only [z]; omega) (show 0 ≤ 2 * D by omega)
  rw [hrow, Int.mul_neg] at hscaled
  cases hv : G.active v with
  | false =>
    have hz := hzero v (hc v hv)
    have hsum_le : -D * (G.activeDegree v : Int) ≤ ((G.neighbors v).map f).sum := by
      apply sum_count_floor G.active
      intro w _
      have hw := hbound w
      cases hw' : G.active w with
      | false => simp [f, hz, hzero w (hc w hw')]
      | true =>
        simp only [ite_true, f, hz, Int.sub_zero]
        rcases hs with rfl | rfl <;> simp <;> omega
    have hmargin := hb hv
    have hlt := Int.mul_lt_mul_of_pos_left
      (show (G.activeDegree v : Int) < 2 * ((margin : Int) + 1) by omega) hD
    rw [Int.neg_mul] at hsum_le
    rw [← Int.mul_assoc, Int.mul_comm D 2] at hlt
    omega
  | true =>
    obtain ⟨hsum_le, hsum_eq⟩ := sum_floor f (-(2 * D)) (xs := G.neighbors v) (by
      intro w _
      have hw := hbound w
      have hv := hbound v
      dsimp only [f]
      rcases hs with rfl | rfl <;> simp <;> omega)
    change -(2 * D) * (G.degree v : Int) ≤ _ at hsum_le
    rw [Int.neg_mul] at hsum_le
    have hd : (G.degree v : Int) ≤ (margin : Int) + 1 := by have := ha hv; omega
    have hprod := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * D by omega)
    have hcrit : (margin : Int) = (G.degree v : Int) - 1 := by
      have hrev : (2 * D) * ((margin : Int) + 1) ≤ (2 * D) * (G.degree v : Int) := by omega
      have := Int.le_of_mul_le_mul_left hrev (show 0 < 2 * D by omega)
      omega
    have hbase_zero : base = 0 := by omega
    have hharmonic : ((G.neighbors v).map (fun w => c w - c v)).sum = 0 := by
      have h₀ : (D - T) * (s * (x - wall) - (margin : Int)) = 0 := by
        dsimp only [base] at hbase_zero
        omega
      have h₁ : T * (s * (x + G.load c v - wall) - (margin : Int)) = 0 := by
        dsimp only [base] at hbase_zero
        omega
      have hx' := (Int.mul_eq_zero.mp h₀).resolve_left (by omega)
      have hy' := (Int.mul_eq_zero.mp h₁).resolve_left (by omega)
      rw [← load_eq_sum]
      rcases hs with rfl | rfl <;> simp at hx' hy' <;> omega
    have hall (w) (hw : w ∈ G.neighbors v) : f w = -(2 * D) := by
      apply hsum_eq _ w hw
      change _ = -(2 * D) * (G.degree v : Int)
      rw [Int.neg_mul]
      omega
    have hopposite (w) (hw : w ∈ G.neighbors v) : e v = s * D ∧ e w = -(s * D) := by
      have h := hall w hw
      have hw' := hbound w
      have hv' := hbound v
      dsimp only [f] at h
      rcases hs with rfl | rfl <;> simp at h ⊢ <;> omega
    have hpos : 0 < (G.neighbors v).length := by
      change 0 < G.degree v
      omega
    obtain ⟨u, hu⟩ := List.length_pos_iff_exists_mem.mp hpos
    have hcenter := (hopposite u hu).1
    have hnz (w) (hw : w ∈ G.neighbors v) : c w ≠ 0 := by
      intro h
      have hz := hzero w h
      have he' := (hopposite w hw).2
      rcases hs with rfl | rfl <;> simp at he' <;> omega
    have hvnz : c v ≠ 0 := by
      intro h
      have hz := hzero v h
      rcases hs with rfl | rfl <;> simp at hcenter <;> omega
    have hactive : G.AllNeighborsActive v := by
      intro w hw
      cases ha' : G.active w with
      | true => rfl
      | false => exact (hnz w ((G.mem_neighbors v w).mpr hw) (hc w ha')).elim
    have hwitness := horder hv hactive hcrit
    rcases hs with rfl | rfl
    · have hhigh := (he v).2.2.2 (by simpa using hcenter)
      obtain ⟨w, hw, hsame⟩ := shared_half_error _ v c rank done_ hp hvnz hnz hharmonic
        ⟨fun _ => by simpa using hwitness, fun h => (h hhigh).elim⟩
      exact (he w).2.2.1 (by simpa using (hopposite w hw).2) (hsame.mpr hhigh)
    · have hlow := (he v).2.2.1 (by simpa using hcenter)
      obtain ⟨w, hw, hsame⟩ := shared_half_error _ v c rank done_ hp hvnz hnz hharmonic
        ⟨fun h => (hlow h).elim, fun _ => by simpa using hwitness⟩
      exact hlow (hsame.mp ((he w).2.2.2 (by simpa using (hopposite w hw).2)))

/-- Every rounded prefix stays inside the box if both endpoints have the prescribed
margins and rounding uses the common order. -/
theorem roundedPrefix_box_safe {n : Nat} (G : Graph n) (lower upper : Fin n → Nat)
    (order : List (Fin n)) (ho : CommonOrder G lower upper order)
    (hl : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (lower v : Int))
    (hu : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (upper v : Int))
    (hpl : ∀ v, G.active v = false → G.activeDegree v / 2 ≤ lower v)
    (hpu : ∀ v, G.active v = false → G.activeDegree v / 2 ≤ upper v)
    (lo hi x c q : Fin n → Int) (hc : G.Supported c)
    (hq : RoundedPrefix c order.idxOf q)
    (hends : ∀ v, lo v + (lower v : Int) ≤ min (x v) (x v + G.load c v) ∧
      max (x v) (x v + G.load c v) ≤ hi v - (upper v : Int)) :
    ∀ v, lo v ≤ x v + G.load q v ∧ x v + G.load q v ≤ hi v := by
  intro v
  obtain ⟨hlo, hhi⟩ := hends v
  have hxlo := Int.le_trans hlo (Int.min_le_left ..)
  have hylo := Int.le_trans hlo (Int.min_le_right ..)
  have hxhi := Int.le_trans (Int.le_max_left ..) hhi
  have hyhi := Int.le_trans (Int.le_max_right ..) hhi
  rcases hq with rfl | rfl | ⟨D, T, done_, hT, hTD, hp, he⟩
  · have hz : G.load (fun _ => 0) v = 0 := by
      rw [load_eq_sum]
      simp [List.map_const', List.sum_replicate_int]
    rw [hz]
    omega
  · omega
  · have hL := rounded_wall G v order.idxOf c q hc D T hT hTD done_ hp he
      (x v) (lo v) 1 (.inl rfl) (lower v) (hl v) (hpl v) (by
        intro hv hn hm
        simpa using (ho.2 v hv hn).1 hm) (by omega) (by omega)
    have hU := rounded_wall G v order.idxOf c q hc D T hT hTD done_ hp he
      (x v) (hi v) (-1) (.inr rfl) (upper v) (hu v) (hpu v) (by
        intro hv hn hm
        simpa using (ho.2 v hv hn).2 hm) (by omega) (by omega)
    omega

end LeanProofs.TripleMoves.GraphSafety
