import Std

namespace RestrictedOverlap

private def total (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp_all [total, Nat.add_assoc, Nat.add_left_comm]

private theorem total_mul (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp_all [total, Nat.mul_add]

private theorem transpose (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = (ys.map (fun _ => 0)).sum
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun y => f x y + total xs _)
    rw [total_add, ih]

private theorem exists_le_of_total (xs : List α) (hne : xs ≠ []) (f g : α → Nat)
    (h : total xs f ≤ total xs g) : ∃ x ∈ xs, f x ≤ g x := by
  classical
  apply Classical.byContradiction
  intro hno
  have lt : ∀ x ∈ xs, g x < f x := by grind
  have aux (ys : List α) (hys : ∀ y ∈ ys, g y < f y) :
      total ys g + ys.length ≤ total ys f := by
    induction ys with
    | nil => simp [total]
    | cons y ys ih =>
      have := ih (fun z hz => hys z (.tail _ hz))
      have := hys y (.head _)
      simp_all [total]; omega
  have := aux xs lt
  have := List.length_pos_iff.mpr hne
  omega

private theorem total_const' (xs : List α) (c : Nat) : total xs (fun _ => c) = c * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp_all [total, Nat.mul_succ, Nat.add_comm]

private theorem total_congr' {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

private theorem total_indicator (xs : List α) (p : α → Bool) :
    total xs (fun x => if p x then 1 else 0) = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [total, List.countP_cons, Nat.add_comm]

/-- Some column hits at least its share of all incidences when every row has w hits. -/
theorem column_average (xs : List α) (ys : List β) (hy : ys ≠ []) (p : α → β → Bool)
    (h : ∀ x ∈ xs, ys.countP (p x) = w) :
    ∃ y ∈ ys, xs.length*w ≤ ys.length * xs.countP (fun x => p x y) := by
  apply exists_le_of_total ys hy
  rw [total_const', total_mul]
  have tr := transpose xs ys (fun x y => if p x y then 1 else 0)
  simp only [total_indicator] at tr
  rw [← tr, total_congr' h, total_const']
  exact Nat.le_of_eq (by ac_rfl)

/-- A global rank can realize at least the uniform-anchor average over a family of rows.
Each row lists its distinct candidates and a fixed-size set of acceptable candidates. -/
theorem rank_average [DecidableEq α] (rows : List β) (univ : List α)
    (all good : β → List α) (m g : Nat) (hm : 0 < m)
    (hU : univ.Nodup)
    (hc : ∀ w ∈ rows, (all w).Nodup ∧ (all w).length = m ∧ all w ⊆ univ)
    (hg : ∀ w ∈ rows, (good w).Nodup ∧ (good w).length = g ∧ good w ⊆ all w) :
    ∃ rank : α → Nat, g * rows.length ≤ m * (rows.countP fun w =>
      (good w).any fun x => (all w).all fun y => decide (y = x ∨ rank x < rank y)) := by
  classical
  induction hlen : rows.length using Nat.strongRecOn generalizing rows with
  | ind len ih =>
    cases hempty : rows with
    | nil => exact ⟨fun _ => 0, by simp [← hlen, hempty]⟩
    | cons w ws =>
      have hrow : w ∈ rows := hempty ▸ .head _
      let candidates := univ.filter (fun x => rows.any (fun r => x ∈ all r))
      have hsubset (r) (hr : r ∈ rows) : all r ⊆ candidates := by
        intro x hx
        exact List.mem_filter.mpr ⟨(hc r hr).2.2 hx, List.any_eq_true.mpr ⟨r,hr,by simpa⟩⟩
      have hne : candidates ≠ [] := by
        obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by rw [(hc w hrow).2.1]; exact hm)
        exact List.ne_nil_of_mem (hsubset w hrow hx)
      let hits := fun x => rows.countP (fun r => decide (x ∈ all r))
      let wins := fun x => rows.countP (fun r => decide (x ∈ good r))
      have count (l : List α) (hl : l.Nodup) (hs : l ⊆ candidates) :
          candidates.countP (fun x => decide (x ∈ l)) = l.length := by
        rw [List.countP_eq_length_filter]
        apply Nat.le_antisymm
        · apply List.Nodup.length_le_of_subset ((hU.filter _).filter _)
          intro x hx
          simpa using (List.mem_filter.mp hx).2
        · apply hl.length_le_of_subset
          intro x hx
          exact List.mem_filter.mpr ⟨hs hx, by simpa⟩
      have inc (f : β → List α) (a : Nat)
          (hf : ∀ r ∈ rows, (f r).Nodup ∧ (f r).length = a ∧ f r ⊆ candidates) :
          total candidates (fun x => rows.countP (fun r => decide (x ∈ f r))) = a * rows.length := by
        have htr := transpose candidates rows (fun x r => if decide (x ∈ f r) = true then 1 else 0)
        simp only [total_indicator] at htr
        rw [htr, ← total_const']
        apply total_congr'
        intro r hr
        rw [count _ (hf r hr).1 (hf r hr).2.2, (hf r hr).2.1]
      obtain ⟨x,hx,hxavg⟩ := exists_le_of_total candidates hne (fun x => g * hits x)
        (fun x => m * wins x) (by
          rw [total_mul, total_mul, inc all m (fun r hr => ⟨(hc r hr).1,(hc r hr).2.1,hsubset r hr⟩),
            inc good g (fun r hr => ⟨(hg r hr).1,(hg r hr).2.1, fun _ hy => hsubset r hr ((hg r hr).2.2 hy)⟩)]
          simp [Nat.mul_left_comm])
      let rest := rows.filter fun r => decide (x ∉ all r)
      have smaller : rest.length < len := by
        rw [← hlen]
        apply List.length_filter_lt_length_iff_exists.mpr
        obtain ⟨r,hr,hm'⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
        exact ⟨r, hr, by simpa using hm'⟩
      have sub (r) (hr : r ∈ rest) : r ∈ rows := (List.mem_filter.mp hr).1
      obtain ⟨f,hf⟩ := ih rest.length smaller rest (fun r hr => hc r (sub r hr))
        (fun r hr => hg r (sub r hr)) rfl
      let rank := fun y => if y = x then 0 else f y + 1
      let accepts := fun (t : α → Nat) r => (good r).any fun y => (all r).all fun z =>
        decide (z = y ∨ t y < t z)
      have splitlen : rest.length + hits x = rows.length := by
        simpa [rest,hits, List.countP_eq_length_filter, Nat.add_comm] using
          (List.length_eq_countP_add_countP (p := fun r => decide (x ∈ all r)) (l := rows)).symm
      have sumle : wins x + rest.countP (accepts f) ≤ rows.countP (accepts rank) := by
        have aux (rs : List β) (hs : rs ⊆ rows) :
            rs.countP (fun r => decide (x ∈ good r)) +
            (rs.filter (fun r => decide (x ∉ all r))).countP (accepts f) ≤ rs.countP (accepts rank) := by
          induction rs with
          | nil => simp
          | cons r rs ih =>
            have prev := ih (fun z hz => hs (.tail _ hz))
            by_cases hit : x ∈ all r
            · simp [hit, List.countP_cons] at *
              by_cases win : x ∈ good r
              · have hacc : accepts rank r = true := by
                  apply List.any_eq_true.mpr
                  refine ⟨x, win, List.all_eq_true.mpr ?_⟩
                  intro z _
                  by_cases hz : z = x <;> simp [rank,hz]
                simp [win,hacc]; omega
              · simp [win]; omega
            · have lose : x ∉ good r := fun hy => hit ((hg r (hs (.head _))).2.2 hy)
              have eq : accepts rank r = accepts f r := by
                apply Bool.eq_iff_iff.mpr
                simp only [accepts, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
                constructor <;> rintro ⟨y,hy,hw⟩ <;> refine ⟨y, hy, fun z hz => ?_⟩ <;>
                  have h1 : y ≠ x := fun he => hit (he ▸ (hg r (hs (.head _))).2.2 hy)
                  <;> have h2 : z ≠ x := fun he => hit (he ▸ hz)
                  <;> simpa [rank,h1,h2] using hw z hz
              simp [hit,lose,List.countP_cons,eq] at *; omega
        exact aux rows (fun _ h => h)
      refine ⟨rank, ?_⟩
      rw [← hempty, ← hlen]
      change _ ≤ m * rows.countP (accepts rank)
      rw [← splitlen, Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add hf hxavg) (by
        rw [← Nat.mul_add, Nat.add_comm]
        exact Nat.mul_le_mul_left _ sumle)

end RestrictedOverlap
