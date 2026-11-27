import LeanProofs.Research.BoundedRunCompression.Proof

namespace LeanProofs.Research.BoundedRunCompression

abbrev Schedule := List (Nat × Int)

def dosesAt (s : Schedule) (i : Nat) : List Int :=
  (s.filter (fun e => e.1 == i)).map Prod.snd

def extract (s : Schedule) (i : Nat) : Int := signedTotal (dosesAt s i)

def Valid (s : Schedule) (caps : Nat → Nat) (n : Nat) : Prop :=
  ∀ e ∈ s, e.1 < n ∧ e.2.natAbs ≤ caps e.1

def vectorNeed (x : Nat → Int) (caps : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => vectorNeed x caps n + ceilRuns (x n).natAbs (caps n)

private theorem coordinate_bound {s : Schedule} {caps : Nat → Nat} {n i : Nat}
    (hs : Valid s caps n) (hc : 0 < caps i) :
    ceilRuns (extract s i).natAbs (caps i) ≤ (dosesAt s i).length := by
  apply signed_lower_bound _ hc
  intro a ha
  simp only [dosesAt, List.mem_map, List.mem_filter, beq_iff_eq] at ha
  obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := ha
  exact (hs e he).2

private def before (s : Schedule) (n : Nat) := s.filter (fun e => decide (e.1 < n))

private theorem length_partition (s : Schedule) (n : Nat) :
    (before s (n+1)).length = (before s n).length + (dosesAt s n).length := by
  induction s with
  | nil => simp [before, dosesAt]
  | cons e s ih =>
    by_cases h : e.1 < n
    · have h' : e.1 < n+1 := by omega
      have hn : e.1 ≠ n := by omega
      simpa [before, dosesAt, List.filter_cons, h, h', hn, Nat.succ_add] using ih
    · by_cases he : e.1 = n
      · simp_all [before, dosesAt, Nat.add_assoc]
      · have h' : ¬ e.1 < n+1 := by omega
        simpa [before, dosesAt, List.filter_cons, h, h', he] using ih

theorem vector_lower_bound (s : Schedule) (caps : Nat → Nat) (n : Nat)
    (hc : ∀ i < n, 0 < caps i) (hs : Valid s caps n) :
    vectorNeed (extract s) caps n ≤ s.length := by
  have aux (m : Nat) (hm : m ≤ n) :
      vectorNeed (extract s) caps m ≤ (before s m).length := by
    induction m with
    | zero => simp [vectorNeed]
    | succ m ih =>
      rw [vectorNeed, length_partition]
      exact Nat.add_le_add (ih (by omega)) (coordinate_bound hs (hc m (by omega)))
  exact Nat.le_trans (aux n (by omega)) (List.length_filter_le ..)

def grouped (x : Nat → Int) (caps : Nat → Nat) : Nat → Schedule
  | 0 => []
  | n + 1 => grouped x caps n ++ (signedSchedule (x n) (caps n)).map (Prod.mk n)

theorem grouped_valid (x : Nat → Int) (caps : Nat → Nat) (n : Nat)
    (hc : ∀ i < n, 0 < caps i) : Valid (grouped x caps n) caps n := by
  induction n with
  | zero => simp [Valid, grouped]
  | succ n ih =>
    intro e he
    simp only [grouped, List.mem_append, List.mem_map] at he
    rcases he with he | ⟨a, ha, rfl⟩
    · obtain ⟨hlt, hb⟩ := ih (fun i hi => hc i (by omega)) e he
      exact ⟨by omega, hb⟩
    · exact ⟨Nat.lt_succ_self _, signed_schedule_bounded _ _ (hc n (by omega)) a ha⟩

theorem grouped_length (x : Nat → Int) (caps : Nat → Nat) (n : Nat)
    (hc : ∀ i < n, 0 < caps i) : (grouped x caps n).length = vectorNeed x caps n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [grouped, List.length_append, List.length_map, vectorNeed]
    rw [ih (fun i hi => hc i (by omega)), signed_schedule_length _ _ (hc n (by omega))]

private theorem dosesAt_tag (xs : List Int) (n i : Nat) :
    dosesAt (xs.map (Prod.mk n)) i = if n = i then xs else [] := by
  induction xs with
  | nil => simp [dosesAt]
  | cons a xs ih => by_cases h : n = i <;> simp_all [dosesAt]

private theorem signedTotal_append (as bs : List Int) :
    signedTotal (as ++ bs) = signedTotal as + signedTotal bs := by
  induction as with
  | nil => simp [signedTotal]
  | cons a as ih => simp [signedTotal, ih, Int.add_assoc]

theorem extract_grouped (x : Nat → Int) (caps : Nat → Nat) (n i : Nat) :
    extract (grouped x caps n) i = if i < n then x i else 0 := by
  induction n with
  | zero => simp [grouped, extract, dosesAt, signedTotal]
  | succ n ih =>
    have ha (a b : Schedule) : dosesAt (a ++ b) i = dosesAt a i ++ dosesAt b i := by
      simp [dosesAt, List.filter_append]
    simp only [grouped, extract, ha, signedTotal_append, dosesAt_tag]
    change extract (grouped x caps n) i + _ = _
    rw [ih]
    by_cases h : n = i
    · subst i
      simp [signed_schedule_total]
    · by_cases hi : i < n <;> simp_all [signedTotal, show (i < n+1) ↔ i < n by omega]

theorem extract_tail {s : Schedule} {caps : Nat → Nat} {n : Nat}
    (hs : Valid s caps n) (i : Nat) (hi : n ≤ i) : extract s i = 0 := by
  have hempty : s.filter (fun e => e.1 == i) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have := (hs e he).1
    simp [show e.1 ≠ i by omega]
  simp [extract, dosesAt, hempty, signedTotal]

/-- The exact budget for a finite signed vector, even when the doses may be interleaved. -/
theorem vector_budget_iff (x : Nat → Int) (caps : Nat → Nat) (n B : Nat)
    (hc : ∀ i < n, 0 < caps i) :
    (∃ s : Schedule, Valid s caps n ∧ s.length ≤ B ∧ ∀ i < n, extract s i = x i) ↔
      vectorNeed x caps n ≤ B := by
  constructor
  · rintro ⟨s, hv, hlen, hx⟩
    have eq (m : Nat) (hm : m ≤ n) : vectorNeed (extract s) caps m = vectorNeed x caps m := by
      induction m with
      | zero => rfl
      | succ m ih => rw [vectorNeed, vectorNeed, ih (by omega), hx m (by omega)]
    rw [← eq n (by omega)]
    exact Nat.le_trans (vector_lower_bound s caps n hc hv) hlen
  · intro h
    refine ⟨grouped x caps n, grouped_valid x caps n hc, ?_, ?_⟩
    · rwa [grouped_length x caps n hc]
    · intro i hi
      simp [extract_grouped, hi]

end LeanProofs.Research.BoundedRunCompression
