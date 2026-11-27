import LeanProofs.Research.RestrictedOverlap.Basic

namespace RestrictedOverlap

def factor (k : Nat) (w : List α) (i : Nat) := (w.drop i).take k

def factors (m k : Nat) (w : List α) := (List.range m).map (factor k w)

private def replay (start : Nat) (pre : List α) : Nat → List α
  | 0 => pre
  | t+1 => let xs := replay start pre t; xs ++ xs[start+t]?.toList

private theorem replay_eq {w : List α} {i j k : Nat} (hij : i < j)
    (heq : factor k w i = factor k w j) {t : Nat} (ht : t ≤ k) :
    replay i (w.take j) t = w.take (j+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := congrArg (fun s : List _ => s[t]?) heq
    simp only [factor, List.getElem?_take_of_lt (by omega : t < k), List.getElem?_drop] at e
    simp only [replay, ih (by omega), List.getElem?_take_of_lt (by omega : i+t < j+t)]
    rw [e, Nat.add_succ, List.take_add_one]

private def expand (i j k : Nat) (short : List α) :=
  replay i (short.take j) k ++ short.drop j

private theorem collision_cover {n m k q : Nat} (hfit : m+k ≤ n+1)
    {w : Word q} (hlen : w.length = n) (hrep : ¬(factors m k w).Nodup) :
    ∃ j ∈ List.range m, ∃ i ∈ List.range j, ∃ s ∈ words q (n-k), expand i j k s = w := by
  classical
  have pair : ∃ i < m, ∃ j < m, i < j ∧ factor k w i = factor k w j := by
    apply Classical.byContradiction
    intro h
    apply hrep
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro a b ha hb e
    simp [factors] at ha hb e
    by_cases hab : a = b
    · exact hab
    · by_cases hab' : a < b
      · exact False.elim (h ⟨a,ha,b,hb,hab',e⟩)
      · exact False.elim (h ⟨b,hb,a,ha,by omega,e.symm⟩)
  obtain ⟨i,hi,j,hj,lt,eq⟩ := pair
  let s := w.take j ++ w.drop (j+k)
  have hjw : j ≤ w.length := by omega
  have hp : (w.take j).length = j := by simp [Nat.min_eq_left hjw]
  have hp' : s.take j = w.take j := by
    unfold s
    simpa only [hp] using List.take_left (l₁ := w.take j) (l₂ := w.drop (j+k))
  have hs' : s.drop j = w.drop (j+k) := by
    unfold s
    simpa only [hp] using List.drop_left (l₁ := w.take j) (l₂ := w.drop (j+k))
  refine ⟨j, List.mem_range.mpr hj, i, List.mem_range.mpr lt, s, mem_words.mpr ?_, ?_⟩
  · simp [s,hp,hlen]; omega
  · simp [expand,hp',hs',replay_eq lt eq (Nat.le_refl k)]

private theorem sum_range_scaled (m c : Nat) :
    ((List.range m).map fun i => i*c).sum = (List.range m).sum*c := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Nat.add_mul, ih]

theorem number_of_pairs (m : Nat) : (List.range m).sum = m*(m-1)/2 := by
  suffices h : 2*(List.range m).sum = m*(m-1) by omega
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      rw [List.range_succ, List.sum_append, Nat.mul_add, ih]
      simp
      grind

/-- Discarding all words with a repeated factor costs at most one length-(n-k)
word per unordered pair of positions. The recovery proof also covers overlapping factors. -/
theorem collision_bound (q n m k : Nat) (hfit : m+k ≤ n+1) :
    q^n - (m*(m-1)/2)*q^(n-k) ≤ ((words q n).filter fun w => decide (factors m k w).Nodup).length := by
  classical
  let U := words q n
  let bad := U.filter fun w => decide (¬(factors m k w).Nodup)
  let cover := (List.range m).flatMap fun j => (List.range j).flatMap fun i =>
    (words q (n-k)).map (expand i j k)
  have sub : bad ⊆ cover := by
    intro w hw
    obtain ⟨hw1,hw2⟩ := List.mem_filter.mp hw
    obtain ⟨j,hj,i,hi,s,hs,e⟩ := collision_cover hfit (mem_words.mp hw1) (by simpa using hw2)
    exact List.mem_flatMap.mpr ⟨j,hj,List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨s,hs,e⟩⟩⟩
  have hle := List.Nodup.length_le_of_subset ((words_nodup q n).filter _) sub
  have hl : cover.length = (m*(m-1)/2)*q^(n-k) := by
    simp [cover,List.length_flatMap,List.map_const', List.sum_replicate_nat, sum_range_scaled, number_of_pairs]
  rw [hl] at hle
  have partition := List.length_eq_countP_add_countP (l := U) (p := fun w => decide (factors m k w).Nodup)
  simp only [U,words_length,List.countP_eq_length_filter] at partition
  change bad.length ≤ _ at hle
  dsimp [bad,U] at hle
  simpa using (show q^n - (m*(m-1)/2)*q^(n-k) ≤ _ by
    simp only [decide_eq_true_eq] at partition
    omega)

end RestrictedOverlap
