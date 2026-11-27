import LeanProofs.Research.PrimitiveCRT.Chord

namespace PrimitiveCRT.Chord

private theorem deleted_cycle_connected {k : Nat} (o : Fin k) (P : Fin k → Prop)
    (h : ∀ i, i ≠ o → advance i 1 ≠ o → (P i ↔ P (advance i 1)))
    {i j : Fin k} (hi : i ≠ o) (hj : j ≠ o) : P i ↔ P j := by
  have away (t : Nat) (ht : t < k) (hp : 0 < t) : advance o t ≠ o := by
    intro he
    have hc := coordinate_advance o ht
    rw [he] at hc
    simp [coordinate] at hc
    omega
  have segment (t : Nat) (ht : t+1 < k) : P (advance o 1) ↔ P (advance o (t+1)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hs := h (advance o (t+1)) (away _ (by omega) (by omega))
      rw [advance_add] at hs
      exact (ih (by omega)).trans (hs (away _ ht (by omega)))
  have to_vertex (v : Fin k) (hv : v ≠ o) : P (advance o 1) ↔ P v := by
    have hl := coordinate_lt o v
    have hr := advance_coordinate o v
    cases hval : coordinate o v with
    | zero =>
      rw [hval] at hr
      have hzero : advance o 0 = o := Fin.ext (by simp [advance, Nat.mod_eq_of_lt o.isLt])
      exact False.elim (hv (hr.symm.trans hzero))
    | succ t =>
      rw [hval] at hl hr
      exact hr ▸ segment t hl
  exact (to_vertex i hi).symm.trans (to_vertex j hj)

private theorem third {k : Nat} (hk : 3 ≤ k) (i j : Fin k) :
    ∃ t : Fin k, t ≠ i ∧ t ≠ j := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  by_cases h : a ≠ i ∧ a ≠ j
  · exact ⟨a, h⟩
  by_cases h' : b ≠ i ∧ b ≠ j
  · exact ⟨b, h'⟩
  exact ⟨c, by unfold a b c at *; grind⟩

private theorem crossing {k : Nat} (hk : 3 ≤ k) (v : Fin k → Nat)
    (inj : ∀ {i j}, v i = v j → i = j) {lo hi : Fin k} {m : Nat}
    (hl : v lo < m) (hh : m < v hi) :
    ∃ i, (v i < m ∧ m < v (advance i 1)) ∨ (v (advance i 1) < m ∧ m < v i) := by
  classical
  apply Classical.byContradiction
  intro hn
  have ex : ∃ o : Fin k, o ≠ lo ∧ o ≠ hi ∧ ∀ i, v i = m → i = o := by
    by_cases hit : ∃ t, v t = m
    · obtain ⟨o, ho⟩ := hit
      exact ⟨o, fun he => by subst o; omega, fun he => by subst o; omega,
        fun _ h => inj (h.trans ho.symm)⟩
    · obtain ⟨o, hol, hoh⟩ := third hk lo hi
      exact ⟨o, hol, hoh, fun i he => (hit ⟨i, he⟩).elim⟩
  obtain ⟨o, ol, oh, only⟩ := ex
  have edge (i : Fin k) (h1 : i ≠ o) (h2 : advance i 1 ≠ o) :
      v i < m ↔ v (advance i 1) < m := by
    have ha : v i ≠ m := fun hv => h1 (only i hv)
    have hb : v (advance i 1) ≠ m := fun hv => h2 (only _ hv)
    have hc : ¬ ((v i < m ∧ m < v (advance i 1)) ∨ (v (advance i 1) < m ∧ m < v i)) :=
      fun hc => hn ⟨i, hc⟩
    omega
  have e := deleted_cycle_connected o (fun i => v i < m) edge (Ne.symm ol) (Ne.symm oh)
  have := e.mp hl
  omega

private theorem distinct_values {α : Type} {k : Nat} (v : Fin k → α)
    (inj : ∀ {i j}, v i = v j → i = j) : (List.ofFn v).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  simp only [List.getElem_ofFn] at he
  exact congrArg Fin.val (inj he)

private theorem diameter {k : Nat} (hk : 0 < k) (v : Fin k → Nat)
    (inj : ∀ {i j}, v i = v j → i = j) :
    ∃ lo hi, v lo + k ≤ v hi + 1 := by
  let xs := List.ofFn v
  have ne : xs ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [xs] at hlen
    omega
  obtain ⟨lo, hlo⟩ := List.mem_ofFn.mp (List.min_mem (l := xs) ne)
  obtain ⟨hi, hhi⟩ := List.mem_ofFn.mp (List.max_mem (l := xs) ne)
  have sub : xs ⊆ List.range' (v lo) (v hi + 1 - v lo) := by
    intro x hx
    have lb := List.min_le_of_mem hx
    have ub := List.le_max_of_mem hx
    rw [← hlo] at lb
    rw [← hhi] at ub
    simp only [List.mem_range'_1]
    omega
  have hl := (distinct_values v inj).length_le_of_subset sub
  simp only [List.length_ofFn, List.length_range'] at hl
  exact ⟨lo, hi, by omega⟩

private theorem coordinate_inj {p : Nat} (o : Fin p) {x y : Fin p}
    (he : coordinate o x = coordinate o y) : x = y := by
  rw [← advance_coordinate o x, ← advance_coordinate o y, he]

private theorem coordinate_pos {p : Nat} (o x : Fin p) (h : x ≠ o) : 0 < coordinate o x := by
  have : coordinate o x ≠ coordinate o o := fun he => h (coordinate_inj o he)
  simp [coordinate] at this ⊢
  split <;> omega

private def Protected {p : Nat} (marked seen : Fin p → Prop) (o : Fin p) : Prop :=
  (∃ x, marked x ∧ advance x 1 = o) ∧ seen (advance o 1)

private theorem unwrap {p : Nat} (hp : 2 < p) (o : Fin p) {marked seen : Fin p → Prop}
    (gap : ¬ Protected marked seen o) {x y : Fin p} (hy : seen y) (hyo : y ≠ o)
    (edge : Forward marked x y) :
    coordinate o y = coordinate o x + 1 ∨
      (marked x ∧ coordinate o y = coordinate o x + 2) := by
  have hx := coordinate_lt o x
  have hpos := coordinate_pos o y hyo
  rcases edge with rfl | ⟨hm, rfl⟩
  · left
    rw [coordinate_step o x (by omega : 1 ≤ p)] at *
    by_cases hb : coordinate o x + 1 < p <;> simp_all <;> omega
  · right
    refine ⟨hm, ?_⟩
    rw [coordinate_step o x (by omega : 2 ≤ p)] at *
    split at hpos <;> rename_i hb
    · simp [hb]
    · exfalso
      have hp1 : coordinate o x + 1 = p := by omega
      have hp2 : coordinate o (advance x 1) = coordinate o o := by
        rw [coordinate_step o x (by omega : 1 ≤ p), hp1, ite_eq_right (Nat.lt_irrefl _)]
        simp [coordinate]
      have xo := coordinate_inj o hp2
      apply gap
      refine ⟨⟨x, hm, xo⟩, ?_⟩
      rw [← xo, advance_add]
      exact hy

private theorem run_of_gap {p k : Nat} (hk : 3 ≤ k) (hp : 2 < p)
    (row : Fin k → Fin p) (inj : ∀ {i j}, row i = row j → i = j)
    (marked : Fin p → Prop) (edges : ∀ i, Edge marked (row i) (row (advance i 1)))
    (o : Fin p) (absent : ∀ i, row i ≠ o)
    (gap : ¬ Protected marked (fun x => ∃ i, row i = x) o) :
    Run marked (k-2) := by
  let v (i : Fin k) := coordinate o (row i)
  have vinj : ∀ {i j}, v i = v j → i = j := fun he => inj (coordinate_inj o he)
  obtain ⟨lo, hi, span⟩ := diameter (by omega) v vinj
  refine ⟨row lo, ?_⟩
  intro t ht
  let m := v lo + t + 1
  obtain ⟨i, crosses⟩ := crossing hk v vinj (lo := lo) (hi := hi) (m := m)
    (by dsimp [m]; omega) (by dsimp [m]; omega)
  have finish {a b : Fin k} (steps : Forward marked (row a) (row b))
      (cut : (v a < m ∧ m < v b) ∨ (v b < m ∧ m < v a)) :
      marked (advance (row lo) t) := by
    have unwrapped := unwrap hp o gap (x := row a) (y := row b) ⟨b, rfl⟩ (absent b) steps
    change v b = v a + 1 ∨ marked (row a) ∧ v b = v a + 2 at unwrapped
    dsimp [m] at cut
    have ha : v a = v lo + t := by omega
    have hmark : marked (row a) := by
      rcases unwrapped with h | h
      · omega
      · exact h.1
    have ha' := advance_coordinate o (row a)
    change advance o (v a) = row a at ha'
    rw [ha, ← advance_add, show advance o (v lo) = row lo from advance_coordinate ..] at ha'
    exact ha'.symm ▸ hmark
  rcases edges i with f | b
  · exact finish f crosses
  · exact finish b crosses.symm

/-- In a circle with any chosen forward step-two chords, every simple cycle
    forces a run of consecutive chord starts or enough separated omissions. -/
theorem cycle_necessary {p k : Nat} (hp : 3 ≤ p) (hk : 3 ≤ k)
    (marked : Fin p → Prop) (row : Fin k → Fin p)
    (inj : ∀ {i j}, row i = row j → i = j)
    (edges : ∀ i, Edge marked (row i) (row (advance i 1))) :
    Run marked (k-2) ∨ Separated marked (p-k) := by
  classical
  let visited := List.ofFn row
  let omitted := (List.finRange p).filter (fun y => decide (y ∉ visited))
  have missing (y : Fin p) : y ∈ omitted ↔ y ∉ visited := by simp [omitted]
  by_cases good : ∀ o ∈ omitted, Protected marked (fun x => ∃ i, row i = x) o
  · right
    have nd : omitted.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange p)
    have ndAll : (visited ++ omitted).Nodup := List.nodup_append.mpr
      ⟨distinct_values row inj, nd, fun _ ha b hb he => (missing b).mp hb (he ▸ ha)⟩
    have cover : List.finRange p ⊆ visited ++ omitted := by
      intro y _
      by_cases hy : y ∈ visited
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ ((missing y).mpr hy)
    have upper := ndAll.length_le_of_subset (fun {a} _ => List.mem_finRange a)
    have lower := (List.nodup_finRange p).length_le_of_subset cover
    simp [visited] at upper lower
    refine ⟨omitted, nd, by omega, ?_⟩
    intro y hy
    obtain ⟨pred, i, hi⟩ := good y hy
    exact ⟨pred, fun h => ((missing _).mp h) (List.mem_ofFn.mpr ⟨i, hi⟩)⟩
  · left
    obtain ⟨o, ho, hbad⟩ : ∃ o ∈ omitted, ¬ Protected marked (fun x => ∃ i, row i = x) o := by
      apply Classical.byContradiction
      intro hn
      apply good
      intro o ho
      exact Classical.byContradiction (fun bad => hn ⟨o, ho, bad⟩)
    apply run_of_gap hk hp row inj marked edges o _ hbad
    intro i hi
    exact (missing o).mp ho (List.mem_ofFn.mpr ⟨i, hi⟩)

end PrimitiveCRT.Chord
