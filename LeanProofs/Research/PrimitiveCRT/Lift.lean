import LeanProofs.Research.PrimitiveCRT.Model
import LeanProofs.Research.PrimitiveCRT.Arithmetic
import LeanProofs.Research.PrimitiveCRT.Chord

namespace LeanProofs.Research.PrimitiveCRT

private def zig (k i : Nat) : Nat :=
  if 2*i < k then 2*i else 2*(k-i)-1

private theorem zig_lt {k i : Nat} (h : i < k) : zig k i < k := by
  unfold zig
  split <;> omega

private theorem zig_inj {k i j : Nat} (hi : i < k) (hj : j < k)
    (e : zig k i = zig k j) : i = j := by
  unfold zig at e
  split at e <;> split at e <;> omega

private def lower (k i : Nat) : Nat :=
  if 2*(i+1) < k then 2*i else if 2*i < k then k-2 else 2*(k-i-1)-1

private theorem lower_inj {k i j : Nat} (hk : 3 ≤ k)
    (hi : i+1 < k) (hj : j+1 < k) (e : lower k i = lower k j) : i = j := by
  unfold lower at e
  split at e <;> (try split at e) <;> (try split at e) <;> (try split at e) <;> omega

private theorem lower_lt {k i : Nat} (hk : 3 ≤ k) (hi : i+1 < k) : lower k i + 1 < k := by
  unfold lower
  split <;> (try split) <;> omega

private def width (k i : Nat) : Nat :=
  if 2*i < k ∧ k ≤ 2*(i+1) then 1 else 2

private theorem width_eq {k i : Nat} : width k i = 1 ∨ width k i = 2 := by
  unfold width
  split <;> simp

private theorem chord_lower {k i : Nat} (hk : 3 ≤ k) (hi : i+1 < k)
    (hw : width k i = 2) : lower k i + 2 < k := by
  unfold lower width at *
  split at hw <;> split <;> (try split) <;> omega

private theorem zig_edge {k i : Nat} (hk : 3 ≤ k) (hi : i+1 < k) :
    (zig k i = lower k i ∧ zig k (i+1) = lower k i + width k i) ∨
    (zig k (i+1) = lower k i ∧ zig k i = lower k i + width k i) := by
  unfold zig lower width
  by_cases h : 2*i < k <;> by_cases h' : 2*(i+1) < k <;>
    simp [h, h', show (k ≤ 2*(i+1)) ↔ ¬2*(i+1)<k by omega] <;> omega

private theorem zig_close {k i : Nat} (hk : 3 ≤ k) (hi : i + 1 = k) :
    zig k i = 1 ∧ zig k 0 = 0 := by
  unfold zig
  split <;> split <;> omega

private def runLift {p q r k : Nat} (hpq : p < q) (hk : 3 ≤ k)
    (row : Nat → Nat) (bounded : ∀ t, row t < p)
    (distinct : ∀ a b, a < k → b < k → row a = row b → a = b)
    (shift : ∀ t d, (row t + d*q) % p = row (t+d))
    (marks : ∀ t, t+2 < k → row t < r) : SiteCycle p q (2*q+r) k := by
  let low (i : Fin k) := if i.val+1 = k then 0 else lower k i.val
  let gap (i : Fin k) := if i.val+1 = k then 1 else width k i.val
  let base (i : Fin k) := if i.val+1 = k then row 0 + p else row (low i)
  let high (i : Fin k) := base i + gap i * q
  let vertex (i : Fin k) := zig k i.val
  have edge (i : Fin k) :
      (vertex i = low i ∧ vertex (next (by omega) i) = low i + gap i) ∨
      (vertex (next (by omega) i) = low i ∧ vertex i = low i + gap i) := by
    have hi := i.isLt
    by_cases h : i.val+1 = k
    · have he := zig_close hk h
      right
      simpa [vertex, next, low, gap, h] using And.intro he.2 he.1
    · have hi' : i.val+1 < k := by omega
      simpa [vertex, low, gap, next, h, Nat.mod_eq_of_lt hi'] using zig_edge hk hi'
  have gapPos (i : Fin k) : 0 < gap i := by
    rcases width_eq (k := k) (i := i.val) with hw | hw <;> by_cases he : i.val+1 = k <;> simp [gap, he, hw]
  have budget (i : Fin k) : high i < 2*q+r := by
    have hi := i.isLt
    by_cases h : i.val+1 = k
    · have h0 := marks 0 (by omega)
      simp [high, base, gap, h]
      omega
    · have bound := bounded (low i)
      rcases width_eq (k := k) (i := i.val) with hw | hw
      · simp [high, base, gap, h, hw]; omega
      · have mark := marks (lower k i.val) (chord_lower hk (by omega) hw)
        simp [high, base, gap, low, h, hw]; omega
  have col (i : Fin k) : high i % q = base i % q := by simp [high]
  have baseRow (i : Fin k) : base i % p = row (low i) := by
    have h0 := bounded 0
    have hb := bounded (low i)
    by_cases h : i.val+1 = k
    · simp [base, low, h, Nat.mod_eq_of_lt h0]
    · simp [base, h, Nat.mod_eq_of_lt hb]
  have highRow (i : Fin k) : high i % p = row (low i + gap i) := by
    rw [← shift]
    change (base i + gap i*q)%p = _
    rw [← Nat.mod_add_mod, baseRow]
  have exceptional (j : Fin k) (hj : j.val+1 < k) :
      (row 0 + p) % q ≠ row (low j) := by
    intro e
    have h0 := bounded 0
    have hjb := bounded (low j)
    by_cases h : row 0 + p < q
    · rw [Nat.mod_eq_of_lt h] at e
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ row 0 + p),
          Nat.mod_eq_of_lt (by omega : row 0 + p - q < q)] at e
      have ee : row (low j) + q = row 0 + p := by omega
      have rr := shift (low j) 1
      simp only [Nat.one_mul, ee, Nat.add_mod_right, Nat.mod_eq_of_lt h0] at rr
      have hh : low j + 1 < k := by simp [low, show j.val+1 ≠ k by omega]; exact lower_lt hk hj
      have := distinct 0 (low j + 1) (by omega) hh rr
      omega
  have baseInj (i j : Fin k) (e : base i % q = base j % q) : i = j := by
    have hi := i.isLt
    have hj := j.isLt
    have bi : row (low i) < q := Nat.lt_trans (bounded _) hpq
    have bj : row (low j) < q := Nat.lt_trans (bounded _) hpq
    apply Fin.ext
    by_cases ci : i.val+1 = k <;> by_cases cj : j.val+1 = k
    · omega
    · simp [base, ci, cj, Nat.mod_eq_of_lt bj] at e
      exact False.elim (exceptional j (by omega) e)
    · simp [base, ci, cj, Nat.mod_eq_of_lt bi] at e
      exact False.elim (exceptional i (by omega) e.symm)
    · simp only [base, ite_eq_right ci, ite_eq_right cj, Nat.mod_eq_of_lt bi, Nat.mod_eq_of_lt bj] at e
      simp only [low, ite_eq_right ci, ite_eq_right cj] at e
      exact lower_inj hk (by omega) (by omega)
        (distinct _ _ (by have := lower_lt hk (i := i.val) (by omega); omega)
          (by have := lower_lt hk (i := j.val) (by omega); omega) e)
  let A (i : Fin k) := if vertex i = low i then base i else high i
  let B (i : Fin k) := if vertex i = low i then high i else base i
  have rowA (i : Fin k) : A i % p = row (vertex i) := by
    dsimp only [A]; split <;> rename_i h
    · rw [baseRow, h]
    · exact (highRow i).trans (congrArg row ((edge i).resolve_left (fun he => h he.1)).2.symm)
  have rowB (i : Fin k) : B i % p = row (vertex (next (by omega) i)) := by
    dsimp only [B]; split <;> rename_i h
    · have he := (edge i).resolve_right (fun e => by have := e.2; have := gapPos i; omega)
      rw [highRow, he.2]
    · rw [baseRow, ((edge i).resolve_left (fun he => h he.1)).1]
  have colA (i : Fin k) : A i % q = base i % q := by dsimp only [A]; split <;> simp [col]
  have colB (i : Fin k) : B i % q = base i % q := by dsimp only [B]; split <;> simp [col]
  have baseBound (i : Fin k) : base i < 2*q+r := Nat.lt_of_le_of_lt (Nat.le_add_right ..) (budget i)
  refine ⟨by omega, A, B, ?_, ?_, fun i => (colA i).trans (colB i).symm,
    fun i => (rowB i).trans (rowA _).symm, ?_, ?_⟩
  · intro i; dsimp only [A]; split <;> first | exact baseBound i | exact budget i
  · intro i; dsimp only [B]; split <;> first | exact baseBound i | exact budget i
  · intro i j e
    rw [rowA, rowA] at e
    apply Fin.ext
    exact zig_inj i.isLt j.isLt (distinct _ _ (zig_lt i.isLt) (zig_lt j.isLt) e)
  · intro i j e; exact baseInj i j ((colA i).symm.trans (e.trans (colA j)))

open _root_.PrimitiveCRT.Chord

theorem run_lift {p q r k : Nat} (co : Nat.Coprime p q) (hpq : p < q)
    (hk : 3 ≤ k) (hkp : k ≤ p)
    (h : Run (fun x : Fin p => row p q x.val < r) (k-2)) :
    Nonempty (SiteCycle p q (2*q+r) k) := by
  obtain ⟨s, mark⟩ := h
  refine ⟨runLift hpq hk (fun t => row p q (s.val+t))
    (fun _ => Nat.mod_lt _ (by omega)) (fun _ _ ha hb => row_shift_inj co (by omega) (by omega))
    (fun t d => ?_) (fun t ht => ?_)⟩
  · rw [← row_add, Nat.add_assoc]
  · have hh := mark t (by omega)
    change row p q ((s.val+t)%p) < r at hh
    simpa [row_mod] using hh

private theorem nearest_kept {k p : Nat} (hk : 1 < k) (v : Fin k → Fin p)
    (mono : ∀ i j, i.val < j.val → (v i).val < (v j).val)
    (i j : Fin k) (ne : j ≠ i) :
    coordinate (v i) (v (next (by omega) i)) ≤ coordinate (v i) (v j) := by
  have hi := i.isLt
  have hj := j.isLt
  have hp := (v i).isLt
  have hc := (v j).isLt
  let z := next (show 0 < k by omega) i
  change coordinate (v i) (v z) ≤ _
  have hb := (v z).isLt
  have jni : j.val ≠ i.val := fun e => ne (Fin.ext e)
  have weak (a b : Fin k) (h : a.val ≤ b.val) : (v a).val ≤ (v b).val := by
    rcases Nat.eq_or_lt_of_le h with e | lt
    · exact Nat.le_of_eq (congrArg (fun x => (v x).val) (Fin.ext e))
    · exact Nat.le_of_lt (mono _ _ lt)
  by_cases h : i.val+1 < k
  · have iz : z.val = i.val+1 := Nat.mod_eq_of_lt h
    have ab := mono i z (by omega)
    by_cases ji : i.val < j.val
    · have bc := weak z j (by omega)
      unfold coordinate
      split <;> split <;> omega
    · have ca := mono j i (by omega)
      unfold coordinate
      split <;> split <;> omega
  · have iz : z.val = 0 := by simp [z, next, show i.val+1=k by omega]
    have ba := mono z i (by omega)
    have ca := mono j i (by omega)
    have bc := weak z j (by omega)
    unfold coordinate
    split <;> split <;> omega

private theorem advance_one_inj {p : Nat} {x y : Fin p}
    (h : advance x 1 = advance y 1) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  have hw (u : Fin p) : (advance u 1).val = if u.val+1 < p then u.val+1 else 0 := by
    have hu := u.isLt
    split <;> rename_i hh
    · exact Nat.mod_eq_of_lt hh
    · simp [advance, show u.val+1=p by omega]
  have e := congrArg Fin.val h
  rw [hw, hw] at e
  apply Fin.ext
  split at e <;> split at e <;> omega

theorem separated_forward_cycle {p k : Nat} (hk : 3 ≤ k) (hkp : k ≤ p)
    {marked : Fin p → Prop} (h : Separated marked (p-k)) :
    ∃ v : Fin k → Fin p, (∀ i j, v i = v j → i = j) ∧
      ∀ i, Forward marked (v i) (v (next (by omega) i)) := by
  obtain ⟨omitted, unique, size, isolated⟩ := h
  let allRows := List.finRange p
  let kept := allRows.filter (fun x => decide (x ∉ omitted))
  let removed := allRows.filter (fun x => !decide (x ∉ omitted))
  have kept_iff (x : Fin p) : x ∈ kept ↔ x ∉ omitted := by simp [kept, allRows, List.mem_finRange]
  have removed_iff (x : Fin p) : x ∈ removed ↔ x ∈ omitted := by
    simp [removed, allRows, List.mem_finRange]
  have lr : removed.length = omitted.length := by
    apply Nat.le_antisymm
    · exact List.Nodup.length_le_of_subset (show removed.Nodup from (List.nodup_finRange p).filter _) (fun x hx => (removed_iff x).mp hx)
    · exact unique.length_le_of_subset (fun x hx => (removed_iff x).mpr hx)
  have lk : kept.length = k := by
    have eq := (List.filter_append_perm (fun x => decide (x ∉ omitted)) allRows).length_eq
    change (kept ++ removed).length = allRows.length at eq
    simp [allRows, lr, size] at eq
    omega
  let v (i : Fin k) : Fin p := kept[i.val]'(by rw [lk]; exact i.isLt)
  have ascending : kept.Pairwise (fun a b => a.val < b.val) := by
    apply List.Pairwise.filter
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa [allRows, List.getElem_finRange] using hij
  have mono (i j : Fin k) (hij : i.val < j.val) : (v i).val < (v j).val :=
    List.pairwise_iff_getElem.mp ascending i.val j.val _ _ hij
  have inj (i j : Fin k) (e : v i = v j) : i = j := by
    by_cases lt : i.val < j.val
    · have := mono i j lt; rw [e] at this; omega
    by_cases gt : j.val < i.val
    · have := mono j i gt; rw [e] at this; omega
    exact Fin.ext (by omega)
  refine ⟨v, inj, ?_⟩
  intro i
  let a := v i
  let b := v (next (show 0 < k by omega) i)
  have nb : b ≠ a := by
    intro e
    have hi := i.isLt
    have e' := congrArg Fin.val (inj _ _ e)
    change (i.val+1)%k = i.val at e'
    by_cases hlt : i.val+1 < k
    · rw [Nat.mod_eq_of_lt hlt] at e'; omega
    · simp [show i.val+1=k by omega] at e'; omega
  have bkept : b ∉ omitted := (kept_iff b).mp (List.getElem_mem _)
  have distPos : 0 < coordinate a b := by
    have ha := a.isLt; have hb := b.isLt
    have nval : a.val ≠ b.val := fun h => nb (Fin.ext h.symm)
    unfold coordinate; split <;> omega
  have distance {d : Nat} (hd : 0 < d) (hdp : d < p) (hdkept : advance a d ∉ omitted) :
      coordinate a b ≤ d := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((kept_iff _).mpr hdkept)
    let j' : Fin k := ⟨j, by omega⟩
    have hh : v j' = advance a d := eq
    have hne : j' ≠ i := by
      intro he
      have e : advance a d = a := by simpa [he, a] using hh.symm
      have cc := coordinate_advance a hdp
      rw [e] at cc
      simp [coordinate] at cc
      omega
    have near := nearest_kept (by omega) v mono i j' hne
    change coordinate a b ≤ coordinate a (v j') at near
    rwa [hh, coordinate_advance _ hdp] at near
  have realization {d : Nat} (e : coordinate a b = d) : b = advance a d :=
    e ▸ (advance_coordinate a b).symm
  by_cases skip : advance a 1 ∈ omitted
  · obtain ⟨⟨x,mark,ex⟩, after⟩ := isolated _ skip
    have m : marked a := advance_one_inj ex ▸ mark
    have aft : advance a 2 ∉ omitted := by simpa [advance_add] using after
    have hi := distance (by omega : 0 < 2) (by omega) aft
    have notone : coordinate a b ≠ 1 := fun he => bkept (realization he ▸ skip)
    exact Or.inr ⟨m, realization (by omega)⟩
  · have hi := distance (by omega : 0 < 1) (by omega) skip
    exact Or.inl (realization (by omega))

theorem separated_lift {p q r k : Nat} (co : Nat.Coprime p q) (hpq : p < q)
    (hk : 3 ≤ k) (hkp : k ≤ p)
    (h : Separated (fun x : Fin p => row p q x.val < r) (p-k)) :
    Nonempty (SiteCycle p q (2*q+r) k) := by
  obtain ⟨v, inj, edges⟩ := separated_forward_cycle hk hkp h
  let A (i : Fin k) := row p q (v i).val
  let jump (i : Fin k) := if v (next (by omega) i) = advance (v i) 1 then 1 else 2
  let B (i : Fin k) := A i + jump i*q
  have bound (i : Fin k) : A i < p := Nat.mod_lt _ (by omega)
  have step (i : Fin k) : v (next (by omega) i) = advance (v i) (jump i) := by
    dsimp only [jump]
    split <;> rename_i e
    · exact e
    · exact ((edges i).resolve_left e).2
  have bin (i : Fin k) : B i < 2*q+r := by
    dsimp only [B, jump]
    split <;> rename_i e
    · simp; have := bound i; omega
    · have hh : A i < r := ((edges i).resolve_left e).1
      omega
  have colA (i : Fin k) : A i % q = A i := Nat.mod_eq_of_lt (Nat.lt_trans (bound _) hpq)
  have rowA (i : Fin k) : A i % p = A i := Nat.mod_eq_of_lt (bound _)
  have oneToOne (i j : Fin k) (e : A i = A j) : i = j :=
    inj _ _ (Fin.ext (row_inj co (v i).isLt (v j).isLt e))
  refine ⟨⟨by omega, A, B, fun i => by have := bound i; omega, bin, ?_, ?_, ?_, ?_⟩⟩
  · intro i; simp [B]
  · intro i
    rw [rowA]
    change (row p q (v i).val + jump i * q)%p = row p q (v (next _ i)).val
    rw [← row_add, step]
    exact (row_mod ..).symm
  · intro i j e
    exact oneToOne _ _ ((rowA i).symm.trans (e.trans (rowA _)))
  · intro i j e
    exact oneToOne _ _ ((colA i).symm.trans (e.trans (colA _)))

theorem run_edge_cycle {p k : Nat} (hk : 3 ≤ k) (hkp : k ≤ p)
    {marked : Fin p → Prop} (h : Run marked (k-2)) :
    ∃ v : Fin k → Fin p, (∀ i j, v i = v j → i = j) ∧
      ∀ i, Edge marked (v i) (v (next (by omega) i)) := by
  obtain ⟨s, mark⟩ := h
  let v (i : Fin k) := advance s (zig k i.val)
  have step (a d : Nat) (gap : d = 1 ∨ (d = 2 ∧ a+2 < k)) :
      Forward marked (advance s a) (advance s (a+d)) := by
    rcases gap with rfl | ⟨rfl,ha⟩
    · exact Or.inl (advance_add ..).symm
    · exact Or.inr ⟨mark _ (by omega), (advance_add ..).symm⟩
  refine ⟨v, ?_, ?_⟩
  · intro i j e
    have a := zig_lt i.isLt
    have b := zig_lt j.isLt
    have eq := congrArg (coordinate s) e
    change coordinate s (advance s _) = coordinate s (advance s _) at eq
    rw [coordinate_advance _ (by omega), coordinate_advance _ (by omega)] at eq
    exact Fin.ext (zig_inj i.isLt j.isLt eq)
  · intro i
    have hi := i.isLt
    by_cases close : i.val+1 = k
    · have zc := zig_close hk close
      right
      simpa [v, next, close, zc.1, zc.2] using step 0 1 (Or.inl rfl)
    · have hin : i.val+1 < k := by omega
      have gap : width k i.val = 1 ∨ width k i.val = 2 ∧ lower k i.val+2 < k :=
        (width_eq (k := k) (i := i.val)).imp_right (fun e => ⟨e,chord_lower hk hin e⟩)
      change Edge marked (advance s (zig k i.val)) (advance s (zig k ((i.val+1)%k)))
      rw [Nat.mod_eq_of_lt hin]
      rcases zig_edge hk hin with he | he
      · rw [he.1,he.2]
        exact Or.inl (step _ _ gap)
      · rw [he.1,he.2]
        exact Or.inr (step _ _ gap)

end LeanProofs.Research.PrimitiveCRT
