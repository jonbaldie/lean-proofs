import LeanProofs.Results.TripleMoveReachability.GraphOrder
import LeanProofs.Results.TripleMoveReachability.GraphRounding
import LeanProofs.Results.TripleMoveReachability.OrderedSchedule

namespace LeanProofs.TripleMoves.GraphSchedule

open GraphOrder GraphTie

variable {n : Nat}

private def slot (v : Fin n) : Nat := v.val + 2

private def vertex (i : Nat) (lo : 2 ≤ i) (hi : i < n + 2) : Fin n :=
  ⟨i - 2, by omega⟩

private theorem slot_vertex (lo : 2 ≤ i) (hi : i < n + 2) : slot (vertex i lo hi) = i := by
  simp [slot, vertex, Nat.sub_add_cancel lo]

private theorem slot_injective {v w : Fin n} (h : slot v = slot w) : v = w := by
  apply Fin.ext
  unfold slot at h
  omega

private def extend (fallback : α) (f : Fin n → α) (i : Nat) : α :=
  if h : 2 ≤ i ∧ i < n + 2 then f (vertex i h.1 h.2) else fallback

private def restrict (q : Nat → α) (v : Fin n) : α := q (slot v)

@[simp] private theorem extend_slot (fallback : α) (f : Fin n → α) (v : Fin n) :
    extend fallback f (slot v) = f v := by
  have hv := v.isLt
  have h : 2 ≤ slot v ∧ slot v < n + 2 := by unfold slot; omega
  rw [extend, dite_eq_left h]
  congr 1

@[simp] private theorem restrict_extend (fallback : α) (f : Fin n → α) :
    restrict (extend fallback f) = f := funext (extend_slot fallback f)

private theorem extend_padded (c : Fin n → Int) : Padded (n + 2) (extend 0 c) := by
  intro i hi
  simp [extend, show ¬ (2 ≤ i ∧ i < n + 2) by omega]

private def tieKey (c : Nat → Int) (rank : Nat → Nat) (i : Nat) : Int :=
  if c i < 0 then -(rank i : Int) else rank i

private def VisitLE (c : Nat → Int) (rank : Nat → Nat) (i j : Nat) : Prop :=
  (c i < 0 ∧ 0 ≤ c j) ∨
    ((c i < 0 ↔ c j < 0) ∧ (c j < c i ∨ c i = c j ∧
      (tieKey c rank i < tieKey c rank j ∨ tieKey c rank i = tieKey c rank j ∧ i ≤ j)))

private instance (c : Nat → Int) (rank : Nat → Nat) (i j : Nat) :
    Decidable (VisitLE c rank i j) := by
  unfold VisitLE
  infer_instance

private theorem visit_trans (h : VisitLE c rank i j) (h' : VisitLE c rank j k) :
    VisitLE c rank i k := by
  unfold VisitLE at *
  omega

private theorem visit_total (c : Nat → Int) (rank : Nat → Nat) (i j : Nat) :
    VisitLE c rank i j ∨ VisitLE c rank j i := by
  unfold VisitLE
  omega

private def visitOrder (c : Fin n → Int) (rank : Fin n → Nat) : List Nat :=
  (List.range (n + 2)).mergeSort fun i j => decide (VisitLE (extend 0 c) (extend 0 rank) i j)

private theorem visit_mem (c : Fin n → Int) (rank : Fin n → Nat) (i : Nat) :
    i ∈ visitOrder c rank ↔ i < n + 2 := by simp [visitOrder]

private theorem visit_nodup (c : Fin n → Int) (rank : Fin n → Nat) :
    (visitOrder c rank).Nodup :=
  (List.mergeSort_perm ..).nodup_iff.mpr List.nodup_range

private theorem before_visit {c : Fin n → Int} {rank : Fin n → Nat} {v w : Fin n}
    (h : Before c rank v w) : (visitOrder c rank).idxOf (slot v) <
      (visitOrder c rank).idxOf (slot w) := by
  let order := visitOrder c rank
  have hpair : order.Pairwise (fun i j => decide (VisitLE (extend 0 c) (extend 0 rank) i j)) :=
    List.pairwise_mergeSort
      (fun _ _ _ a b => by simpa using visit_trans (of_decide_eq_true a) (of_decide_eq_true b))
      (fun i j => by simpa using visit_total (extend 0 c) (extend 0 rank) i j) _
  have hmem (u : Fin n) : order.idxOf (slot u) < order.length :=
    List.idxOf_lt_length_of_mem ((visit_mem c rank _).mpr (by
      have := u.isLt
      unfold slot
      omega))
  have e (u : Fin n) : order[order.idxOf (slot u)]? = some (slot u) := by
    rw [List.getElem?_eq_getElem (hmem u), List.getElem_idxOf]
  have hn : ¬ VisitLE (extend 0 c) (extend 0 rank) (slot w) (slot v) := by
    unfold Before at h
    unfold VisitLE tieKey
    simp only [extend_slot]
    split <;> split <;> omega
  change order.idxOf (slot v) < order.idxOf (slot w)
  apply Classical.byContradiction
  intro hlt
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hlt) with he | he
  · have ew := e w
    rw [he, e v] at ew
    have hwv : w = v := slot_injective (Option.some.inj ew).symm
    subst w
    exact hn ((visit_total _ _ _ _).elim id id)
  · have hh := hpair.rel_getElem_of_lt (hmem w) (hmem v) he
    rw [List.getElem_idxOf, List.getElem_idxOf] at hh
    exact hn (of_decide_eq_true hh)

private def Allowed (G : Graph n) (c : Fin n → Int) (rank : Fin n → Nat)
    (q : Nat → Int) : Prop := G.Supported (restrict q) ∧ RoundedPrefix c rank (restrict q)

private theorem ordered_allowed (G : Graph n) {c : Fin n → Int} (hc : G.Supported c)
    (rank : Fin n → Nat) (g : Grid (extend 0 c)) (t : Nat) (ht : t ≤ g.last) (cut : Nat) :
    Allowed G c rank (g.orderedState (visitOrder c rank) t cut) := by
  let order := visitOrder c rank
  have hzero (v : Fin n) (hv : c v = 0) :
      restrict (g.orderedState order t cut) v = 0 :=
    g.orderedState_zero_at order t cut (slot v) (by simpa using hv)
  refine ⟨fun v hv => hzero v (hc v hv), ?_⟩
  change RoundedPrefix c rank (restrict (g.orderedState order t cut))
  by_cases h₀ : t = 0
  · subst t
    rw [g.ordered_zero]
    exact .inl rfl
  by_cases h₁ : t = g.last
  · subst t
    rw [g.ordered_last, restrict_extend]
    exact .inr (.inl rfl)
  let done_ (v : Fin n) := order.idxOf (slot v) < cut
  refine .inr (.inr ⟨g.last, t, done_, by omega, by omega, ?_, ?_⟩)
  · intro a b hab hb
    exact Nat.lt_trans (before_visit hab) hb
  · intro v
    refine ⟨hzero v, ?_⟩
    by_cases hz : c v = 0
    · have hD := g.last_pos
      simp [hz, hzero v hz, show (0 : Int) ≠ (g.last : Int) by omega,
        show (0 : Int) ≠ -(g.last : Int) by omega]
    · have hhigh : (if 0 < c v then done_ v else ¬ done_ v) ↔ High c done_ v := by
        by_cases hpos : 0 < c v
        · simp [GraphTie.High, hpos, show ¬ c v < 0 by omega]
        · simp [GraphTie.High, hpos, show c v < 0 by omega]
      simpa only [restrict, Grid.orderedState, extend_slot, hhigh] using
        BufferSafety.signedRound_bounds (g.last : Int) (g.period (slot v)) (t : Int)
          (extend 0 c (slot v)) (done_ v) (by omega) (g.period_pos _) (g.scale _)

private theorem path_moves {G : Graph n} {c : Fin n → Int} {rank : Fin n → Nat}
    (path : CoeffPath (Allowed G c rank) (n + 2) k p r) :
    ∃ moves : List (Move n), moves.length = k ∧ (∀ m ∈ moves, G.active m.1 = true) ∧
      (fun v => restrict p v + net moves v) = restrict r ∧
      ∀ j ≤ moves.length, let q := fun v => restrict p v + net (moves.take j) v
        G.Supported q ∧ RoundedPrefix c rank q := by
  induction path with
  | refl hp =>
    refine ⟨[], rfl, by simp, ?_, ?_⟩
    · simp [net]
    · intro j _
      simpa [net, Allowed] using hp
  | @step p site s q k r hp lo hi hu update _ ih =>
    obtain ⟨ms, hlen, hactive, hnet, hpref⟩ := ih
    let w := vertex site lo hi
    let m : Move n := (w, decide (s = 1))
    have hs : slot w = site := slot_vertex lo hi
    have hslot (v : Fin n) : slot v = site ↔ v = w := by
      rw [← hs]
      exact ⟨slot_injective, congrArg slot⟩
    have hupdate (v : Fin n) : restrict q v = restrict p v + (if v = w then s else 0) := by
      simpa only [restrict, impulse, hslot] using update (slot v)
    have hq : G.Supported (restrict q) := by
      simpa [net] using (hpref 0 (Nat.zero_le _)).1
    have hshift (xs : List (Move n)) :
        (fun v => restrict p v + net (m :: xs) v) = (fun v => restrict q v + net xs v) := by
      funext v
      rw [hupdate]
      change restrict p v + ((if decide (s = 1) then (1 : Int) else -1) *
        indicator (fun a => a == w) v + net xs v) = _
      rcases hu with h | h <;> by_cases he : v = w <;> simp [h, indicator, he, Int.add_assoc]
    refine ⟨m :: ms, by simp [hlen], ?_, hshift ms |>.trans hnet, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · change G.active w = true
        cases hw : G.active w with
        | true => rfl
        | false =>
          have hz := hupdate w
          simp [hp.1 w hw, hq w hw] at hz
          omega
      · exact hactive a ha
    · intro j hj
      cases j with
      | zero => simpa [net, Allowed] using hp
      | succ j =>
        simp only [List.take_succ_cons, hshift]
        exact hpref j (by simpa using hj)

private theorem mass_restrict (q : Nat → Int) (h₀ : q 0 = 0) (h₁ : q 1 = 0) :
    (mass q (n + 2) : Int) = scriptMass (restrict (n := n) q) := by
  induction n with
  | zero => simp [mass, scriptMass, h₀, h₁]
  | succ n ih =>
    change (mass q (n + 2 + 1) : Int) = _
    rw [mass, Int.natCast_add, ih]
    simp only [scriptMass]
    rw [List.finRange_succ_last (n := n), List.map_append, List.sum_append]
    simp [List.map_map, restrict, slot, Function.comp_def]

/-- Every supported script on a grounded graph has a shortest signed firing list
whose prefixes follow nearest-integer rounding with the prescribed tie priority.
Equal ranks are resolved by vertex index. -/
theorem exists_shortest_rounded_prefix (G : Graph n) (hg : G.Grounded)
    {c : Fin n → Int} (hc : G.Supported c) (rank : Fin n → Nat) :
    ∃ moves, Shortest G (G.load c) moves ∧
      ∀ k ≤ moves.length, RoundedPrefix c rank (net (moves.take k)) := by
  have hd := extend_padded c
  obtain ⟨g⟩ := grid_exists hd
  have path := g.ordered_schedule hd (visitOrder c rank) (visit_nodup c rank) (visit_mem c rank)
    (Allowed G c rank) (ordered_allowed G hc rank g)
  obtain ⟨moves, hlen, hactive, hnet, hpref⟩ := path_moves path
  have hfinal : net moves = c := by simpa [restrict] using hnet
  have hm : (moves.length : Int) = scriptMass c := by
    rw [hlen, mass_restrict (extend 0 c) (hd _ (.inl (by omega))) (hd _ (.inl (by omega))),
      restrict_extend]
  refine ⟨moves, (shortest_iff_realizes_and_mass G hg hc moves).mpr ⟨⟨hactive, ?_⟩, hm⟩, ?_⟩
  · intro v
    rw [hfinal]
  · intro k hk
    simpa [restrict] using (hpref k hk).2

end LeanProofs.TripleMoves.GraphSchedule
