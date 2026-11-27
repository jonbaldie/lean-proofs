import LeanProofs.Research.TwoOmissions.Basic

namespace TwoOmissions

variable {n : Nat}

private theorem boundary {H : Q n → Prop} (hh : ∃ x, H x) (hl : ∃ y, ¬ H y) :
    ∃ x, H x ∧ ¬ H (rot x 1) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x, hx⟩ := hh
  obtain ⟨y, hy⟩ := hl
  have closed (z : Q n) (hz : H z) : H (rot z 1) :=
    Classical.byContradiction (fun h => hn ⟨z, hz, h⟩)
  have all (k : Nat) : H (rot x k) := by
    induction k with
    | zero => simpa [rot_zero] using hx
    | succ k ih => simpa [rot_add] using closed _ ih
  have eqn : rot x (n - x.val + y.val) = y := by
    apply Fin.ext
    change (x.val + (n - x.val + y.val)) % n = y.val
    rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.add_comm,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  exact hy (eqn ▸ all _)

private noncomputable def live (H : Q n → Prop) := (List.finRange n).filter
  (fun x => @decide (¬ H x) (Classical.propDecidable _))

private theorem mem_live {H : Q n → Prop} {x : Q n} : x ∈ live H ↔ ¬ H x := by
  simp [live, List.mem_finRange]

private theorem live_nodup (H : Q n → Prop) : (live H).Nodup :=
  (List.nodup_finRange n).sublist (List.filter_sublist)

private theorem live_le (H : Q n → Prop) : (live H).length ≤ n := by
  simpa using (live_nodup H).length_le_of_subset (l₂ := List.finRange n)
    (fun x _ => List.mem_finRange x)

/-- The defect-one reachability criterion specialized to a directed cycle of unit edges. -/
theorem complete_of_unitEdge {A : Automaton n} (h : UnitEdge A) : Complete A := by
  classical
  obtain ⟨f, p, q, appendWord, hpq, miss, fp, fq, onto⟩ := h
  intro H hl
  generalize hd : n - (live H).length = d
  induction d using Nat.strongRecOn generalizing H with
  | ind d ih =>
    by_cases hh : ∃ x, H x
    · obtain ⟨i, hi, hs⟩ := boundary hh hl
      let g (x : Q n) := rot (f x) i.val
      let K (x : Q n) := H (g x)
      have next (u : Q n) (hu : (f u).val = 1) : g u = rot i 1 := by
        apply Fin.ext
        simp only [g, rot, hu, Nat.add_comm]
      have hq : ¬ K q := by change ¬ H (g q); rwa [next q fq]
      have gpq : g p = g q := (next p fp).trans (next q fq).symm
      have cover : live H ⊆ ((live K).erase q).map g := by
        intro y hy
        have hyl := mem_live.mp hy
        obtain ⟨z, rfl⟩ := rot_surj y i.val
        have hz : z.val ≠ 0 := by
          intro he
          have he' : rot z i.val = i := Fin.ext (by simp [rot, he, Nat.mod_eq_of_lt i.isLt])
          exact hyl (by rwa [he'])
        obtain ⟨x, hx⟩ := onto z hz
        have hg : g x = rot z i.val := congrArg (rot · i.val) hx
        obtain ⟨u, huq, hu⟩ : ∃ u, u ≠ q ∧ g u = rot z i.val := by
          by_cases he : x = q
          · subst x
            exact ⟨p, hpq, gpq.trans hg⟩
          · exact ⟨x, he, hg⟩
        apply List.mem_map.mpr
        exact ⟨u, (List.mem_erase_of_ne huq).2 (mem_live.2 (by
          change ¬ H (g u)
          rwa [hu])), hu⟩
      have strict := (live_nodup H).length_le_of_subset cover
      rw [List.length_map, List.length_erase_of_mem (mem_live.2 hq)] at strict
      have pos := List.length_pos_of_mem (mem_live.2 hq)
      have lim := live_le K
      obtain ⟨k, hk⟩ := ih (n - (live K).length) (by omega) K ⟨q, hq⟩ rfl
      obtain ⟨l, hw⟩ := appendWord hk
      refine ⟨_, rotateReach hw i.val ?_⟩
      intro y
      constructor
      · intro h x hx
        change H (rot (f x) i.val)
        rwa [hx]
      · intro h
        by_cases hz : y.val = 0
        · have e : rot y i.val = i := Fin.ext (by simp [rot, hz, Nat.mod_eq_of_lt i.isLt])
          rwa [e]
        · obtain ⟨x, hx⟩ := onto y hz
          have hK := h x hx
          change H (rot (f x) i.val) at hK
          rwa [hx] at hK
    · have he : H = empty := funext fun x => propext ⟨fun hx => hh ⟨x, hx⟩, False.elim⟩
      exact ⟨0, he ▸ Reach.start⟩

end TwoOmissions
