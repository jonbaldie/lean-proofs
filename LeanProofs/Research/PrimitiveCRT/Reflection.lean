import LeanProofs.Research.PrimitiveCRT.Threshold
import LeanProofs.Research.PrimitiveCRT.Consecutive

namespace LeanProofs.Research.PrimitiveCRT

open _root_.PrimitiveCRT.Chord

private theorem rotate_step {p : Nat} (s x : Fin p) (d : Nat) :
    advance s (advance x d).val = advance (advance s x.val) d := by
  rw [advance_add]
  apply Fin.ext
  simp [advance, Nat.add_mod_mod]

private theorem rotation {p : Nat} {a b : Fin p → Prop} (s : Fin p)
    (marks : ∀ x, a x → b (advance s x.val)) (h : Run a t ∨ Separated a u) :
    Run b t ∨ Separated b u := by
  have inj (x y : Fin p) (e : advance s x.val = advance s y.val) : x = y := by
    have := congrArg (coordinate s) e
    rw [coordinate_advance _ x.isLt, coordinate_advance _ y.isLt] at this
    exact Fin.ext this
  rcases h with ⟨start,run⟩ | ⟨os,nd,len,sep⟩
  · left
    refine ⟨advance s start.val, fun j hj => ?_⟩
    rw [← rotate_step]
    exact marks _ (run j hj)
  · right
    refine ⟨os.map (fun x => advance s x.val),
      List.Pairwise.map _ (fun x y ne he => ne (inj x y he)) nd, by simpa using len, ?_⟩
    intro y hy
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨x,hx,ex⟩,next⟩ := sep o ho
    refine ⟨⟨advance s x.val,marks _ hx,by rw [← rotate_step,ex]⟩,?_⟩
    intro bad
    obtain ⟨z,hz,ez⟩ := List.mem_map.mp bad
    rw [← rotate_step] at ez
    exact next (inj _ _ ez ▸ hz)

private theorem residue_sum {p q q' : Nat} (opp : (q+q')%p = 0) (s x : Fin p) :
    (row p q x.val + row p q' (advance s x.val).val)%p = row p q' s.val := by
  change (row p q x.val + row p q' ((s.val+x.val)%p))%p = _
  rw [row_mod]
  unfold row
  rw [Nat.mod_add_mod,Nat.add_mod_mod, show x.val*q+(s.val+x.val)*q' =
    s.val*q'+x.val*(q+q') by simp [Nat.mul_add,Nat.add_mul,Nat.add_left_comm]]
  have hz : (x.val*(q+q'))%p = 0 := by rw [Nat.mul_mod,opp]; simp
  rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod]

private theorem transfer {p q q' r k : Nat} (hp : 0 < p) (co : p.Coprime q')
    (opp : (q+q')%p = 0) (hr : r ≤ p) :
    criterion p q r k → criterion p q' r k := by
  obtain ⟨s, hs⟩ := row_surj co (show r-1 < p by omega)
  apply rotation s
  intro x hx
  change row p q x.val < r at hx
  change row p q' (advance s x.val).val < r
  have bound := Nat.mod_lt ((advance s x.val).val*q') hp
  change row p q' (advance s x.val).val < p at bound
  have eq := residue_sum opp s x
  rw [hs] at eq
  by_cases h : row p q x.val + row p q' (advance s x.val).val < p
  · rw [Nat.mod_eq_of_lt h] at eq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq; omega

/-- Negating the step modulo p preserves the offset of every first collision. -/
theorem reflectedOffset {p q q' k : Nat} (hp : 2 ≤ p)
    (co : p.Coprime q) (co' : p.Coprime q') (opp : (q+q')%p = 0) :
    firstOffset p q k = firstOffset p q' k := by
  obtain ⟨h,hits,least⟩ := firstOffset_spec (q := q) (k := k) hp
  obtain ⟨h',hits',least'⟩ := firstOffset_spec (q := q') (k := k) hp
  apply Nat.le_antisymm
  · exact least _ h' (transfer (by omega) co (by rwa [Nat.add_comm]) h' hits')
  · exact least' _ h (transfer (by omega) co' opp h hits)

/-- Closed first horizon for every pair with q congruent to minus one modulo p. -/
theorem negativeUnitHorizon {p q n k : Nat} (co : p.Coprime q) (hpq : p < q)
    (hq : (q+1)%p = 0) (hk : 3 ≤ k) (hkp : k < p) :
    HasPrimitive p q n k ↔ 2*q + min (k-2) (2*(p-k)-1) ≤ n := by
  rw [firstHorizon co hpq hk hkp, reflectedOffset (by omega) co (q' := 1) (by simp) hq]
  have h1 : 1%p = 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨bound,hit,least⟩ := firstOffset_spec (q := 1) (k := k) (by omega : 2 ≤ p)
  have m : min (k-2) (2*(p-k)-1) ≤ p :=
    Nat.le_trans (Nat.min_le_left ..) (by omega)
  have eq := Nat.le_antisymm (least _ m ((consecutive_criterion h1 hk hkp m).mpr (Nat.le_refl _)))
    ((consecutive_criterion h1 hk hkp bound).mp hit)
  rw [eq]

end LeanProofs.Research.PrimitiveCRT
