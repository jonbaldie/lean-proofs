import LeanProofs.Research.PrimitiveCRT.Projection

namespace LeanProofs.Research.PrimitiveCRT

open _root_.PrimitiveCRT.Chord

private theorem zeroAdvance {p : Nat} (hp : 0 < p) {d : Nat} (hd : d < p) :
    (advance (⟨0,hp⟩ : Fin p) d).val = d := by
  simp [advance, Nat.mod_eq_of_lt hd]

private theorem consecutive_run {p r t : Nat} (hp : 0 < p) (ht : t ≤ p) :
    Run (fun y : Fin p => y.val < r) t ↔ t ≤ r := by
  constructor
  · rintro ⟨s, marks⟩
    let image := (List.finRange t).map (fun i => (advance s i.val).val)
    have unique : image.Nodup := List.Pairwise.map _ (fun (i j : Fin t) ne he => ne (by
      have coord := congrArg (coordinate s) (Fin.ext he)
      rw [coordinate_advance _ (Nat.lt_of_lt_of_le i.isLt ht),
        coordinate_advance _ (Nat.lt_of_lt_of_le j.isLt ht)] at coord
      exact Fin.ext coord)) (List.nodup_finRange t)
    have bound := unique.length_le_of_subset (l₂ := List.range r) (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (marks _ i.isLt))
    simpa [image] using bound
  · intro hr
    refine ⟨⟨0,hp⟩, fun d hd => ?_⟩
    change (advance (⟨0,hp⟩ : Fin p) d).val < r
    rw [zeroAdvance hp (by omega)]
    omega

private theorem consecutive_packing {p r d : Nat} (hr : r < p) :
    Separated (fun x : Fin p => x.val < r) d ↔ 2*d ≤ r+1 := by
  constructor
  · rintro ⟨ys, nd, len, isolated⟩
    have bounds (y : Fin p) (hy : y ∈ ys) : 0 < y.val ∧ y.val ≤ r := by
      obtain ⟨⟨x, hx, rfl⟩,_⟩ := isolated _ hy
      change 0 < (x.val+1)%p ∧ (x.val+1)%p ≤ r
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    let sites := ys.map Fin.val
    let before := ys.map (fun y => y.val-1)
    have dsites : sites.Nodup :=
      List.Pairwise.map _ (fun _ _ ne eq => ne (Fin.ext eq)) nd
    have dbefore : before.Nodup := by
      apply List.nodup_iff_eq_of_getElem_eq.mpr
      intro i j hi hj eq
      simp only [before,List.length_map] at hi hj
      simp only [before,List.getElem_map] at eq
      have bi := bounds ys[i] (List.getElem_mem _)
      have bj := bounds ys[j] (List.getElem_mem _)
      exact nd.eq_of_getElem_eq hi hj (Fin.ext (by omega))
    have both : (sites ++ before).Nodup := List.nodup_append.mpr ⟨dsites, dbefore, by
      intro a ha b hb he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      have yb := bounds y hy
      have e : advance x 1 = y := by
        apply Fin.ext
        change (x.val+1)%p = y.val
        rw [show x.val+1 = y.val by omega, Nat.mod_eq_of_lt y.isLt]
      exact (isolated x hx).2 (e ▸ hy)⟩
    have bound := both.length_le_of_subset (l₂ := List.range (r+1)) (by
      intro x hx
      apply List.mem_range.mpr
      rcases List.mem_append.mp hx with hs | hb
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hs
        have := bounds y hy
        omega
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
        have := bounds y hy
        omega)
    simp [sites,before,len] at bound
    omega
  · intro room
    let y (i : Fin d) : Fin p := ⟨2*i.val+1,by have := i.isLt; omega⟩
    let ys := (List.finRange d).map y
    have nd : ys.Nodup := List.Pairwise.map _ (fun (i j : Fin d) ne eq => ne (by
      have e := congrArg Fin.val eq
      dsimp [y] at e
      exact Fin.ext (by omega))) (List.nodup_finRange d)
    refine ⟨ys,nd,by simp [ys],?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    have hi := i.isLt
    change (∃ x : Fin p, x.val < r ∧ advance x 1 = y i) ∧ advance (y i) 1 ∉ ys
    constructor
    · refine ⟨⟨2*i.val,by omega⟩,by dsimp; omega,Fin.ext ?_⟩
      exact Nat.mod_eq_of_lt (y i).isLt
    · intro h
      obtain ⟨j,_,ej⟩ := List.mem_map.mp h
      have e := congrArg Fin.val ej
      change 2*j.val+1 = (2*i.val+1+1)%p at e
      have byval := (y i).isLt
      change 2*i.val+1 < p at byval
      by_cases hp : 2*i.val+1+1 < p
      · rw [Nat.mod_eq_of_lt hp] at e; omega
      · rw [show 2*i.val+1+1 = p by omega, Nat.mod_self] at e; omega

/-- If q is one modulo p, both mechanisms have closed-form activation times. -/
theorem consecutive_criterion {p q r k : Nat} (hq : q % p = 1) (hk : 3 ≤ k)
    (hkp : k < p) (hr : r ≤ p) :
    (Run (marked p q r) (k-2) ∨ Separated (marked p q r) (p-k)) ↔
      min (k-2) (2*(p-k)-1) ≤ r := by
  have hm : marked p q r = fun x : Fin p => x.val < r := by
    funext x
    unfold marked row
    rw [Nat.mul_mod, hq, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
  rw [hm, consecutive_run (by omega) (by omega)]
  by_cases lt : r < p
  · rw [consecutive_packing lt]
    omega
  · have enough : k-2 ≤ r := by omega
    exact ⟨fun _ => Nat.le_trans (Nat.min_le_left ..) enough,fun _ => Or.inl enough⟩

end LeanProofs.Research.PrimitiveCRT
