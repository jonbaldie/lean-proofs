import LeanProofs.Research.LaminatedGauge.Assemble
import LeanProofs.Research.LaminatedGauge.Local
import LeanProofs.Research.LaminatedGauge.Plan

namespace LeanProofs.LaminatedGauge

open Lean.Grind Std

def records (P : Plan n L) (x : Profile n L) (r : Fin L) : Block n :=
  ⟨fun i => activeBox (x (r,i)), fun i => activeGauge (P (r,i)) (complementary (r,i) x)⟩

private theorem records_hold (P : Plan n L) (x : Profile n L) (r : Fin L) :
    (records P x r).Holds (course x r) (nextRef x r) := by
  exact ⟨fun _ _ => activeBox_sound, fun _ _ => activeGauge_sound⟩

private theorem eq_of_blocks {P : Plan n L} {x y : Profile n L} (hp : Pinned P.rows x)
    (hy : ∀ r, (records P x r).Holds (course y r) (nextRef y r)) : y = x := by
  exact Plan.eq_of_records hp (fun p k => (hy p.1).1 p.2 k) (fun p k => (hy p.1).2 p.2 k)

private theorem local_unique {P : Plan n L} {x : Profile n L} (hp : Pinned P.rows x)
    {r : Fin L} {y : Fin (n+1) → Rat} (hy : (records P x r).Holds y (nextRef x r))
    (hz : y 0 = x (r,0)) : y = course x r := by
  let Y : Profile n L := fun p => if p.1 = r then y p.2 else x p
  have hY (j : Fin L) : Y (j,0) = x (j,0) := by
    by_cases h : j = r <;> simp [Y, h, hz]
  have hnext (j : Fin L) : nextRef Y j = nextRef x j := by
    unfold nextRef
    split
    · exact hY _
    · rfl
  have hcourse : course Y r = y := by funext i; simp [course, Y]
  have hall : Y = x := eq_of_blocks hp (fun j => by
    rw [hnext]
    by_cases h : j = r
    · subst j
      rw [hcourse]
      exact hy
    · have he : course Y j = course x j := by funext i; simp [course, Y, h]
      rw [he]
      exact records_hold P x j)
  rw [← hcourse, hall]

theorem pinned_product_grid {P : Plan n L} {x : Profile n L} (hn : 0 < n)
    (hp : Pinned P.rows x) : ∃ d, ProductDenominator n L d ∧ ∀ p, On d (x p) := by
  classical
  have hl (r : Fin L) := local_elimination (records P x r) (course x r) (nextRef x r)
    hn (records_hold P x r) (fun y hy hz => local_unique hp hy hz)
  let link (r : Fin L) := Classical.choose (hl r)
  let k (r : Fin L) := Classical.choose (Classical.choose_spec (hl r))
  have hspec (r : Fin L) := Classical.choose_spec (Classical.choose_spec (hl r))
  let F (r : Fin L) : LocalForm n (course x r) (successorValue (fun j => course x j 0) r) := by
    obtain ⟨h0, hn, _, _, ho, hex, hb⟩ := hspec r
    exact ⟨link r, k r, h0, hn, ho, hex, hb⟩
  have hh (r : Fin L) : (F r).link.Holds (course x r 0) (nextRef x r) := (hspec r).2.2.1
  have huniq (z : Fin L → Rat) (hz : ∀ r, (F r).link.Holds (z r) (successorValue z r)) :
      z = fun r => course x r 0 := by
    have hw (r : Fin L) := (hspec r).2.2.2.1 (z r) (successorValue z r) (hz r)
    let y (r : Fin L) := Classical.choose (hw r)
    have hy (r : Fin L) := Classical.choose_spec (hw r)
    let Y : Profile n L := fun p => y p.1 p.2
    have hnext (r : Fin L) : nextRef Y r = successorValue z r := by
      unfold nextRef successorValue
      split
      · exact (hy _).1
      · rfl
    have hall : Y = x := eq_of_blocks hp (fun r => by rw [hnext]; exact (hy r).2)
    funext r
    exact (hy r).1.symm.trans (congrFun hall (r,0))
  obtain ⟨d, hd, hv⟩ := product_grid_of_unique_links hn (course x) F hh huniq
  exact ⟨d, hd, fun p => hv p.1 p.2⟩

theorem ProductDenominator.pos {n L d : Nat} (h : ProductDenominator n L d) : 0 < d := by
  obtain ⟨fs, hlen, hb, rfl⟩ := h
  clear hlen
  induction fs with
  | nil => decide
  | cons a fs ih =>
    exact Nat.mul_pos (hb a (by simp)).1 (ih (fun b hb' => hb b (by simp [hb'])))

theorem ProductDenominator.le_pow {n L d : Nat} (h : ProductDenominator n L d) : d ≤ n^L := by
  obtain ⟨fs, rfl, hb, rfl⟩ := h
  induction fs with
  | nil => simp
  | cons a fs ih =>
    simp only [List.prod_cons, List.length_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (hb a (by simp)).2 (ih (fun b hb' => hb b (by simp [hb'])))

def AuditGrid (P : Plan n L) (x : Profile n L) : Prop :=
  Feasible P.rows x ∧ ∃ d, ProductDenominator n L d ∧ ∀ p, On d (x p)

/-- A finite code for the profiles on each admissible denominator. -/
theorem AuditGrid.encode {P : Plan n L} {x : Profile n L} (h : AuditGrid P x) :
    ∃ d : Fin (n^L+1), 0 < d.val ∧ ProductDenominator n L d.val ∧
      ∃ j : Cell n L → Fin (d.val+1), ∀ p, (d.val : Rat) * x p = ((j p).val : Rat) := by
  classical
  obtain ⟨hf,d,hd,hx⟩ := h
  refine ⟨⟨d, Nat.lt_succ_of_le hd.le_pow⟩, hd.pos, hd, ?_⟩
  have enc (p : Cell n L) : ∃ j : Fin (d+1), (d : Rat) * x p = (j.val : Rat) := by
    obtain ⟨z,hz⟩ := hx p
    obtain ⟨hl,hr⟩ := P.box hf p
    have hzp : (0 : Rat) ≤ (z : Rat) := hz ▸ Rat.mul_nonneg Rat.natCast_nonneg hl
    have hzd : (z : Rat) ≤ (d : Rat) := by
      have he := Rat.mul_le_mul_of_nonneg_left hr (show (0 : Rat) ≤ (d : Rat) from Rat.natCast_nonneg)
      simpa [hz, Rat.mul_one] using he
    have hzp' : 0 ≤ z := Rat.intCast_le_intCast.mp (by simpa using hzp)
    have hzd' : z ≤ (d : Int) := Rat.intCast_le_intCast.mp (by rwa [Rat.intCast_natCast])
    refine ⟨⟨z.toNat, by omega⟩, ?_⟩
    simpa [← Rat.intCast_natCast, Int.toNat_of_nonneg hzp'] using hz
  exact ⟨fun p => Classical.choose (enc p), fun p => Classical.choose_spec (enc p)⟩

theorem grid_dominates (P : Plan n L) (hn : 0 < n) {score : Profile n L → Rat}
    (hscore : NoPeak P.rows score) {x : Profile n L} (hx : Feasible P.rows x) :
    ∃ y, AuditGrid P y ∧ score x ≤ score y := by
  obtain ⟨y, hy, hp, hw⟩ := pinned_dominates P.trapped hscore hx
  exact ⟨y, ⟨hy,pinned_product_grid hn hp⟩,hw⟩

theorem grid_audit_iff (P : Plan n L) (hn : 0 < n) {score : Profile n L → Rat}
    (hscore : NoPeak P.rows score) (limit : Rat) :
    (∀ x, Feasible P.rows x → score x ≤ limit) ↔ (∀ x, AuditGrid P x → score x ≤ limit) := by
  constructor
  · exact fun h x hx => h x hx.1
  · intro h x hx
    obtain ⟨y,hy,hw⟩ := grid_dominates P hn hscore hx
    exact Rat.le_trans hw (h y hy)

end LeanProofs.LaminatedGauge
