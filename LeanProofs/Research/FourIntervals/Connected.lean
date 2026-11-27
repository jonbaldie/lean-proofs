import LeanProofs.Research.FourIntervals.Paths

namespace FourIntervals.Paths

open Lean.Grind Std

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

/-- The open sets of the finite product order topology, using common-radius boxes. -/
def BoxOpen (U : Point K → Prop) : Prop :=
  ∀ p, U p → ∃ ε : K, 0 < ε ∧ ∀ q, (∀ i, p i - ε < q i ∧ q i < p i + ε) → U q

/-- Two ambient open sets covering S and both meeting S must overlap inside S. -/
def Preconnected (S : Point K → Prop) : Prop :=
  ∀ U V : Point K → Prop, BoxOpen U → BoxOpen V → (∀ p, S p → U p ∨ V p) →
    (∃ p, S p ∧ U p) → (∃ q, S q ∧ V q) → ∃ r, S r ∧ U r ∧ V r

omit [DecidableLE K] in
private theorem coordinate_lt_open (i j : Fin 7) :
    BoxOpen (fun p : Point K => p i < p j) := by
  intro p h
  have htwo : 0 < (2 : K) := by grind
  let ε := (p j - p i) * (2 : K)⁻¹
  have he : 0 < ε := OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr htwo)
  have sum : ε + ε = p j - p i := calc
    _ = ε * 2 := by grind
    _ = _ := by rw [show ε = _ from rfl, Semiring.mul_assoc,
      Field.inv_mul_cancel (Preorder.ne_of_gt htwo), Semiring.mul_one]
  refine ⟨ε, he, ?_⟩
  intro q hq
  have hlo := (hq j).1
  have hhi := (hq i).2
  grind

omit [DecidableLE K] in
private theorem connected_side {S : Point K → Prop} (conn : Preconnected S)
    (i j : Fin 7) (off : ∀ r, S r → r i ≠ r j) {p q : Point K} (hp : S p) (hq : S q) :
    p i < p j ↔ q i < q j := by
  let U := fun r : Point K => r i < r j
  let V := fun r : Point K => r j < r i
  have cover (r : Point K) (hr : S r) : U r ∨ V r := by
    have hne := off r hr
    unfold U V
    grind
  have apart : ¬((∃ r, S r ∧ U r) ∧ (∃ r, S r ∧ V r)) := by
    rintro ⟨hu,hv⟩
    obtain ⟨r,_,hu',hv'⟩ :=
      conn U V (coordinate_lt_open _ _) (coordinate_lt_open _ _) cover hu hv
    change r i < r j at hu'
    change r j < r i at hv'
    grind
  constructor
  · intro h
    rcases cover q hq with hq' | hq'
    · exact hq'
    · exact False.elim (apart ⟨⟨p,hp,h⟩, ⟨q,hq,hq'⟩⟩)
  · intro h
    rcases cover p hp with hp' | hp'
    · exact hp'
    · exact False.elim (apart ⟨⟨q,hq,h⟩, ⟨p,hp,hp'⟩⟩)

/-- Every preconnected subset of the dominant region lies in one sign sector. -/
theorem preconnected_sameSector {S : Point K → Prop} (conn : Preconnected S)
    (dominant : ∀ r, S r → Dominant r) {p q : Point K} (hp : S p) (hq : S q) :
    SameSector p q := by
  have off (r : Point K) (hr : S r) : r 1 ≠ r 5 ∧ r 2 ≠ r 4 := by
    have h := dominant r hr
    exact positive_off_walls _ _ _ _ _ _ _ (h.1 0) (h.1 1) (h.1 2) (h.1 3)
      (h.1 4) (h.1 5) (h.1 6) h.2
  exact ⟨connected_side conn 1 5 (fun r h => (off r h).1) hp hq,
    connected_side conn 2 4 (fun r h => (off r h).2) hp hq⟩

/-- Four strictly positive dominant points, no two in one preconnected subset
    of the nonnegative dominant region. -/
theorem four_topologically_separated :
    (∀ label, (∀ i, 0 < witness (K := K) label i) ∧ Dominant (witness (K := K) label)) ∧
    (∀ S : Point K → Prop, Preconnected S → (∀ r, S r → Dominant r) →
      ∀ l r, S (witness l) → S (witness r) → l = r) := by
  refine ⟨witness_positive, ?_⟩
  intro S hc hd l r hl hr
  exact witness_sector_injective (preconnected_sameSector hc hd hl hr)

/-- The union of the preconnected subsets of D containing p. -/
def component (D : Point K → Prop) (p q : Point K) : Prop :=
  ∃ S : Point K → Prop, Preconnected S ∧ (∀ r, S r → D r) ∧ S p ∧ S q

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem singleton_preconnected (p : Point K) : Preconnected (fun q => q = p) := by
  intro U V _ _ _ hu hv
  obtain ⟨_,rfl,hu⟩ := hu
  obtain ⟨_,rfl,hv⟩ := hv
  exact ⟨_,rfl,hu,hv⟩

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
theorem mem_component {D : Point K → Prop} {p : Point K} (hp : D p) : component D p p :=
  ⟨fun q => q = p, singleton_preconnected _, fun _ h => h.symm ▸ hp, rfl, rfl⟩

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
/-- The union defining a component is itself preconnected. -/
theorem component_preconnected (D : Point K → Prop) {p : Point K} (hp : D p) :
    Preconnected (component D p) := by
  intro U V ou ov cov hu hv
  obtain ⟨u, ⟨S,cs,ds,sp,su⟩, uu⟩ := hu
  obtain ⟨v, ⟨T,ct,dt,tp,tv⟩, vv⟩ := hv
  rcases cov p (mem_component hp) with up | vp
  · have sub (r : Point K) (hr : T r) : component D p r := ⟨T,ct,dt,tp,hr⟩
    obtain ⟨r,hr,ur,vr⟩ := ct U V ou ov (fun r h => cov r (sub r h)) ⟨p,tp,up⟩ ⟨v,tv,vv⟩
    exact ⟨r,sub _ hr,ur,vr⟩
  · have sub (r : Point K) (hr : S r) : component D p r := ⟨S,cs,ds,sp,hr⟩
    obtain ⟨r,hr,ur,vr⟩ := cs U V ou ov (fun r h => cov r (sub r h)) ⟨u,su,uu⟩ ⟨p,sp,vp⟩
    exact ⟨r,sub _ hr,ur,vr⟩

/-- Four different components, for any subregion of the dominant region that
    contains the four witnesses. This includes the strict and closed orthants. -/
theorem four_distinct_components {D : Point K → Prop} (sub : ∀ p, D p → Dominant p)
    (inside : ∀ l, D (witness l)) {l r : Bool × Bool}
    (same : component D (witness l) = component D (witness r)) : l = r := by
  have hr := mem_component (inside r)
  rw [← same] at hr
  obtain ⟨S,cs,ds,sl,sr⟩ := hr
  exact four_topologically_separated.2 S cs (fun p hp => sub p (ds p hp)) l r sl sr

theorem four_distinct_nonnegative_components {l r : Bool × Bool}
    (same : component Dominant (witness (K := K) l) = component Dominant (witness r)) : l = r :=
  four_distinct_components (fun _ h => h) (fun k => (witness_positive k).2) same

theorem four_distinct_strict_components {l r : Bool × Bool}
    (same : component (fun p : Point K => Dominant p ∧ ∀ i, 0 < p i) (witness l) =
      component (fun p : Point K => Dominant p ∧ ∀ i, 0 < p i) (witness r)) : l = r :=
  four_distinct_components (fun _ h => h.1)
    (fun k => ⟨(witness_positive k).2,(witness_positive k).1⟩) same

end FourIntervals.Paths
