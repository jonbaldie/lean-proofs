import LeanProofs.Research.FourIntervals.Paths
import LeanProofs.Research.FourIntervals.OrderCone

namespace FourIntervals.Paths

open Lean.Grind Std

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

def pointExcess (p : Point K) : K :=
  excess (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)

def weightedSum (f : Point K → K) : List (K × Point K) → K
  | [] => 0
  | (w,g) :: rest => w * f g + weightedSum f rest

def combination (terms : List (K × Point K)) : Point K :=
  fun i => weightedSum (fun p => p i) terms

def Uses (rays : List (Point K)) (terms : List (K × Point K)) : Prop :=
  ∀ w g, (w,g) ∈ terms → 0 ≤ w ∧ g ∈ rays

/-- This hypothesis is local to one finitely generated cone. -/
def ExcessLinearOn (rays : List (Point K)) : Prop :=
  ∀ ts, Uses rays ts → pointExcess (combination ts) = weightedSum pointExcess ts

private def scaleWeight (s : K) (e : K × Point K) : K × Point K := (s * e.1, e.2)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem weightedSum_scale (f : Point K → K) (s : K) (ts : List (K × Point K)) :
    weightedSum f (ts.map (scaleWeight s)) = s * weightedSum f ts := by
  induction ts with
  | nil => simp [weightedSum, Semiring.mul_zero]
  | cons term rest ih =>
    rcases term with ⟨w,g⟩
    simp only [List.map_cons, scaleWeight, weightedSum, ih]
    grind

omit [DecidableLE K] in
private theorem uses_scaled {rays : List (Point K)} {ts : List (K × Point K)} (h : Uses rays ts)
    (g : Point K) (hg : g ∈ rays) (s t : K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Uses rays ((t,g) :: ts.map (scaleWeight s)) := by
  intro w r hw
  rcases List.mem_cons.mp hw with he | hm
  · cases he; exact ⟨ht, hg⟩
  · obtain ⟨⟨a,p⟩, ha, he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨OrderedRing.mul_nonneg hs (h a p ha).1, (h a p ha).2⟩

private theorem positive_term {rays : List (Point K)} {ts : List (K × Point K)}
    (h : Uses rays ts) (hp : 0 < weightedSum pointExcess ts) :
    ∃ g ∈ rays, 0 < pointExcess g := by
  induction ts with
  | nil => exact False.elim (Std.lt_irrefl hp)
  | cons term ts ih =>
    rcases term with ⟨w,g⟩
    have hw := h w g (by simp)
    by_cases hg : 0 < pointExcess g
    · exact ⟨g,hw.2,hg⟩
    · have hn : w * pointExcess g ≤ w * 0 :=
        OrderedRing.mul_le_mul_of_nonneg_left (LinearOrder.le_of_not_lt hg) hw.1
      simp only [weightedSum] at hp
      exact ih (fun a r hr => h a r (List.mem_cons_of_mem _ hr)) (by grind)

/-- On a cone where excess is linear in the generating rays, every represented
    dominant point joins a dominant generator by a single positive segment. -/
theorem positive_generator_path (rays : List (Point K))
    (nonnegative : ∀ g ∈ rays, ∀ i, 0 ≤ g i) (linear : ExcessLinearOn rays)
    (p : Point K) (hp : Dominant p)
    (represented : ∃ ts, Uses rays ts ∧ combination ts = p) :
    ∃ g ∈ rays, Dominant g ∧ Segment p g ∧ PolygonalPath p g := by
  obtain ⟨ts,hts,rfl⟩ := represented
  have epos : 0 < pointExcess (combination ts) := hp.2
  obtain ⟨g,hg,eg⟩ := positive_term hts ((linear ts hts) ▸ epos)
  have ng := nonnegative g hg
  have seg : Segment (combination ts) g := by
    intro s t hs ht hsum
    constructor
    · intro i
      simpa [Semiring.add_zero] using OrderedAdd.add_le_add
        (OrderedRing.mul_nonneg hs (hp.1 i)) (OrderedRing.mul_nonneg ht (ng i))
    · let mixed := (t,g) :: ts.map (scaleWeight s)
      have eq : (fun i => s * combination ts i + t * g i) = combination mixed := by
        funext i
        simp only [mixed, combination, weightedSum, weightedSum_scale]
        grind
      change 0 < pointExcess (fun i => s * combination ts i + t * g i)
      rw [eq, linear mixed (uses_scaled hts g hg s t hs ht)]
      simp only [mixed, weightedSum, weightedSum_scale, ← linear ts hts]
      have h₁ := OrderedRing.mul_nonneg ht (Std.le_of_lt eg)
      have h₂ := OrderedRing.mul_nonneg hs (Std.le_of_lt epos)
      by_cases pos : 0 < s
      · have := OrderedRing.mul_pos pos epos
        grind
      · have := OrderedRing.mul_pos (show 0 < t by grind) eg
        grind
  exact ⟨g,hg,⟨ng,eg⟩,seg,.extend (.single hp) seg⟩


attribute [local instance] Ring.intCast

def rayPoint (r : List Int) : Point K := fun i => (Segments.ray r i : K)

def ListedRay (p : Point K) : Prop :=
  ∃ r v, (r,v) ∈ Segments.links ∧ rayPoint r = p

structure GeneratingCone (K : Type u) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] [DecidableLE K] where
  rays : List (Point K)
  nonnegative : ∀ g ∈ rays, ∀ i, 0 ≤ g i
  linear : ExcessLinearOn rays
  listed : ∀ g ∈ rays, Dominant g → ListedRay g

/-- The remaining coverage obligation. Each point can use its own cone. -/
def PositiveConeCover (K : Type u) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] [DecidableLE K] : Prop :=
  ∀ p : Point K, Dominant p → ∃ cone : GeneratingCone K, ∃ ts,
    Uses cone.rays ts ∧ combination ts = p

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] in
private theorem form_zero (l : OrderCone.Form) : l.eval (fun _ => (0 : K)) = 0 := by
  induction l <;> simp only [OrderCone.Form.eval, *, Semiring.add_zero, AddCommGroup.sub_self]

/-- The chosen halfspaces turn the syntactic excess formula into the weighted
    sum of excesses for any generators inside them. -/
theorem linear_on_selected_generators (p : Point K) (rays : List (Point K))
    (inside : ∀ g ∈ rays, OrderCone.On g (OrderCone.selected p).comparisons) :
    ExcessLinearOn rays := by
  obtain ⟨_, linear⟩ := OrderCone.linear_on_selected_cone p
  intro ts
  suffices sums : Uses rays ts → OrderCone.On (combination ts) (OrderCone.selected p).comparisons ∧
      (OrderCone.selected p).form.eval (combination ts) = weightedSum pointExcess ts by
    intro legal
    obtain ⟨on,eq⟩ := sums legal
    exact (linear _ on).trans eq
  induction ts with
  | nil =>
    intro _
    exact ⟨fun wall _ => by change wall.1.eval (fun _ => 0) ≤ wall.2.eval (fun _ => 0); simp [form_zero],
      form_zero _⟩
  | cons term rest ih =>
    rcases term with ⟨w,g⟩
    intro legal
    have ⟨hw,hg⟩ := legal w g (by simp)
    have on := inside g hg
    obtain ⟨prev,eq⟩ := ih (fun a r hr => legal a r (List.mem_cons_of_mem _ hr))
    have merge : combination ((w,g) :: rest) = fun i => w*g i + 1*combination rest i := by
      funext i
      simp [combination, weightedSum, Semiring.one_mul]
    rw [merge]
    refine ⟨OrderCone.cone_closed_under_mix on prev hw (by grind), ?_⟩
    rw [OrderCone.Form.eval_linear, eq, ← linear _ on, Semiring.one_mul]
    rfl

/-- Geometric certificate still needed for the upper bound. Every dominant point
    has a nonnegative generator representation on its selected closed piece, with
    all positive generators in the independently linked list. -/
def SelectedGeneratorCover (K : Type u) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] [DecidableLE K] : Prop :=
  ∀ p : Point K, Dominant p → ∃ (rays : List (Point K)) (ts : List (K × Point K)),
    (∀ g ∈ rays, ∀ i, 0 ≤ g i) ∧
    (∀ g ∈ rays, OrderCone.On g (OrderCone.selected p).comparisons) ∧
    (∀ g ∈ rays, Dominant g → ListedRay g) ∧ Uses rays ts ∧ combination ts = p

theorem SelectedGeneratorCover.toPositiveConeCover (cover : SelectedGeneratorCover K) :
    PositiveConeCover K := by
  intro p hp
  obtain ⟨rays,ts,nn,inside,listed,legal,eq⟩ := cover p hp
  exact ⟨⟨rays,nn,linear_on_selected_generators p rays inside,listed⟩,ts,legal,eq⟩

private theorem link_witness {r v : List Int} (link : (r,v) ∈ Segments.links) :
    ∃ label, witnessCoordinates label = v := by
  let labels := [(false,false), (false,true), (true,false), (true,true)]
  have checked : Segments.links.all (fun z => (labels.map witnessCoordinates).contains z.2)
      = true := by decide
  have hv : v ∈ labels.map witnessCoordinates :=
    List.contains_iff_mem.mp (List.all_eq_true.mp checked (r,v) link)
  obtain ⟨label,_,eq⟩ := List.mem_map.mp hv
  exact ⟨label,eq⟩

private theorem segment_to_witness {g : Point K} (dg : Dominant g) (listed : ListedRay g) :
    ∃ label, Segment g (witness label) := by
  obtain ⟨r,v,link,rfl⟩ := listed
  obtain ⟨label,rfl⟩ := link_witness link
  refine ⟨label, ?_⟩
  intro s t hs ht hst
  constructor
  · intro i
    simpa [Semiring.add_zero] using OrderedAdd.add_le_add
      (OrderedRing.mul_nonneg hs (dg.1 i))
      (OrderedRing.mul_nonneg ht (Std.le_of_lt ((witness_positive (K := K) label).1 i)))
  · let b := Segments.blend (Segments.ray r) (Segments.ray (witnessCoordinates label)) s t
    have eq : (fun i => s * rayPoint r i + t * witness label i) = fun i : Fin 7 => b i := by
      funext i
      simp only [rayPoint, witness, b, Segments.blend, Segments.columnPair, dot, List.headD_cons,
        List.tail_cons, Semiring.add_zero]
      grind
    change 0 < pointExcess (fun i => s * rayPoint r i + t * witness label i)
    rw [eq]
    change 0 < Segments.excessAt b
    exact Segments.positive_link link s t hs ht (by grind)

omit [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem PolygonalPath.trans {p q r : Point K} (first : PolygonalPath p q)
    (second : PolygonalPath q r) : PolygonalPath p r := by
  induction second with
  | single => exact first
  | extend _ line ih => exact .extend ih line

private theorem Segment.reverse {p q : Point K} (h : Segment p q) : Segment q p := by
  intro s t hs ht he
  have hd := h t s ht hs (by grind)
  have eq : (fun i => s * q i + t * p i) = fun i => t * p i + s * q i := by
    funext i; grind
  rw [eq]
  exact hd

theorem PolygonalPath.reverse {p q : Point K} (h : PolygonalPath p q) : PolygonalPath q p := by
  induction h with
  | single hp => exact .single hp
  | extend prev line ih =>
    have endPoint := line 0 1 (Std.le_refl _) (by grind) (by grind)
    simp only [Semiring.zero_mul, Semiring.one_mul, AddCommMonoid.zero_add] at endPoint
    exact (.extend (.single endPoint) line.reverse : PolygonalPath _ _).trans ih

private theorem path_to_witness (cover : PositiveConeCover K) (p : Point K) (hp : Dominant p) :
    ∃ label, PolygonalPath p (witness label) := by
  obtain ⟨c,ts,hc,he⟩ := cover p hp
  obtain ⟨g,hg,dg,_,path⟩ := positive_generator_path c.rays c.nonnegative c.linear p hp ⟨ts,hc,he⟩
  obtain ⟨label,line⟩ := segment_to_witness dg (c.listed g hg dg)
  exact ⟨label, .extend path line⟩

/-- A verified cover by linear cones with listed positive generators would
    identify the four polygonal path classes of the nonnegative dominant region. -/
theorem polygonalPath_iff_sameSector_of_cover (cover : PositiveConeCover K)
    {p q : Point K} (hp : Dominant p) (hq : Dominant q) :
    PolygonalPath p q ↔ SameSector p q := by
  refine ⟨polygonalPath_sameSector, ?_⟩
  intro h
  obtain ⟨l,left⟩ := path_to_witness cover p hp
  obtain ⟨r,right⟩ := path_to_witness cover q hq
  have hl := polygonalPath_sameSector left
  have hr := polygonalPath_sameSector right
  have e : l = r := witness_sector_injective ⟨hl.1.symm.trans (h.1.trans hr.1),
    hl.2.symm.trans (h.2.trans hr.2)⟩
  cases e
  exact left.trans right.reverse

/-- The geometric coverage certificate suffices for the four polygonal path classes. -/
theorem polygonalPath_iff_sameSector_of_selected_generators (cover : SelectedGeneratorCover K)
    {p q : Point K} (hp : Dominant p) (hq : Dominant q) :
    PolygonalPath p q ↔ SameSector p q :=
  polygonalPath_iff_sameSector_of_cover cover.toPositiveConeCover hp hq

end FourIntervals.Paths
