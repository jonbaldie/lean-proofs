import LeanProofs.Research.ButterflyRewiring.Medians
import LeanProofs.Research.ButterflyRewiring.Chambers

namespace ButterflyRewiring

abbrev OrderPath := SpecPath

/-- The sorted signatures reachable from the base signature. -/
def MedianBlock (d e q : Nat) (s t : Triple) :=
  Sorted t ∧ Spectral d e t ∧ OrderPath d e q s t

def LowerOpen (d e q : Nat) (s : Triple) :=
  ∃ t, MedianBlock d e q s t ∧ 2 * (t.b - t.a) ≤ q

def UpperOpen (d e q : Nat) (s : Triple) :=
  ∃ t, MedianBlock d e q s t ∧ 2 * (t.c - t.b) ≤ q

private def minPos : Order6 → Nat
  | .abc | .acb => 0
  | .bac | .cab => 1
  | .bca | .cba => 2

private def maxPos : Order6 → Nat
  | .cab | .cba => 0
  | .acb | .bca => 1
  | .abc | .bac => 2

private def number : Order6 → Nat
  | .abc => 0 | .acb => 1 | .bac => 2 | .bca => 3 | .cab => 4 | .cba => 5

def componentIndex (lower upper : Bool) (p : Order6) : Nat :=
  if lower then (if upper then 0 else maxPos p)
  else (if upper then minPos p else number p)

private theorem index_eq (lo hi : Bool) (p r : Order6) :
    componentIndex lo hi p = componentIndex lo hi r ↔
      (lo = true ∨ minPos p = minPos r) ∧ (hi = true ∨ maxPos p = maxPos r) := by
  cases lo <;> cases hi <;> cases p <;> cases r <;> decide

private def flip (upper : Bool) (p : Order6) : Order6 :=
  match upper, p with
  | false, .abc => .bac | false, .bac => .abc
  | false, .acb => .bca | false, .bca => .acb
  | false, .cab => .cba | false, .cba => .cab
  | true, .abc => .acb | true, .acb => .abc
  | true, .bac => .cab | true, .cab => .bac
  | true, .bca => .cba | true, .cba => .bca

private def route : Fin 6 → List Bool
  | 0 => [] | 1 => [false] | 2 => [true]
  | 3 => [false,true] | 4 => [true,false] | 5 => [false,true,false]

private theorem route_exists (lo hi : Bool) (p r : Order6)
    (h : componentIndex lo hi p = componentIndex lo hi r) :
    ∃ i, ((route i).all fun u => if u then hi else lo) = true ∧
      (route i).foldl (fun k u => flip u k) p = r := by
  revert h
  cases lo <;> cases hi <;> cases p <;> cases r <;> decide

private theorem flip_path {d e q s} (hs : Spectral d e s) (p : Order6) (u : Bool)
    (allowed : if u then UpperOpen d e q s else LowerOpen d e q s) :
    OrderPath d e q (p.act s) ((flip u p).act s) := by
  have wit : ∃ t, MedianBlock d e q s t ∧
      2 * (if u then t.c-t.b else t.b-t.a) ≤ q := by cases u <;> exact allowed
  obtain ⟨t, ⟨⟨ha,hc⟩, ht, path⟩, close⟩ := wit
  have cost : (p.act t).dist ((flip u p).act t) ≤ q := by
    cases u <;> cases p <;> simp [flip, Order6.act, Triple.dist] at * <;> omega
  exact ((order_path p path).tail ⟨((flip u p).spectral_iff _).mpr ht, cost⟩).trans
    (order_path _ (reverse_path hs path))

private theorem index_path {d e q s} (hs : Spectral d e s) (lo hi : Bool)
    (hlo : lo = true ↔ LowerOpen d e q s) (hhi : hi = true ↔ UpperOpen d e q s)
    (p r : Order6) (same : componentIndex lo hi p = componentIndex lo hi r) :
    OrderPath d e q (p.act s) (r.act s) := by
  obtain ⟨i, allowed, hr⟩ := route_exists lo hi p r same
  have walk (us : List Bool) (k : Order6) (h : (us.all fun u => if u then hi else lo) = true) :
      OrderPath d e q (k.act s) ((us.foldl (fun k u => flip u k) k).act s) := by
    induction us generalizing k with
    | nil => exact .refl _
    | cons u us ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hu, rest⟩ := h
      have available : if u then UpperOpen d e q s else LowerOpen d e q s := by
        cases u
        · exact hlo.mp hu
        · exact hhi.mp hu
      exact (flip_path hs k u available).trans (ih _ rest)
  exact hr ▸ walk (route i) p allowed

set_option maxHeartbeats 1000000 in
private theorem index_step {d e q s x y} (lo hi : Bool)
    (hlo : lo = true ↔ LowerOpen d e q s) (hhi : hi = true ↔ UpperOpen d e q s)
    (hx : MedianBlock d e q s x) (hy : MedianBlock d e q s y) (p r : Order6)
    (cost : (p.act x).dist (r.act y) ≤ q) :
    componentIndex lo hi p = componentIndex lo hi r := by
  apply (index_eq ..).mpr
  obtain ⟨hxa, hxc⟩ := hx.1
  obtain ⟨hya, hyc⟩ := hy.1
  constructor
  · by_cases h : lo = true
    · exact Or.inl h
    right
    have farX : q < 2 * (x.b-x.a) := Nat.lt_of_not_ge fun hq => h (hlo.mpr ⟨x,hx,hq⟩)
    have farY : q < 2 * (y.b-y.a) := Nat.lt_of_not_ge fun hq => h (hlo.mpr ⟨y,hy,hq⟩)
    cases p <;> cases r <;> first | rfl | (simp only [Order6.act, Triple.dist] at cost; omega)
  · by_cases h : hi = true
    · exact Or.inl h
    right
    have farX : q < 2 * (x.c-x.b) := Nat.lt_of_not_ge fun hq => h (hhi.mpr ⟨x,hx,hq⟩)
    have farY : q < 2 * (y.c-y.b) := Nat.lt_of_not_ge fun hq => h (hhi.mpr ⟨y,hy,hq⟩)
    cases p <;> cases r <;> first | rfl | (simp only [Order6.act, Triple.dist] at cost; omega)

/-- Two ordered signatures communicate precisely when they occupy the same median
block and agree on the positions of the extrema whose adjacent gaps stay too wide. -/
theorem block_component_iff {d e q : Nat} {s t : Triple} (ss : Sorted s) (st : Sorted t)
    (hs : Spectral d e s) (_ht : Spectral d e t) (lo hi : Bool)
    (hlo : lo = true ↔ LowerOpen d e q s) (hhi : hi = true ↔ UpperOpen d e q s)
    (p r : Order6) :
    OrderPath d e q (p.act s) (r.act t) ↔
      MedianBlock d e q s t ∧ componentIndex lo hi p = componentIndex lo hi r := by
  constructor
  · intro path
    have first : MedianBlock d e q s s := ⟨ss,hs,.refl _⟩
    have descend {v} (path : OrderPath d e q (p.act s) v) :
        ∀ y b, Sorted y → b.act y = v → MedianBlock d e q s y ∧
          componentIndex lo hi p = componentIndex lo hi b := by
      have step {x y} (hx : MedianBlock d e q s x) (sy : Sorted y) (hy : Spectral d e y)
          (a b : Order6) (cost : (a.act x).dist (b.act y) ≤ q) :
          MedianBlock d e q s y ∧ componentIndex lo hi a = componentIndex lo hi b := by
        have dy := sorted_dist_le_permuted hx.1 sy hx.2.1 hy a b
        have mem : MedianBlock d e q s y := ⟨sy,hy,.tail hx.2.2 ⟨hy, Nat.le_trans dy cost⟩⟩
        exact ⟨mem,index_step lo hi hlo hhi hx mem a b cost⟩
      induction path with
      | refl =>
        intro y b sy eq
        have hy := (b.spectral_iff y).mp (eq ▸ (p.spectral_iff s).mpr hs)
        apply step first sy hy p b
        rw [eq]
        simp [Triple.dist]
      | @tail u v _ edge ih =>
        intro y b sy eq
        obtain ⟨x, sx, a, ex⟩ := sorted_rep u
        obtain ⟨hx, key⟩ := ih x a sx ex
        have hy := (b.spectral_iff y).mp (eq ▸ edge.1)
        have next := step hx sy hy a b (by simpa only [ex, eq] using edge.2)
        exact ⟨next.1, key.trans next.2⟩
    exact descend path t r st rfl
  · rintro ⟨mem, key⟩
    exact (index_path hs lo hi hlo hhi p r key).trans (order_path r mem.2.2)

/-- Every component of the block meets the six orders of its base signature. -/
theorem block_components_represented {d e q s t} (mem : MedianBlock d e q s t) (r : Order6) :
    OrderPath d e q (r.act s) (r.act t) := order_path _ mem.2.2

def blockComponentCount (lo hi : Bool) :=
  ([Order6.abc, .bac, .acb, .bca, .cab, .cba].map (componentIndex lo hi)).eraseDups.length

theorem block_component_count (lo hi : Bool) :
    blockComponentCount lo hi = if lo && hi then 1 else if lo || hi then 3 else 6 := by
  cases lo <;> cases hi <;> decide

/-- Between two occupied medians, the block ends at the first consecutive gap
whose doubled width exceeds the move budget. -/
theorem medianBlock_iff_gaps {d e q : Nat} {s t : Triple} (ss : Sorted s) (st : Sorted t)
    (hs : Spectral d e s) (ht : Spectral d e t) (ascending : s.b ≤ t.b) :
    MedianBlock d e q s t ↔
      ∀ a b, Spectral d e a → Sorted a → Spectral d e b → Sorted b →
        s.b ≤ a.b → b.b ≤ t.b → Consecutive d e a b → 2 * (b.b-a.b) ≤ q := by
  constructor
  · intro block a b _ _ _ _ left right gap
    exact consecutive_gap_le_of_path gap hs (by simpa only [median_sorted ss] using left)
      (by simpa only [median_sorted st] using right) block.2.2
  · intro gaps
    have paths := sorted_path_between gaps hs ht ss st ascending
    exact ⟨st, ht, paths.1.map (fun ⟨hz,_,cost⟩ => ⟨hz,cost⟩)⟩

private def representative (lo hi : Bool) (i : Nat) : Order6 :=
  match lo, hi with
  | true, true => .abc
  | true, false => match i with | 0 => .cba | 1 => .acb | _ => .abc
  | false, true => match i with | 0 => .abc | 1 => .bac | _ => .cba
  | false, false =>
    match i with | 0 => .abc | 1 => .acb | 2 => .bac | 3 => .bca | 4 => .cab | _ => .cba

/-- The indicated number of representatives covers the whole block, and every
ordered signature in it can reach exactly one representative. -/
theorem block_component_representatives {d e q s} (ss : Sorted s) (hs : Spectral d e s)
    (lo hi : Bool) (hlo : lo = true ↔ LowerOpen d e q s)
    (hhi : hi = true ↔ UpperOpen d e q s) :
    ∃ rep : Fin (blockComponentCount lo hi) → Order6,
      (∀ i j, OrderPath d e q ((rep i).act s) ((rep j).act s) ↔ i = j) ∧
      (∀ t, MedianBlock d e q s t → ∀ r : Order6,
        ∃ i, OrderPath d e q ((rep i).act s) (r.act t) ∧
          ∀ j, OrderPath d e q ((rep j).act s) (r.act t) → j = i) := by
  have key : ∀ i : Fin (blockComponentCount lo hi),
      componentIndex lo hi (representative lo hi i.val) = i.val := by
    cases lo <;> cases hi <;> decide
  have bounded (r : Order6) : componentIndex lo hi r < blockComponentCount lo hi := by
    cases lo <;> cases hi <;> cases r <;> decide
  refine ⟨fun i => representative lo hi i.val, ?_, ?_⟩
  · intro i j
    rw [block_component_iff ss ss hs hs lo hi hlo hhi, key i, key j]
    exact ⟨fun h => Fin.ext h.2, fun h => ⟨⟨ss,hs,.refl _⟩, congrArg Fin.val h⟩⟩
  · intro t block r
    let i : Fin (blockComponentCount lo hi) := ⟨_, bounded r⟩
    refine ⟨i, (block_component_iff ss block.1 hs block.2.1 lo hi hlo hhi _ _).mpr
      ⟨block, key i⟩, ?_⟩
    intro j path
    apply Fin.ext
    exact (key j).symm.trans ((block_component_iff ss block.1 hs block.2.1 lo hi hlo hhi _ _).mp path).2

end ButterflyRewiring
