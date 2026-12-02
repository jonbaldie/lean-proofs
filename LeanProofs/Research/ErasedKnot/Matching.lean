import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Live sibling matching in circle gap refinements

The first site is a fixed origin. Read the gaps clockwise from that site, with the
last gap ending at it. Positive lists of total length one encode these designs
(the successive partial sums are the sites); cutting the interior of a gap
replaces it by two positive lengths of the same total. A live sibling pair never
wraps around the origin: it is born inside the parent gap, and expires as soon as
one child is cut. Entropy, unlike the block representation, includes the cyclic
edge from the last gap to the first.
-/

namespace ErasedKnot

inductive Block where
  | single (g : ℝ)
  | siblings (l r : ℝ)

abbrev State := List Block

@[simp] def Block.gaps : Block → List ℝ
  | .single g => [g]
  | .siblings l r => [l, r]

@[simp] def Block.Valid : Block → Prop
  | .single g => 0 < g
  | .siblings l r => 0 < l ∧ 0 < r ∧ 9 * max l r < 10 * min l r

noncomputable def Block.weight : Block → ℝ
  | .single _ => 0
  | .siblings l r => min l r

def gaps (s : State) : List ℝ := s.flatMap Block.gaps

@[simp] theorem gaps_nil : gaps [] = [] := rfl

def Valid (s : State) : Prop := (∀ b ∈ s, b.Valid) ∧ (gaps s).sum = 1

noncomputable def mass (s : State) : ℝ := (s.map Block.weight).sum

@[simp] theorem gaps_append (s t : State) : gaps (s ++ t) = gaps s ++ gaps t := by
  simp [gaps]

@[simp] theorem gaps_cons (b : Block) (s : State) : gaps (b :: s) = b.gaps ++ gaps s := rfl

@[simp] theorem mass_append (s t : State) : mass (s ++ t) = mass s + mass t := by
  simp [mass]

/-- Zero-based positions of the first gaps of live marks. -/
def liveStarts : State → List ℕ
  | [] => []
  | .single _ :: s => (liveStarts s).map (· + 1)
  | .siblings _ _ :: s => 0 :: (liveStarts s).map (· + 2)

theorem liveStarts_in_range {s : State} {i : ℕ} (h : i ∈ liveStarts s) :
    i + 1 < (gaps s).length := by
  induction s generalizing i with
  | nil => simp [liveStarts] at h
  | cons b s ih =>
    cases b with
    | single g =>
      simp only [liveStarts, List.mem_map] at h
      obtain ⟨j, hj, rfl⟩ := h
      have := ih hj
      simp only [gaps_cons, Block.gaps, List.length_append, List.length_cons, List.length_nil]
      omega
    | siblings l r =>
      simp only [liveStarts, List.mem_cons, List.mem_map] at h
      simp only [gaps_cons, Block.gaps, List.length_append, List.length_cons, List.length_nil]
      rcases h with rfl | ⟨j, hj, rfl⟩
      · omega
      · have := ih hj
        omega

/-- The intervals `[i,i+1]` of the live marks are pairwise disjoint, even if gap
lengths coincide. -/
theorem liveStarts_disjoint (s : State) :
    (liveStarts s).Pairwise (fun i j => i + 1 < j) := by
  induction s with
  | nil => simp [liveStarts]
  | cons b s ih =>
    cases b with
    | single g =>
      simp only [liveStarts, List.pairwise_map]
      exact ih.imp (by intro i j h; omega)
    | siblings l r =>
      simp only [liveStarts, List.pairwise_cons, List.pairwise_map]
      refine ⟨?_, ih.imp (by intro i j h; omega)⟩
      intro j hj
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
      omega

theorem liveStarts_append (s t : State) : liveStarts (s ++ t) =
    liveStarts s ++ (liveStarts t).map (· + (gaps s).length) := by
  induction s with
  | nil => simp [liveStarts]
  | cons b s ih =>
    cases b <;> simp [liveStarts, ih, List.map_append, List.map_map, Function.comp_def,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem liveStarts_storage (s : State) : 2 * (liveStarts s).length ≤ (gaps s).length := by
  induction s with
  | nil => simp [liveStarts]
  | cons b s ih =>
    cases b <;> simp [liveStarts] <;> omega

private theorem mass_bounds_aux {s : State} (h : ∀ b ∈ s, Block.Valid b) :
    0 ≤ mass s ∧ 2 * mass s ≤ (gaps s).sum := by
  induction s with
  | nil => simp [mass, gaps]
  | cons b s ih =>
    have hb := h b (by simp)
    obtain ⟨hs₀, hs₂⟩ := ih (fun c hc => h c (by simp [hc]))
    have hw : 0 ≤ b.weight ∧ 2 * b.weight ≤ b.gaps.sum := by
      cases b with
      | single g => simp [Block.weight]; exact hb.le
      | siblings l r =>
        simp only [Block.Valid] at hb
        simp only [Block.weight, Block.gaps, List.sum_cons, List.sum_nil, add_zero]
        exact ⟨le_min hb.1.le hb.2.1.le,
          by linarith [min_le_left l r, min_le_right l r]⟩
    change 0 ≤ b.weight + mass s ∧ 2 * (b.weight + mass s) ≤ (b.gaps ++ gaps s).sum
    rw [List.sum_append]
    constructor <;> linarith [hw.1, hw.2]

theorem mass_bounds {s : State} (h : Valid s) : 0 ≤ mass s ∧ mass s ≤ 1 / 2 := by
  obtain ⟨h₀, h₂⟩ := mass_bounds_aux h.1
  rw [h.2] at h₂
  exact ⟨h₀, by linarith⟩

theorem gaps_pos {s : State} (h : Valid s) {x : ℝ} (hx : x ∈ gaps s) : 0 < x := by
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hx
  have hv := h.1 b hb
  cases b with
  | single g => simp_all
  | siblings l r =>
    simp only [Block.gaps, List.mem_cons, List.not_mem_nil, or_false] at hxb
    rcases hxb with rfl | rfl
    · exact hv.1
    · exact hv.2.1

/-- The position of the cut within its block; lengths are always in physical order. -/
inductive Target where
  | unmarked (g : ℝ)
  | first (g sibling : ℝ)
  | second (sibling g : ℝ)

@[simp] def Target.old : Target → Block
  | .unmarked g => .single g
  | .first g r => .siblings g r
  | .second l g => .siblings l g

@[simp] def Target.gap : Target → ℝ
  | .unmarked g | .first g _ | .second _ g => g

@[simp] def Target.left : Target → State
  | .second l _ => [.single l]
  | _ => []

@[simp] def Target.right : Target → State
  | .first _ r => [.single r]
  | _ => []

@[simp] def Target.marked : Target → Bool
  | .unmarked _ => false
  | _ => true

noncomputable def newborn (a b : ℝ) : State :=
  if 9 * max a b < 10 * min a b then [.siblings a b] else [.single a, .single b]

@[simp] theorem gaps_newborn (a b : ℝ) : gaps (newborn a b) = [a, b] := by
  unfold newborn
  split <;> rfl

theorem newborn_marked_iff (a b : ℝ) :
    newborn a b = [.siblings a b] ↔ 9 * max a b < 10 * min a b := by
  unfold newborn
  split <;> simp_all

theorem mass_newborn (a b : ℝ) :
    mass (newborn a b) = if 9 * max a b < 10 * min a b then min a b else 0 := by
  unfold newborn
  split <;> simp [mass, Block.weight]

structure Focus where
  pre : State
  on : Target
  post : State

def Focus.source (c : Focus) : State := c.pre ++ c.on.old :: c.post

noncomputable def Focus.cut (c : Focus) (a b : ℝ) : State :=
  c.pre ++ c.on.left ++ newborn a b ++ c.on.right ++ c.post

def Focus.left (c : Focus) : List ℝ := gaps c.pre ++ gaps c.on.left

def Focus.right (c : Focus) : List ℝ := gaps c.on.right ++ gaps c.post

@[simp] theorem Focus.gaps_source (c : Focus) :
    gaps c.source = c.left ++ c.on.gap :: c.right := by
  rcases c with ⟨p, t, q⟩
  cases t <;> simp [Focus.source, Focus.left, Focus.right, gaps]

@[simp] theorem Focus.gaps_cut (c : Focus) (a b : ℝ) :
    gaps (c.cut a b) = c.left ++ a :: b :: c.right := by
  simp [Focus.cut, Focus.left, Focus.right, List.append_assoc]

theorem Focus.mass_change (c : Focus) (a b : ℝ) :
    mass (c.cut a b) - mass c.source = mass (newborn a b) - c.on.old.weight := by
  simp only [Focus.cut, Focus.source, mass_append]
  have hs : mass (c.on.old :: c.post) = c.on.old.weight + mass c.post := rfl
  have hl : mass c.on.left = 0 := by cases c.on <;> simp [mass, Block.weight]
  have hr : mass c.on.right = 0 := by cases c.on <;> simp [mass, Block.weight]
  rw [hs, hl, hr]
  ring

/-- Only the focused block can lose a mark, and only the split can create one. -/
theorem Focus.mark_count_change (c : Focus) (a b : ℝ) :
    (liveStarts (c.cut a b)).length + (if c.on.marked then 1 else 0) =
      (liveStarts c.source).length + (if 9 * max a b < 10 * min a b then 1 else 0) := by
  rcases c with ⟨p, t, q⟩
  by_cases hn : 9 * max a b < 10 * min a b <;>
    cases t <;>
    simp [Focus.cut, Focus.source, liveStarts_append, liveStarts, newborn, hn] <;> omega

theorem Focus.valid_cut (c : Focus) {a b : ℝ} (h : Valid c.source)
    (ha : 0 < a) (hb : 0 < b) (hs : a + b = c.on.gap) : Valid (c.cut a b) := by
  have ht : c.on.old.Valid := h.1 _ (by simp [Focus.source])
  have hn : ∀ d ∈ newborn a b, Block.Valid d := by
    unfold newborn
    split <;> simp_all
  have hp : ∀ d ∈ c.pre, Block.Valid d := fun d hd => h.1 d (by simp [Focus.source, hd])
  have hq : ∀ d ∈ c.post, Block.Valid d := fun d hd => h.1 d (by simp [Focus.source, hd])
  have hl : ∀ d ∈ c.on.left, Block.Valid d := by
    revert ht
    cases c.on <;> simp [and_imp]
    tauto
  have hr : ∀ d ∈ c.on.right, Block.Valid d := by
    revert ht
    cases c.on <;> simp [and_imp]
    tauto
  refine ⟨?_, ?_⟩
  · intro d hd
    simp only [Focus.cut, List.mem_append] at hd
    rcases hd with (((hd | hd) | hd) | hd) | hd
    · exact hp d hd
    · exact hl d hd
    · exact hn d hd
    · exact hr d hd
    · exact hq d hd
  · have hu := h.2
    simp only [Focus.gaps_source, List.sum_append, List.sum_cons] at hu
    simp only [Focus.gaps_cut, List.sum_append, List.sum_cons]
    linarith

/-- Every positional choice of a gap, independently of its length, focuses a block. -/
theorem focus_exists {s : State} {p q : List ℝ} {g : ℝ} (h : gaps s = p ++ g :: q) :
    ∃ c : Focus, c.source = s ∧ c.left = p ∧ c.on.gap = g ∧ c.right = q := by
  induction s generalizing p with
  | nil => cases p <;> simp [gaps] at h
  | cons d s ih =>
    cases d with
    | single x =>
      cases p with
      | nil =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨[], .unmarked x, s⟩, rfl, rfl, rfl, rfl⟩
      | cons y p =>
        simp at h
        obtain ⟨rfl, ht⟩ := h
        obtain ⟨⟨u, t, v⟩, hs, hp, hg, hq⟩ := ih ht
        refine ⟨⟨.single x :: u, t, v⟩, ?_, ?_, hg, hq⟩
        · exact congrArg (List.cons (.single x)) hs
        · exact congrArg (List.cons x) hp
    | siblings x y =>
      cases p with
      | nil =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨[], .first x y, s⟩, rfl, rfl, rfl, rfl⟩
      | cons z p =>
        cases p with
        | nil =>
          simp at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨⟨[], .second x y, s⟩, rfl, rfl, rfl, rfl⟩
        | cons w p =>
          simp at h
          obtain ⟨rfl, rfl, ht⟩ := h
          obtain ⟨⟨u, t, v⟩, hs, hp, hg, hq⟩ := ih ht
          refine ⟨⟨.siblings x y :: u, t, v⟩, ?_, ?_, hg, hq⟩
          · exact congrArg (List.cons (.siblings x y)) hs
          · exact congrArg (fun xs => x :: y :: xs) hp

/-- Unmarked circle refinement: split one list occurrence, not all gaps of its length. -/
inductive GapStep : List ℝ → List ℝ → Prop where
  | cut (p q : List ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      GapStep (p ++ (a + b) :: q) (p ++ a :: b :: q)

inductive MarkedStep : State → State → Prop where
  | cut (c : Focus) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = c.on.gap) :
      MarkedStep c.source (c.cut a b)

theorem MarkedStep.projects {s t : State} (h : MarkedStep s t) : GapStep (gaps s) (gaps t) := by
  cases h with
  | cut c ha hb hab =>
    rw [c.gaps_source, c.gaps_cut, ← hab]
    exact .cut c.left c.right ha hb

theorem MarkedStep.preserves {s t : State} (h : MarkedStep s t) (hv : Valid s) : Valid t := by
  cases h with
  | cut c ha hb hab => exact c.valid_cut hv ha hb hab

theorem MarkedStep.gap_count {s t : State} (h : MarkedStep s t) :
    (gaps t).length = (gaps s).length + 1 := by
  cases h with
  | cut c ha hb hab => simp; omega

theorem GapStep.lifts {s : State} {ys : List ℝ} (h : GapStep (gaps s) ys) :
    ∃ t, MarkedStep s t ∧ gaps t = ys := by
  generalize hx : gaps s = xs at h
  cases h with
  | cut p q ha hb =>
    obtain ⟨c, rfl, hl, hg, hr⟩ := focus_exists hx
    exact ⟨_, .cut c ha hb hg.symm, by rw [c.gaps_cut, hl, hr]⟩

def initial : State := [.single 1]

@[simp] theorem gaps_initial : gaps initial = [1] := rfl

theorem initial_valid : Valid initial := by norm_num [Valid, initial]

theorem reachable_valid {s : State} (h : Relation.ReflTransGen MarkedStep initial s) : Valid s := by
  induction h with
  | refl => exact initial_valid
  | tail _ step ih => exact step.preserves ih

theorem finite_history_lifts {ys : List ℝ} (h : Relation.ReflTransGen GapStep [1] ys) :
    ∃ s, Relation.ReflTransGen MarkedStep initial s ∧ gaps s = ys ∧ Valid s := by
  induction h with
  | refl => exact ⟨initial, .refl, gaps_initial, initial_valid⟩
  | tail _ step ih =>
    obtain ⟨s, hs, rfl, hv⟩ := ih
    obtain ⟨t, hst, rfl⟩ := step.lifts
    exact ⟨t, hs.tail hst, rfl, hst.preserves hv⟩

section CircleCoordinates

/-- Start coordinates of the successive gaps, excluding the final endpoint. -/
def sitesFrom (x : ℝ) : List ℝ → List ℝ
  | [] => []
  | g :: gs => x :: sitesFrom (x + g) gs

@[simp] theorem sitesFrom_length (x : ℝ) (xs : List ℝ) : (sitesFrom x xs).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [sitesFrom, ih]

theorem sitesFrom_append (x : ℝ) (p q : List ℝ) :
    sitesFrom x (p ++ q) = sitesFrom x p ++ sitesFrom (x + p.sum) q := by
  induction p generalizing x with
  | nil => simp [sitesFrom]
  | cons g gs ih => simp [sitesFrom, ih, add_assoc]

theorem sitesFrom_range {x y : ℝ} {xs : List ℝ} (h : ∀ g ∈ xs, 0 < g)
    (hy : y ∈ sitesFrom x xs) : x ≤ y ∧ y < x + xs.sum := by
  induction xs generalizing x with
  | nil => simp [sitesFrom] at hy
  | cons g gs ih =>
    have hg := h g (by simp)
    have hs : ∀ t ∈ gs, 0 < t := fun t ht => h t (List.mem_cons_of_mem _ ht)
    rcases List.mem_cons.mp hy with rfl | hm
    · have hsum : 0 ≤ gs.sum := List.sum_nonneg (fun t ht => (hs t ht).le)
      rw [List.sum_cons]
      exact ⟨le_rfl, by linarith⟩
    · have ⟨hy₀, hy₁⟩ := ih hs hm
      rw [List.sum_cons]
      exact ⟨by linarith, by linarith⟩

theorem sitesFrom_increasing {xs : List ℝ} (x : ℝ) (h : ∀ g ∈ xs, 0 < g) :
    (sitesFrom x xs).Pairwise (· < ·) := by
  induction xs generalizing x with
  | nil => simp [sitesFrom]
  | cons g gs ih =>
    have hg := h g (by simp)
    have hs : ∀ t ∈ gs, 0 < t := fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [sitesFrom, List.pairwise_cons]
    refine ⟨?_, ih (x + g) hs⟩
    intro y hy
    have := (sitesFrom_range hs hy).1
    linarith

def sites (s : State) : List ℝ := sitesFrom 0 (gaps s)

theorem Valid.sites_increasing {s : State} (h : Valid s) : (sites s).Pairwise (· < ·) :=
  sitesFrom_increasing 0 (fun _ hg => gaps_pos h hg)

theorem Valid.sites_range {s : State} (h : Valid s) {x : ℝ} (hx : x ∈ sites s) :
    0 ≤ x ∧ x < 1 := by
  have hr := sitesFrom_range (fun _ hg => gaps_pos h hg) hx
  simpa [h.2] using hr

/-- An unused coordinate in the open unit interval determines an interior cut,
    rather than a cut at a site or a gap of length zero. -/
theorem sitesFrom_find_cut {xs : List ℝ} {x y : ℝ} (h₀ : x < y) (h₁ : y < x + xs.sum)
    (hnew : y ∉ sitesFrom x xs) :
    ∃ p q a b, xs = p ++ (a + b) :: q ∧ 0 < a ∧ 0 < b ∧ y = x + p.sum + a := by
  induction xs generalizing x with
  | nil => simp at h₁; exact (h₀.not_gt h₁).elim
  | cons g gs ih =>
    rw [List.sum_cons] at h₁
    rcases lt_trichotomy y (x + g) with hleft | heq | hright
    · refine ⟨[], gs, y - x, x + g - y, ?_, sub_pos.mpr h₀, sub_pos.mpr hleft, ?_⟩
      · simp only [List.nil_append, List.cons.injEq, and_true]
        ring
      · simp
    · cases gs with
      | nil => simp at h₁; linarith
      | cons z zs => simp [sitesFrom, heq] at hnew
    · have hnew' : y ∉ sitesFrom (x + g) gs := fun h => hnew (List.mem_cons_of_mem _ h)
      obtain ⟨p, q, a, b, hp, ha, hb, hy⟩ := ih hright (by linarith) hnew'
      refine ⟨g :: p, q, a, b, by simp [hp], ha, hb, ?_⟩
      simp only [List.sum_cons]
      linarith

/-- In gap coordinates the projection of a cut inserts exactly one site. -/
theorem list_cut_inserts_site (p q : List ℝ) (a b : ℝ) :
    ∃ front back : List ℝ,
      sitesFrom 0 (p ++ (a + b) :: q) = front ++ back ∧
      sitesFrom 0 (p ++ a :: b :: q) = front ++ (p.sum + a) :: back := by
  refine ⟨sitesFrom 0 p ++ [p.sum], sitesFrom (p.sum + (a + b)) q, ?_, ?_⟩
  · simp [sitesFrom_append, sitesFrom, List.append_assoc]
  · simp [sitesFrom_append, sitesFrom, List.append_assoc, add_assoc]

theorem MarkedStep.inserts_site {s t : State} (h : MarkedStep s t) :
    ∃ front back : List ℝ, ∃ x : ℝ, sites s = front ++ back ∧ sites t = front ++ x :: back := by
  generalize h₀ : gaps s = xs at *
  generalize h₁ : gaps t = ys at *
  have hraw := h.projects
  rw [h₀, h₁] at hraw
  cases hraw with
  | cut p q ha hb =>
    obtain ⟨front, back, hfront, hback⟩ := list_cut_inserts_site p q _ _
    exact ⟨front, back, _, by simpa only [sites, h₀, h₁] using And.intro hfront hback⟩

/-- Every actual insertion at an unused point lifts to the marked state machine. -/
theorem lift_site_insertion {s : State} (h : Valid s) {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1)
    (hnew : x ∉ sites s) : ∃ t front back, MarkedStep s t ∧ Valid t ∧
      sites s = front ++ back ∧ sites t = front ++ x :: back := by
  obtain ⟨p, q, a, b, hs, ha, hb, hx⟩ :=
    sitesFrom_find_cut h₀ (by simpa [h.2] using h₁) hnew
  have hstep : GapStep (gaps s) (p ++ a :: b :: q) := hs ▸ .cut p q ha hb
  obtain ⟨t, ht, htg⟩ := hstep.lifts
  obtain ⟨front, back, hfront, hback⟩ := list_cut_inserts_site p q a b
  rw [zero_add] at hx
  exact ⟨t, front, back, ht, ht.preserves h, by simpa only [sites, hs] using hfront,
    by simpa only [sites, htg, hx] using hback⟩

end CircleCoordinates

section CyclicPairs

private def lastFrom (x : ℝ) : List ℝ → ℝ
  | [] => x
  | y :: ys => lastFrom y ys

private theorem lastFrom_mem (x : ℝ) (xs : List ℝ) : lastFrom x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [lastFrom]
  | cons y ys ih => exact List.mem_cons_of_mem _ (ih y)

private theorem lastFrom_append (x : ℝ) (xs ys : List ℝ) :
    lastFrom x (xs ++ ys) = lastFrom (lastFrom x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

private def chain (x : ℝ) : List ℝ → Multiset ℝ
  | [] => 0
  | y :: ys => ({x + y} : Multiset ℝ) + chain y ys

private theorem chain_append (x : ℝ) (xs ys : List ℝ) :
    chain x (xs ++ ys) = chain x xs + chain (lastFrom x xs) ys := by
  induction xs generalizing x with
  | nil => simp [chain, lastFrom]
  | cons z zs ih =>
    simp only [List.cons_append, chain, lastFrom, ih, add_assoc]

/-- Cyclic two-gap spans, with multiplicities. For two gaps there are two spans. -/
def pairSpans (xs : List ℝ) : Multiset ℝ := chain (lastFrom 0 xs) xs

abbrev matchingChain := chain
abbrev matchingLast := lastFrom

@[simp] theorem pairSpans_card (xs : List ℝ) : (pairSpans xs).card = xs.length := by
  have hc (x : ℝ) (ys : List ℝ) : (chain x ys).card = ys.length := by
    induction ys generalizing x with
    | nil => simp [chain]
    | cons y ys ih => simp [chain, ih]
  exact hc _ _

@[simp] theorem pairSpans_sum (xs : List ℝ) : (pairSpans xs).sum = 2 * xs.sum := by
  have hc (x : ℝ) (ys : List ℝ) : (chain x ys).sum = 2 * ys.sum + x - lastFrom x ys := by
    induction ys generalizing x with
    | nil => simp [chain, lastFrom]
    | cons y ys ih =>
      simp only [chain, Multiset.sum_add, Multiset.sum_singleton, List.sum_cons, ih, lastFrom]
      ring
  unfold pairSpans
  rw [hc]
  cases xs <;> simp [lastFrom]

theorem pairSpans_pos {xs : List ℝ} {z : ℝ} (hp : ∀ x ∈ xs, 0 < x)
    (hz : z ∈ pairSpans xs) : 0 < z := by
  have hc (x : ℝ) (ys : List ℝ) (hx : 0 < x) (hy : ∀ y ∈ ys, 0 < y)
      (hz' : z ∈ chain x ys) : 0 < z := by
    induction ys generalizing x with
    | nil => simp [chain] at hz'
    | cons y ys ih =>
      have hp' := hy y (by simp)
      simp only [chain, Multiset.mem_add, Multiset.mem_singleton] at hz'
      rcases hz' with rfl | hz'
      · exact add_pos hx hp'
      · exact ih y hp' (fun y' h => hy y' (by simp [h])) hz'
  cases xs with
  | nil => simp [pairSpans, chain] at hz
  | cons x xs => exact hc _ _ (hp _ (lastFrom_mem x xs)) hp hz

theorem pairSpans_rotate (p q : List ℝ) : pairSpans (p ++ q) = pairSpans (q ++ p) := by
  cases p with
  | nil => simp
  | cons x xs =>
    cases q with
    | nil => simp
    | cons y ys =>
      simp only [pairSpans, lastFrom_append, lastFrom, chain_append, add_comm]

theorem adjacent_mem_pairSpans (p q : List ℝ) (x y : ℝ) :
    x + y ∈ pairSpans (p ++ x :: y :: q) := by
  rw [pairSpans_rotate p]
  simp [pairSpans, chain]

def PairCap (D : ℝ) (xs : List ℝ) : Prop := ∀ x ∈ pairSpans xs, x ≤ D

noncomputable def largestPair (xs : List ℝ) : ℝ :=
  if h : (pairSpans xs).toFinset.Nonempty then (pairSpans xs).toFinset.max' h else 0

theorem largestPair_cap (xs : List ℝ) : PairCap (largestPair xs) xs := by
  intro x hx
  have hmem := Multiset.mem_toFinset.mpr hx
  have hn : (pairSpans xs).toFinset.Nonempty := ⟨x, hmem⟩
  rw [largestPair, dite_eq_left hn]
  exact Finset.le_max' _ _ hmem

theorem largestPair_is_span {xs : List ℝ} (h : xs ≠ []) :
    largestPair xs ∈ pairSpans xs := by
  obtain ⟨x, ys, rfl⟩ := List.exists_cons_of_ne_nil h
  have hm : lastFrom 0 (x :: ys) + x ∈ pairSpans (x :: ys) := by
    simp [pairSpans, chain]
  have hn : (pairSpans (x :: ys)).toFinset.Nonempty := ⟨_, Multiset.mem_toFinset.mpr hm⟩
  rw [largestPair, dite_eq_left hn, ← Multiset.mem_toFinset]
  exact Finset.max'_mem _ _

/-- Unlocking needs an adjacent live sibling, so a strict size cap follows;
    the lost weight is no more than the cut gap's length. -/
theorem Focus.unlock (c : Focus) {D : ℝ} (h : Valid c.source)
    (hcap : PairCap D (gaps c.source)) (hm : c.on.marked = true) :
    19 * c.on.gap < 10 * D ∧ c.on.old.weight ≤ c.on.gap := by
  have ht := h.1 c.on.old (by simp [Focus.source])
  have hs : gaps c.source = gaps c.pre ++ c.on.old.gaps ++ gaps c.post := by
    simp [Focus.source, List.append_assoc]
  cases he : c.on with
  | unmarked g => simp [he] at hm
  | first g r =>
    simp only [he, Target.old, Block.Valid, Block.gaps, Target.gap, Block.weight,
      List.append_assoc, List.cons_append, List.nil_append] at ht hs ⊢
    have hp := hcap (g + r) (by rw [hs]; exact adjacent_mem_pairSpans _ _ _ _)
    exact ⟨by linarith [ht.2.2, le_max_left g r, min_le_right g r], min_le_left _ _⟩
  | second l g =>
    simp only [he, Target.old, Block.Valid, Block.gaps, Target.gap, Block.weight,
      List.append_assoc, List.cons_append, List.nil_append] at ht hs ⊢
    have hp := hcap (l + g) (by rw [hs]; exact adjacent_mem_pairSpans _ _ _ _)
    exact ⟨by linarith [ht.2.2, le_max_right l g, min_le_left l g], min_le_right _ _⟩

theorem Focus.unlock_normalized (c : Focus) {D : ℝ} (h : Valid c.source)
    (hcap : PairCap D (gaps c.source)) (hD : 0 < D) (hm : c.on.marked = true) :
    19 * (c.on.gap / D) < 10 ∧ c.on.old.weight / D ≤ c.on.gap / D := by
  obtain ⟨hg, hw⟩ := c.unlock h hcap hm
  exact ⟨by rwa [← mul_div_assoc, div_lt_iff₀ hD], div_le_div_of_nonneg_right hw hD.le⟩

/-- Lost mark weight, including the unmarked case, in physical units. -/
theorem Focus.unlock_bonus (c : Focus) {D : ℝ} (h : Valid c.source)
    (hcap : PairCap D (gaps c.source)) :
    c.on.old.weight ≤ if 19 * c.on.gap ≤ 10 * D then c.on.gap else 0 := by
  cases hm : c.on.marked with
  | true =>
    obtain ⟨hcap', hw⟩ := c.unlock h hcap hm
    rwa [ite_eq_left hcap'.le]
  | false =>
    have hw : c.on.old.weight = 0 := by
      revert hm
      cases c.on <;> simp [Block.weight]
    have hp : 0 < c.on.gap := gaps_pos h (by rw [c.gaps_source]; simp)
    rw [hw]
    split <;> linarith

private theorem balance_normalized {D a b : ℝ} (hD : 0 < D) :
    (9 * max a b < 10 * min a b) ↔ 9 * (max a b / D) < 10 * (min a b / D) := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hD]

theorem newborn_marked_normalized_iff {D a b : ℝ} (hD : 0 < D) :
    newborn a b = [.siblings a b] ↔ 9 * (max a b / D) < 10 * (min a b / D) :=
  (newborn_marked_iff a b).trans (balance_normalized hD)

/-- Relocking is tested on the sorted normalized children. It charges exactly
    the smaller child, in units of the pre-cut cap. Physical order is unchanged. -/
theorem relock_normalized {D a b : ℝ} (hD : 0 < D) :
    mass (newborn a b) =
      D * (if 9 * (max a b / D) < 10 * (min a b / D) then min a b / D else 0) := by
  rw [mass_newborn]
  have he := balance_normalized (a := a) (b := b) hD
  by_cases h : 9 * max a b < 10 * min a b
  · simp [h, he.mp h, hD.ne', mul_div_cancel₀]
  · simp [h, mt he.mpr h]

end CyclicPairs

section Entropy

open Real (negMulLog)

noncomputable def H₁ (xs : List ℝ) : ℝ := (xs.map negMulLog).sum

noncomputable def H₂ (xs : List ℝ) : ℝ := ((pairSpans xs).map negMulLog).sum

noncomputable def potential (T ε : ℝ) (s : State) : ℝ :=
  H₂ (gaps s) - T * H₁ (gaps s) - ε * mass s

noncomputable def entropyObjective (T a b : ℝ) : ℝ :=
  negMulLog (1 - a) + negMulLog (1 - b) + (1 + T) * negMulLog (a + b) -
    T * (negMulLog a + negMulLog b)

noncomputable def scalarObjective (T ε a b : ℝ) : ℝ :=
  entropyObjective T a b + ε * (if 19 * (a + b) ≤ 10 then a + b else 0) -
    ε * (if 9 * b < 10 * a then a else 0)

private theorem Focus.H₁_change (c : Focus) {a b : ℝ} (hab : a + b = c.on.gap) :
    H₁ (gaps (c.cut a b)) - H₁ (gaps c.source) =
      negMulLog a + negMulLog b - negMulLog (a + b) := by
  simp only [H₁, c.gaps_cut, c.gaps_source, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons, ← hab]
  ring

private theorem Focus.spans_before (c : Focus) {r : ℝ} {rs : List ℝ}
    (hr : c.right ++ c.left = r :: rs) :
    pairSpans (gaps c.source) = ({lastFrom r rs + c.on.gap} : Multiset ℝ) +
      ({c.on.gap + r} : Multiset ℝ) + chain r rs := by
  rw [c.gaps_source, pairSpans_rotate c.left]
  simp only [List.cons_append, hr, pairSpans, lastFrom, chain, add_assoc]

private theorem Focus.spans_after (c : Focus) {r : ℝ} {rs : List ℝ}
    (hr : c.right ++ c.left = r :: rs) (a b : ℝ) :
    pairSpans (gaps (c.cut a b)) = ({lastFrom r rs + a} : Multiset ℝ) +
      ({a + b} : Multiset ℝ) + ({b + r} : Multiset ℝ) + chain r rs := by
  rw [c.gaps_cut, pairSpans_rotate c.left]
  simp only [List.cons_append, hr, pairSpans, lastFrom, chain, add_assoc]

private theorem Focus.H₂_change (c : Focus) {r : ℝ} {rs : List ℝ}
    (hr : c.right ++ c.left = r :: rs) {a b : ℝ} (hab : a + b = c.on.gap) :
    H₂ (gaps (c.cut a b)) - H₂ (gaps c.source) =
      negMulLog (lastFrom r rs + a) - negMulLog (lastFrom r rs + (a + b)) +
      negMulLog (b + r) - negMulLog ((a + b) + r) + negMulLog (a + b) := by
  simp only [H₂, c.spans_before hr, c.spans_after hr, ← hab, Multiset.map_add,
    Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton]
  ring

/-- Concavity makes `f (u - s) - f u` increase with the previous pair span `u`. -/
private theorem entropy_remove_le {x u s : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hs : 0 < s) :
    negMulLog x - negMulLog (x + s) ≤ negMulLog u - negMulLog (u + s) := by
  let t := s / (u + s - x)
  have hd : 0 < u + s - x := by linarith
  have h₀ : 0 ≤ t := div_nonneg hs.le hd.le
  have h₁ : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hsum : (1 - t) + t = 1 := by ring
  have hx' : x ∈ Set.Ici (0 : ℝ) := hx
  have hu' : u + s ∈ Set.Ici (0 : ℝ) := by change 0 ≤ u + s; linarith
  have hleft : (1 - t) * x + t * (u + s) = x + s := by
    have ht : t * (u + s - x) = s := div_mul_cancel₀ _ hd.ne'
    linarith
  have hright : t * x + (1 - t) * (u + s) = u := by linarith only [hleft]
  have hL := Real.concaveOn_negMulLog.2 hx' hu' (sub_nonneg.mpr h₁) h₀ hsum
  have hR := Real.concaveOn_negMulLog.2 hx' hu' h₀ (sub_nonneg.mpr h₁) (by linarith only [hsum])
  simp only [smul_eq_mul, hleft] at hL
  simp only [smul_eq_mul, hright] at hR
  linarith only [hL, hR]

private theorem entropy_scale (D x : ℝ) (hD : 0 < D) :
    negMulLog x = D * negMulLog (x / D) + (x / D) * negMulLog D := by
  simpa [hD.ne', add_comm] using Real.negMulLog_mul (x / D) D

private theorem H₁_scale (D a b : ℝ) (hD : 0 < D) :
    negMulLog a + negMulLog b - negMulLog (a + b) =
      D * (negMulLog (a / D) + negMulLog (b / D) - negMulLog (a / D + b / D)) := by
  simp only [entropy_scale D a hD, entropy_scale D b hD, entropy_scale D (a + b) hD, add_div]
  ring

private theorem H₂_scale (D l r a b : ℝ) (hD : 0 < D) :
    negMulLog (l + a) - negMulLog (l + (a + b)) +
      negMulLog (b + r) - negMulLog ((a + b) + r) + negMulLog (a + b) =
    D * (negMulLog (l / D + a / D) - negMulLog (l / D + (a / D + b / D)) +
      negMulLog (b / D + r / D) - negMulLog ((a / D + b / D) + r / D) +
      negMulLog (a / D + b / D)) := by
  simp only [entropy_scale D (l + a) hD, entropy_scale D (l + (a + b)) hD,
    entropy_scale D (b + r) hD, entropy_scale D ((a + b) + r) hD,
    entropy_scale D (a + b) hD, add_div]
  ring

private theorem normalized_neighbor {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hc : x + s ≤ 1) :
    negMulLog x - negMulLog (x + s) ≤ negMulLog (1 - s) := by
  have h := entropy_remove_le hx (show x ≤ 1 - s by linarith) hs
  rw [sub_add_cancel, Real.negMulLog_one, sub_zero] at h
  exact h

private theorem entropyObjective_comm (T a b : ℝ) : entropyObjective T a b = entropyObjective T b a := by
  unfold entropyObjective
  rw [add_comm b a]
  ring

private theorem Focus.around_exists (c : Focus) (hn : 2 ≤ (gaps c.source).length) :
    ∃ r rs, c.right ++ c.left = r :: rs := by
  apply List.exists_cons_of_ne_nil
  intro hz
  obtain ⟨hr, hl⟩ := List.append_eq_nil_iff.mp hz
  simp [hl, hr] at hn

private theorem Focus.entropy_increment_le (c : Focus) {a b D T : ℝ}
    (h : Valid c.source) (ha : 0 < a) (hb : 0 < b) (hab : a + b = c.on.gap)
    (hn : 2 ≤ (gaps c.source).length) (hcap : PairCap D (gaps c.source)) :
    0 < D ∧ (a + b) / D ≤ 1 ∧
    H₂ (gaps (c.cut a b)) - H₂ (gaps c.source) -
      T * (H₁ (gaps (c.cut a b)) - H₁ (gaps c.source)) ≤
      D * entropyObjective T (a / D) (b / D) := by
  obtain ⟨r, rs, hr⟩ := c.around_exists hn
  let l := lastFrom r rs
  have hmem (x : ℝ) (hx : x ∈ r :: rs) : x ∈ gaps c.source := by
    rw [← hr, List.mem_append] at hx
    rw [c.gaps_source, List.mem_append, List.mem_cons]
    rcases hx with hR | hL
    · exact Or.inr (Or.inr hR)
    · exact Or.inl hL
  have hlp := gaps_pos h (hmem l (lastFrom_mem r rs))
  have hrp := gaps_pos h (hmem r (by simp))
  have hlcap := hcap (l + c.on.gap) (by rw [c.spans_before hr]; simp [l])
  have hrcap := hcap (c.on.gap + r) (by rw [c.spans_before hr]; simp)
  have hD : 0 < D := by linarith
  refine ⟨hD, (div_le_iff₀ hD).mpr (by linarith), ?_⟩
  have hLcap : l / D + a / D + b / D ≤ 1 := by
    rw [← add_div, ← add_div, div_le_iff₀ hD]
    linarith
  have hRcap : b / D + r / D + a / D ≤ 1 := by
    rw [← add_div, ← add_div, div_le_iff₀ hD]
    linarith
  have hL := normalized_neighbor (add_nonneg (div_nonneg hlp.le hD.le) (div_nonneg ha.le hD.le))
    (div_pos hb hD) hLcap
  have hR := normalized_neighbor (add_nonneg (div_nonneg hb.le hD.le) (div_nonneg hrp.le hD.le))
    (div_pos ha hD) hRcap
  rw [show l / D + a / D + b / D = l / D + (a / D + b / D) by ring] at hL
  rw [show b / D + r / D + a / D = (a / D + b / D) + r / D by ring] at hR
  rw [c.H₁_change hab, c.H₂_change hr hab, H₁_scale D a b hD, H₂_scale D l r a b hD]
  unfold entropyObjective
  have hLR := mul_le_mul_of_nonneg_left (add_le_add hL hR) hD.le
  linarith only [hLR]

/-- The actual marked insertion increment is bounded by the scalar objective
    used in the rational certificate. Any pre-cut pair cap works. -/
theorem Focus.increment_le (c : Focus) {a b D T ε : ℝ}
    (h : Valid c.source) (ha : 0 < a) (hb : 0 < b) (hab : a + b = c.on.gap)
    (hn : 2 ≤ (gaps c.source).length) (hcap : PairCap D (gaps c.source)) (hε : 0 ≤ ε) :
    let A := min a b / D
    let B := max a b / D
    0 < D ∧ 0 ≤ A ∧ A ≤ B ∧ A + B ≤ 1 ∧
      potential T ε (c.cut a b) - potential T ε c.source ≤ D * scalarObjective T ε A B := by
  dsimp only
  obtain ⟨hD, hg, hent⟩ := c.entropy_increment_le h ha hb hab hn hcap (T := T)
  have hsum : min a b / D + max a b / D = (a + b) / D := by
    rw [← add_div, min_add_max]
  refine ⟨hD, div_nonneg (le_min ha.le hb.le) hD.le,
    div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (le_max_left _ _)) hD.le,
    hsum ▸ hg, ?_⟩
  have hsort : entropyObjective T (a / D) (b / D) =
      entropyObjective T (min a b / D) (max a b / D) := by
    rcases le_total a b with h₀ | h₀
    · rw [min_eq_left h₀, max_eq_right h₀]
    · rw [min_eq_right h₀, max_eq_left h₀, entropyObjective_comm]
  have hbonus : c.on.old.weight ≤
      D * (if 19 * (min a b / D + max a b / D) ≤ 10 then min a b / D + max a b / D else 0) := by
    have hu := c.unlock_bonus h hcap
    rw [hsum, hab]
    have he : (19 * (c.on.gap / D) ≤ 10) ↔ (19 * c.on.gap ≤ 10 * D) := by
      rw [← mul_div_assoc, div_le_iff₀ hD]
    by_cases hh : 19 * c.on.gap ≤ 10 * D
    · rw [ite_eq_left hh] at hu
      rw [ite_eq_left (he.mpr hh), mul_comm D, div_mul_cancel₀ _ hD.ne']
      exact hu
    · rw [ite_eq_right hh] at hu
      rw [ite_eq_right (mt he.mp hh), mul_zero]
      exact hu
  have hpen := relock_normalized (a := a) (b := b) hD
  have hmass := c.mass_change a b
  rw [hsort] at hent
  have hm := mul_le_mul_of_nonneg_left hbonus hε
  unfold potential scalarObjective
  linarith only [hent, hm, congrArg (fun w => ε * w) hpen, congrArg (fun w => ε * w) hmass]

/-- Interface from a bound on the sorted scalar triangle to an actual insertion
    inequality at the largest pre-cut cyclic pair span. -/
theorem MarkedStep.increment_le_of_scalar {s t : State} (h : MarkedStep s t)
    (hv : Valid s) (hn : 2 ≤ (gaps s).length) {T ε K : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a + b ≤ 1 → scalarObjective T ε a b ≤ K) :
    potential T ε t - potential T ε s ≤ largestPair (gaps s) * K := by
  cases h with
  | cut c ha hb hab =>
    obtain ⟨hD, hA, hAB, hsum, hinc⟩ := c.increment_le hv ha hb hab hn (largestPair_cap _) hε
    exact hinc.trans (mul_le_mul_of_nonneg_left (hK _ _ hA hAB hsum) hD.le)

/-- This specialization leaves only the inequality certified by `certificate.py`.
    It does not assert that the external certificate has been checked by Lean. -/
theorem MarkedStep.increment_le_24939 {s t : State} (h : MarkedStep s t)
    (hv : Valid s) (hn : 2 ≤ (gaps s).length)
    (hK : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a + b ≤ 1 →
      scalarObjective (5411 / 20000) (1 / 2000) a b ≤ 34589 / 49878) :
    potential (5411 / 20000) (1 / 2000) t - potential (5411 / 20000) (1 / 2000) s ≤
      largestPair (gaps s) * (34589 / 49878) :=
  h.increment_le_of_scalar hv hn (by norm_num) hK

end Entropy

end ErasedKnot
