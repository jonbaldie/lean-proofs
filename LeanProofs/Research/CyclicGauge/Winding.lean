import LeanProofs.Research.CyclicGauge.Model

namespace LeanProofs.CyclicGauge

variable {n : Nat}

def Gauge.step (g : Gauge n) : Int :=
  (g.dst.val : Int) - (g.src.val : Int) + (n : Int) * g.turn

private inductive Arc (edges : List (Gauge n)) : Fin n → Fin n → Type where
  | forward (e : Gauge n) (he : e ∈ edges) : Arc edges e.src e.dst
  | backward (e : Gauge n) (he : e ∈ edges) : Arc edges e.dst e.src

private def Arc.gain : Arc edges a b → Int
  | .forward e _ => e.turn
  | .backward e _ => -e.turn

private def Arc.cost : Arc edges a b → Int
  | .forward e _ => e.cap
  | .backward e _ => -e.cap

private def Arc.reverse : Arc edges a b → Arc edges b a
  | .forward e he => .backward e he
  | .backward e he => .forward e he

private theorem Arc.gain_reverse (e : Arc edges a b) : e.reverse.gain = -e.gain := by
  cases e <;> simp [Arc.reverse, Arc.gain]

private def Arc.step : Arc edges a b → Int
  | .forward e _ => e.step
  | .backward e _ => -e.step

private theorem Arc.step_eq {edges : List (Gauge n)} {a b : Fin n} (e : Arc edges a b) :
    e.step = (b.val : Int) - (a.val : Int) + (n : Int) * e.gain := by
  cases e with
  | forward e _ => rfl
  | backward e _ => simp only [Arc.step, Gauge.step, Arc.gain, Int.mul_neg]; omega

private theorem Arc.span_bound {edges : List (Gauge n)} {a b : Fin n} (e : Arc edges a b)
    {M : Nat} (span : ∀ g ∈ edges, g.step.natAbs ≤ M) : e.step.natAbs ≤ M := by
  cases e with
  | forward g hg => exact span g hg
  | backward g hg => simpa [Arc.step] using span g hg

private theorem Arc.tight (p : Fin n → Rat) (t : Rat)
    (htight : ∀ e ∈ edges, p e.dst - p e.src + (e.turn : Rat) * t = (e.cap : Rat))
    (e : Arc edges a b) : p b - p a + (e.gain : Rat) * t = (e.cost : Rat) := by
  cases e with
  | forward e he => exact htight e he
  | backward e he =>
    have h := congrArg Neg.neg (htight e he)
    simpa [Arc.gain, Arc.cost, Rat.neg_mul, Rat.neg_add, Rat.neg_sub] using h

private inductive Walk (edges : List (Gauge n)) : Fin n → Fin n → Type where
  | nil : Walk edges a a
  | cons : Arc edges a b → Walk edges b c → Walk edges a c

private def Walk.gain : Walk edges a b → Int
  | .nil => 0
  | .cons e w => e.gain + w.gain

private def Walk.cost : Walk edges a b → Int
  | .nil => 0
  | .cons e w => e.cost + w.cost

private def Walk.starts {edges : List (Gauge n)} : Walk edges a b → List (Fin n)
  | .nil => []
  | @Walk.cons _ _ a _ _ _ w => a :: w.starts

/-- A signed closed walk with distinct starts has winding `d` and cost `k` after orienting its winding nonnegatively. -/
def CycleSource (edges : List (Gauge n)) (d : Nat) (k : Int) : Prop :=
  ∃ a : Fin n, ∃ w : Walk edges a a, w.starts.Nodup ∧
    ((w.gain = (d : Int) ∧ w.cost = k) ∨ (w.gain = -(d : Int) ∧ w.cost = -k))

private def Walk.enlarge {edges larger : List (Gauge n)} (incl : ∀ g ∈ edges, g ∈ larger) :
    Walk edges a b → Walk larger a b
  | .nil => .nil
  | .cons (.forward g hg) w => .cons (.forward g (incl g hg)) (w.enlarge incl)
  | .cons (.backward g hg) w => .cons (.backward g (incl g hg)) (w.enlarge incl)

private theorem Walk.enlarge_data {edges larger : List (Gauge n)}
    (incl : ∀ g ∈ edges, g ∈ larger) (w : Walk edges a b) :
    (w.enlarge incl).starts = w.starts ∧ (w.enlarge incl).gain = w.gain ∧
      (w.enlarge incl).cost = w.cost := by
  induction w with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e w ih =>
    cases e <;> simp [Walk.enlarge, Walk.starts, Walk.gain, Walk.cost, Arc.gain, Arc.cost, ih]

theorem CycleSource.mono {edges larger : List (Gauge n)} {d : Nat} {k : Int}
    (h : CycleSource edges d k) (incl : ∀ g ∈ edges, g ∈ larger) : CycleSource larger d k := by
  obtain ⟨a, w, hn, hs⟩ := h
  obtain ⟨hstarts, hgain, hcost⟩ := w.enlarge_data incl
  exact ⟨a, w.enlarge incl, hstarts ▸ hn, by simpa only [hgain, hcost] using hs⟩

private theorem length_le_ring {cuts : List (Fin n)} (h : cuts.Nodup) : cuts.length ≤ n := by
  simpa using h.length_le_of_subset (l₂ := List.finRange n) (fun {i} _ => List.mem_finRange i)

private def Walk.vertices {edges : List (Gauge n)} (w : Walk edges a b) : List (Fin n) :=
  w.starts ++ [b]

private def Walk.append (w : Walk edges a b) (v : Walk edges b c) : Walk edges a c :=
  match w with
  | .nil => v
  | .cons e u => .cons e (u.append v)

private theorem Walk.gain_append (w : Walk edges a b) (v : Walk edges b c) :
    (w.append v).gain = w.gain + v.gain := by
  induction w with
  | nil => simp [Walk.append, Walk.gain]
  | cons e w ih => simp [Walk.append, Walk.gain, ih, Int.add_assoc]

private theorem Walk.starts_append (w : Walk edges a b) (v : Walk edges b c) :
    (w.append v).starts = w.starts ++ v.starts := by
  induction w with
  | nil => rfl
  | cons e w ih => simp [Walk.append, Walk.starts, ih]

private def Walk.reverse : Walk edges a b → Walk edges b a
  | .nil => .nil
  | .cons e w => w.reverse.append (.cons e.reverse .nil)

private theorem Walk.gain_reverse (w : Walk edges a b) : w.reverse.gain = -w.gain := by
  induction w with
  | nil => simp [Walk.reverse, Walk.gain]
  | cons e w ih =>
    simp only [Walk.reverse, Walk.gain_append, Walk.gain, Arc.gain_reverse, ih]
    omega

private theorem Walk.tight (p : Fin n → Rat) (t : Rat)
    (htight : ∀ e ∈ edges, p e.dst - p e.src + (e.turn : Rat) * t = (e.cap : Rat))
    (w : Walk edges a b) : p b - p a + (w.gain : Rat) * t = (w.cost : Rat) := by
  induction w with
  | nil => simp [Walk.gain, Walk.cost, Rat.sub_self, Rat.zero_mul, Rat.zero_add]
  | cons e w ih =>
    have he := e.tight p t htight
    simp only [Walk.gain, Walk.cost, Rat.intCast_add, Rat.add_mul]
    grind only

private theorem Walk.split_at_vertex (w : Walk edges a b) (hx : x ∈ w.vertices) :
    ∃ u : Walk edges a x, ∃ v : Walk edges x b, w = u.append v := by
  induction w with
  | @nil a =>
    have h : x = a := by simpa [Walk.vertices, Walk.starts] using hx
    subst x
    exact ⟨.nil, .nil, rfl⟩
  | @cons a y b e w ih =>
    simp only [Walk.vertices, Walk.starts, List.cons_append, List.mem_cons] at hx
    rcases hx with h | h
    · subst x
      exact ⟨.nil, .cons e w, rfl⟩
    · rcases ih h with ⟨u, v, rfl⟩
      exact ⟨.cons e u, v, rfl⟩

private def Walk.step {edges : List (Gauge n)} (w : Walk edges a b) : Int :=
  (b.val : Int) - (a.val : Int) + (n : Int) * w.gain

private theorem Walk.step_cons {edges : List (Gauge n)} {a b c : Fin n}
    (e : Arc edges a b) (w : Walk edges b c) : (Walk.cons e w).step = e.step + w.step := by
  simp only [Walk.step, Walk.gain, e.step_eq, Int.mul_add]
  omega

private theorem Walk.span_bound {edges : List (Gauge n)} {M : Nat}
    (span : ∀ e ∈ edges, e.step.natAbs ≤ M) (w : Walk edges a b) :
    w.step.natAbs ≤ M * w.starts.length := by
  induction w with
  | nil => simp [Walk.step, Walk.gain, Walk.starts]
  | cons e w ih =>
    rw [Walk.step_cons, Walk.starts, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (e.span_bound span) ih)

private theorem Walk.closed_span {edges : List (Gauge n)} {a : Fin n}
    (w : Walk edges a a) {d : Nat} (h : w.gain = (d : Int) ∨ w.gain = -(d : Int)) :
    w.step.natAbs = n * d := by
  rcases h with h | h <;> simp [Walk.step, Int.natAbs_mul, h]

theorem cycleSource_le_span {edges : List (Gauge n)} {d M : Nat} {k : Int}
    (h : CycleSource edges d k)
    (span : ∀ e ∈ edges, -(M : Int) ≤ e.step ∧ e.step ≤ (M : Int)) : d ≤ M := by
  obtain ⟨a, w, hnodup, hsign⟩ := h
  have hstep := w.span_bound (M := M) (fun e he => by have h := span e he; omega)
  rw [w.closed_span (hsign.imp And.left And.left)] at hstep
  have h := Nat.le_trans hstep (Nat.mul_le_mul_left M (length_le_ring hnodup))
  rw [Nat.mul_comm M n] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.zero_lt_of_lt a.isLt)

private theorem Walk.span_bound_of_mem {edges : List (Gauge n)} {M : Nat} {i : Fin n}
    (span : ∀ e ∈ edges, e.step.natAbs ≤ M)
    (cut : ∀ e ∈ edges, e.src = i ∨ e.dst = i → e.step.natAbs < M)
    (w : Walk edges a b) (hi : i ∈ w.starts) : w.step.natAbs < M * w.starts.length := by
  induction w with
  | nil => simp [Walk.starts] at hi
  | cons e w ih =>
    rw [Walk.step_cons, Walk.starts, List.length_cons, Nat.mul_succ, Nat.add_comm]
    apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rcases List.mem_cons.mp hi with rfl | hi
    · apply Nat.add_lt_add_of_lt_of_le _ (w.span_bound span)
      cases e with
      | forward g hg => exact cut g hg (Or.inl rfl)
      | backward g hg => simpa [Arc.step] using cut g hg (Or.inr rfl)
    · exact Nat.add_lt_add_of_le_of_lt (e.span_bound span) (ih hi)

theorem cycleSource_lt_span_of_cut {edges : List (Gauge n)} {d M : Nat} {k : Int}
    (h : CycleSource edges d k)
    (span : ∀ e ∈ edges, -(M : Int) ≤ e.step ∧ e.step ≤ (M : Int))
    (hM : 0 < M) (i : Fin n)
    (cut : ∀ e ∈ edges, e.src = i ∨ e.dst = i → e.step.natAbs < M) : d < M := by
  obtain ⟨a, w, hnodup, hsign⟩ := h
  have habs (e : Gauge n) (he : e ∈ edges) : e.step.natAbs ≤ M := by
    have h := span e he
    omega
  have hstep : w.step.natAbs < M * n := by
    by_cases hi : i ∈ w.starts
    · exact Nat.lt_of_lt_of_le (w.span_bound_of_mem habs cut hi)
        (Nat.mul_le_mul_left M (length_le_ring hnodup))
    · have hlen := length_le_ring (List.nodup_cons.mpr ⟨hi, hnodup⟩)
      exact Nat.lt_of_le_of_lt (w.span_bound habs)
        (Nat.mul_lt_mul_of_pos_left hlen hM)
  rw [w.closed_span (hsign.imp And.left And.left), Nat.mul_comm M n] at hstep
  exact Nat.lt_of_mul_lt_mul_left hstep

private theorem CycleSource.lt_ring {edges : List (Gauge n)} {d : Nat} {k : Int}
    (h : CycleSource edges d k) : d < n := by
  have hbound := cycleSource_le_span (M := n - 1) h (fun e _ => by
    have hlo := e.step_lo
    have hhi := e.step_hi
    change -(n : Int) < e.step at hlo
    change e.step < (n : Int) at hhi
    omega)
  obtain ⟨a, _⟩ := h
  have := a.isLt
  omega

-- A repeated vertex lets us remove a closed prefix of the shortened walk.
private theorem Walk.erase_loops {edges : List (Gauge n)}
    (hzero : ∀ {x : Fin n} (c : Walk edges x x), c.starts.Nodup → c.gain = 0)
    (w : Walk edges a b) : ∃ v : Walk edges a b, v.vertices.Nodup ∧ v.gain = w.gain := by
  induction w with
  | nil => exact ⟨.nil, by simp [Walk.vertices, Walk.starts], rfl⟩
  | @cons a y b e w ih =>
    obtain ⟨s, hs, hgain⟩ := ih
    by_cases ha : a ∈ s.vertices
    · obtain ⟨u, v, rfl⟩ := s.split_at_vertex ha
      have hvertices : (u.append v).vertices = u.starts ++ v.vertices := by
        simp only [Walk.vertices, Walk.starts_append, List.append_assoc]
      rw [hvertices] at hs
      obtain ⟨hu, hv, hdisjoint⟩ := List.nodup_append.mp hs
      have ha' : a ∈ v.vertices := by cases v <;> simp [Walk.vertices, Walk.starts]
      have hnodup : (Walk.cons e u).starts.Nodup :=
        List.nodup_cons.mpr ⟨fun hau => hdisjoint a hau a ha' rfl, hu⟩
      have hcycle := hzero (.cons e u) hnodup
      simp only [Walk.gain] at hcycle
      rw [Walk.gain_append] at hgain
      refine ⟨v, hv, ?_⟩
      simp only [Walk.gain]
      omega
    · exact ⟨.cons e s, List.nodup_cons.mpr ⟨ha, hs⟩, by simp [Walk.gain, hgain]⟩

private theorem Walk.closed_gain_zero {edges : List (Gauge n)}
    (hzero : ∀ {x : Fin n} (c : Walk edges x x), c.starts.Nodup → c.gain = 0)
    (w : Walk edges a a) : w.gain = 0 := by
  obtain ⟨v, hv, hg⟩ := w.erase_loops hzero
  rw [← hg]
  cases v with
  | nil => rfl
  | cons e u =>
    have h : a ∈ u.vertices := by simp [Walk.vertices]
    exact False.elim ((List.nodup_cons.mp hv).1 h)

private theorem Walk.gain_cast_dst (h : b = c) (w : Walk edges a b) :
    (h ▸ w : Walk edges a c).gain = w.gain := by
  cases h
  rfl

private noncomputable def componentRoot {n : Nat}
    (reachable : Fin n → Prop) (h : ∃ r, reachable r) : Fin n :=
  Classical.choose h

private theorem potential_of_zero_cycles {edges : List (Gauge n)}
    (hzero : ∀ {x : Fin n} (w : Walk edges x x), w.gain = 0) :
    ∃ q : Fin n → Int, ∀ e ∈ edges, q e.dst - q e.src + e.turn = 0 := by
  let reachable (x r : Fin n) := Nonempty (Walk edges x r)
  have self (x : Fin n) : ∃ r, reachable x r := ⟨x, ⟨.nil⟩⟩
  let root (x : Fin n) := componentRoot (reachable x) (self x)
  let path (x : Fin n) : Walk edges x (root x) :=
    Classical.choice (Classical.choose_spec (self x))
  refine ⟨fun x => (path x).gain, ?_⟩
  intro e he
  have hreach : reachable e.src = reachable e.dst := by
    funext r
    apply propext
    constructor
    · rintro ⟨w⟩
      exact ⟨.cons (.backward e he) w⟩
    · rintro ⟨w⟩
      exact ⟨.cons (.forward e he) w⟩
  have hroot : root e.src = root e.dst := by
    unfold root
    congr
  let fromDst : Walk edges e.dst (root e.src) := hroot.symm ▸ path e.dst
  have hd : fromDst.gain = (path e.dst).gain := Walk.gain_cast_dst hroot.symm _
  have hz := hzero ((Walk.cons (.forward e he) fromDst).append (path e.src).reverse)
  simp only [Walk.gain_append, Walk.gain_reverse, Walk.gain, Arc.gain, hd] at hz
  dsimp only
  omega

theorem winding_or_source {n : Nat} (edges : List (Gauge n)) (p : Fin n → Rat) (t : Rat)
    (htight : ∀ e ∈ edges, p e.dst - p e.src + (e.turn : Rat) * t = (e.cap : Rat)) :
    (∃ q : Fin n → Int, ∀ e ∈ edges, q e.dst - q e.src + e.turn = 0) ∨
    (∃ d : Nat, 0 < d ∧ d < n ∧ ∃ k : Int, CycleSource edges d k ∧ (d : Rat) * t = (k : Rat)) := by
  classical
  by_cases hzero : ∀ (a : Fin n) (c : Walk edges a a), c.starts.Nodup → c.gain = 0
  · left
    apply potential_of_zero_cycles
    intro a w
    exact w.closed_gain_zero (hzero _)
  · right
    simp only [Classical.not_forall] at hzero
    obtain ⟨a, c, hnodup, hnz⟩ := hzero
    have h := c.tight p t htight
    simp only [Rat.sub_self, Rat.zero_add] at h
    have hcert : ∃ k : Int, CycleSource edges c.gain.natAbs k ∧
        (c.gain.natAbs : Rat) * t = (k : Rat) := by
      by_cases hnonneg : 0 ≤ c.gain
      · have hd := Int.natAbs_of_nonneg hnonneg
        refine ⟨c.cost, ⟨a, c, hnodup, Or.inl ⟨hd.symm, rfl⟩⟩, ?_⟩
        rwa [← Rat.intCast_natCast, hd]
      · have hd := Int.ofNat_natAbs_of_nonpos (show c.gain ≤ 0 by omega)
        refine ⟨-c.cost, ⟨a, c, hnodup, Or.inr ⟨by omega, by simp⟩⟩, ?_⟩
        rw [← Rat.intCast_natCast, hd, Rat.intCast_neg, Rat.neg_mul, h, Rat.intCast_neg]
    obtain ⟨k, hsource, htotal⟩ := hcert
    exact ⟨c.gain.natAbs, Int.natAbs_pos.mpr hnz, hsource.lt_ring, k, hsource, htotal⟩

end LeanProofs.CyclicGauge
