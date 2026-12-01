import Std

namespace LeanProofs.TripleMoves.GraphOrder

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v, adj v v = false
  symmetric : ∀ v w, adj v w = adj w v
  active : Fin n → Bool

variable {n : Nat}

namespace Graph

def neighbors (G : Graph n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (G.adj v)

def degree (G : Graph n) (v : Fin n) : Nat := (G.neighbors v).length

def activeDegree (G : Graph n) (v : Fin n) : Nat := (G.neighbors v).countP G.active

def AllNeighborsActive (G : Graph n) (v : Fin n) : Prop :=
  ∀ w, G.adj v w = true → G.active w = true

def load (G : Graph n) (q : Fin n → Int) (v : Fin n) : Int :=
  ((G.neighbors v).map q).sum - (G.degree v : Int) * q v

@[simp] theorem mem_neighbors (G : Graph n) (v w : Fin n) :
    w ∈ G.neighbors v ↔ G.adj v w = true := by
  simp [neighbors, List.mem_finRange]

theorem activeDegree_le_degree (G : Graph n) (v : Fin n) :
    G.activeDegree v ≤ G.degree v := List.countP_le_length

theorem activeDegree_eq_degree_iff (G : Graph n) (v : Fin n) :
    G.activeDegree v = G.degree v ↔ G.AllNeighborsActive v := by
  simp [activeDegree, degree, AllNeighborsActive, List.countP_eq_length]

end Graph

def IsActiveOrder (G : Graph n) (order : List (Fin n)) : Prop :=
  order.Nodup ∧ ∀ v, v ∈ order ↔ G.active v = true

def CommonOrder (G : Graph n) (lower upper : Fin n → Nat) (order : List (Fin n)) : Prop :=
  IsActiveOrder G order ∧ ∀ v, G.active v = true → G.AllNeighborsActive v →
    (((lower v : Int) = (G.degree v : Int) - 1) →
      ∃ w, G.adj v w = true ∧ order.idxOf w < order.idxOf v) ∧
    (((upper v : Int) = (G.degree v : Int) - 1) →
      ∃ w, G.adj v w = true ∧ order.idxOf v < order.idxOf w)

def indicator {α : Type} (p : α → Bool) (v : α) : Int := if p v then 1 else 0

def fired (order : List (Fin n)) (k : Nat) (v : Fin n) : Bool :=
  decide (order.idxOf v < k)

def prefixScript (order : List (Fin n)) (k : Nat) : Fin n → Int :=
  indicator (fired order k)

def prefixCount (G : Graph n) (order : List (Fin n)) (k : Nat) (v : Fin n) : Nat :=
  (G.neighbors v).countP (fired order k)

def onceTarget (G : Graph n) (v : Fin n) : Int := G.load (indicator G.active) v

def PrefixSafe (G : Graph n) (lower upper : Fin n → Nat) (order : List (Fin n)) : Prop :=
  ∀ k ≤ order.length, ∀ v,
    min 0 (onceTarget G v) - (lower v : Int) ≤ G.load (prefixScript order k) v ∧
    G.load (prefixScript order k) v ≤ max 0 (onceTarget G v) + (upper v : Int)

def SafeOncePositive (G : Graph n) (lower upper : Fin n → Nat)
    (order : List (Fin n)) : Prop := IsActiveOrder G order ∧ PrefixSafe G lower upper order

theorem fired_iff_mem_take (order : List (Fin n)) (k : Nat) (hk : k ≤ order.length)
    (v : Fin n) : fired order k v = true ↔ v ∈ order.take k := by
  have hsplit := List.take_append_drop k order
  have hidx := List.idxOf_append (l₁ := order.take k) (l₂ := order.drop k) (a := v)
  rw [hsplit, List.length_take, Nat.min_eq_left hk] at hidx
  simp only [fired, decide_eq_true_eq]
  by_cases h : v ∈ order.take k
  · have hi := List.idxOf_lt_length_of_mem h
    rw [List.length_take, Nat.min_eq_left hk] at hi
    simpa [h, hidx] using hi
  · simp [h, hidx]

private theorem sum_indicator {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map (indicator p)).sum = (xs.countP p : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [indicator, h, ih] <;> omega

theorem load_prefix (G : Graph n) (order : List (Fin n)) (k : Nat) (v : Fin n) :
    G.load (prefixScript order k) v = (prefixCount G order k v : Int) -
      (if order.idxOf v < k then (G.degree v : Int) else 0) := by
  simp only [Graph.load, prefixScript, sum_indicator, prefixCount]
  by_cases h : order.idxOf v < k <;> simp [indicator, fired, h]

theorem onceTarget_eq (G : Graph n) (v : Fin n) :
    onceTarget G v = (G.activeDegree v : Int) -
      (if G.active v then (G.degree v : Int) else 0) := by
  simp only [onceTarget, Graph.load, sum_indicator, Graph.activeDegree]
  cases h : G.active v <;> simp [indicator, h]

private theorem rank_lt_length_iff {G : Graph n} {order : List (Fin n)}
    (ho : IsActiveOrder G order) (v : Fin n) :
    order.idxOf v < order.length ↔ G.active v = true :=
  List.idxOf_lt_length_iff.trans (ho.2 v)

private theorem rank_ne_of_neighbor {G : Graph n} {order : List (Fin n)} {v w : Fin n}
    (hv : order.idxOf v < order.length) (hvw : G.adj v w = true) :
    order.idxOf w ≠ order.idxOf v := by
  intro hr
  have hw : order.idxOf w < order.length := hr ▸ hv
  have ew : order[order.idxOf w]? = some w := by
    rw [List.getElem?_eq_getElem hw, List.getElem_idxOf]
  have ev : order[order.idxOf v]? = some v := by
    rw [List.getElem?_eq_getElem hv, List.getElem_idxOf]
  rw [hr, ev] at ew
  rw [← Option.some.inj ew, G.loopless] at hvw
  contradiction

private theorem prefixCount_mono (G : Graph n) (order : List (Fin n)) (v : Fin n)
    {i j : Nat} (hij : i ≤ j) : prefixCount G order i v ≤ prefixCount G order j v := by
  apply List.countP_mono_left
  simp only [fired, decide_eq_true_eq]
  intro _ _ hi
  omega

private theorem prefixCount_le_activeDegree {G : Graph n} {order : List (Fin n)}
    (ho : IsActiveOrder G order) {k : Nat} (hk : k ≤ order.length) (v : Fin n) :
    prefixCount G order k v ≤ G.activeDegree v := by
  apply List.countP_mono_left
  simp only [fired, decide_eq_true_eq]
  intro w _ hw
  exact (rank_lt_length_iff ho w).mp (by omega)

private theorem prefixCount_step_at_self {G : Graph n} {order : List (Fin n)} {v : Fin n}
    (hv : order.idxOf v < order.length) :
    prefixCount G order (order.idxOf v + 1) v = prefixCount G order (order.idxOf v) v := by
  apply List.countP_congr
  intro w hw
  have hne := rank_ne_of_neighbor hv ((G.mem_neighbors v w).mp hw)
  simp only [fired, decide_eq_true_eq]
  omega

/-- Exact test for the all-ones script in arbitrary nonnegative margins. The lower
bound is tested immediately after a vertex fires, the upper bound immediately before. -/
theorem prefixSafe_iff_counts {G : Graph n} {lower upper : Fin n → Nat}
    {order : List (Fin n)} (ho : IsActiveOrder G order) :
    PrefixSafe G lower upper order ↔ ∀ v, G.active v = true →
      G.activeDegree v ≤ lower v + prefixCount G order (order.idxOf v) v ∧
      prefixCount G order (order.idxOf v) v ≤ upper v := by
  constructor
  · intro hs v hv
    have hi := (rank_lt_length_iff ho v).mpr hv
    have hdeg := G.activeDegree_le_degree v
    have h₁ := (hs (order.idxOf v + 1) (by omega) v).1
    have h₂ := (hs (order.idxOf v) (by omega) v).2
    rw [load_prefix, prefixCount_step_at_self hi, ite_eq_left (by omega)] at h₁
    rw [load_prefix, ite_eq_right (by omega)] at h₂
    simp only [onceTarget_eq, hv, ite_true] at h₁ h₂
    omega
  · intro hs k hk v
    rw [load_prefix, onceTarget_eq]
    have hdeg := G.activeDegree_le_degree v
    have hcount := prefixCount_le_activeDegree ho hk v
    by_cases hv : G.active v = true
    · simp only [hv, ite_true]
      have hi := (rank_lt_length_iff ho v).mpr hv
      obtain ⟨hl, hu⟩ := hs v hv
      by_cases hf : order.idxOf v < k
      · rw [ite_eq_left hf]
        have hm := prefixCount_mono G order v (i := order.idxOf v) (j := k) (by omega)
        omega
      · rw [ite_eq_right hf]
        have hm := prefixCount_mono G order v (i := k) (j := order.idxOf v) (by omega)
        omega
    · have hf : ¬ order.idxOf v < k := by
        intro hf
        exact hv ((rank_lt_length_iff ho v).mp (by omega))
      simp only [ite_eq_right hv, ite_eq_right hf]
      omega

private theorem earlier_iff_count_pos (G : Graph n) (order : List (Fin n)) (v : Fin n) :
    (∃ w, G.adj v w = true ∧ order.idxOf w < order.idxOf v) ↔
      0 < prefixCount G order (order.idxOf v) v := by
  simp [prefixCount, List.countP_pos_iff, fired]

private theorem later_iff_count_lt {G : Graph n} {order : List (Fin n)} {v : Fin n}
    (hi : order.idxOf v < order.length) :
    (∃ w, G.adj v w = true ∧ order.idxOf v < order.idxOf w) ↔
      prefixCount G order (order.idxOf v) v < G.degree v := by
  have hle : prefixCount G order (order.idxOf v) v ≤ G.degree v := List.countP_le_length
  have heq : prefixCount G order (order.idxOf v) v = G.degree v ↔
      ∀ w, G.adj v w = true → order.idxOf w < order.idxOf v := by
    simp [prefixCount, Graph.degree, List.countP_eq_length, fired]
  constructor
  · rintro ⟨w, hw, hlt⟩
    apply Classical.byContradiction
    intro h
    have := heq.mp (by omega) w hw
    omega
  · intro h
    apply Classical.byContradiction
    intro hnone
    have he := heq.mpr fun w hw => by
      have hne := rank_ne_of_neighbor hi hw
      have hge : ¬ order.idxOf v < order.idxOf w := fun hlt => hnone ⟨w, hw, hlt⟩
      omega
    omega

/-- For the same active order, the two tight-side rules are exactly safety of all
once-positive prefixes. No grounding or positive passive margins are needed. -/
theorem commonOrder_iff_safeOncePositive (G : Graph n) (lower upper : Fin n → Nat)
    (order : List (Fin n))
    (hl : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (lower v : Int))
    (hu : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (upper v : Int)) :
    CommonOrder G lower upper order ↔ SafeOncePositive G lower upper order := by
  constructor
  · rintro ⟨ho, hr⟩
    refine ⟨ho, (prefixSafe_iff_counts ho).mpr ?_⟩
    intro v hv
    have hi := (rank_lt_length_iff ho v).mpr hv
    have hdeg := G.activeDegree_le_degree v
    have hcount := prefixCount_le_activeDegree ho (Nat.le_of_lt hi) v
    have hlow := hl v hv
    have hupp := hu v hv
    by_cases ha : G.AllNeighborsActive v
    · have he := (G.activeDegree_eq_degree_iff v).mpr ha
      obtain ⟨hearly, hlate⟩ := hr v hv ha
      constructor
      · by_cases ht : (lower v : Int) = (G.degree v : Int) - 1
        · have := (earlier_iff_count_pos G order v).mp (hearly ht)
          omega
        · omega
      · by_cases ht : (upper v : Int) = (G.degree v : Int) - 1
        · have := (later_iff_count_lt hi).mp (hlate ht)
          omega
        · omega
    · have hne : G.activeDegree v ≠ G.degree v := fun he =>
        ha ((G.activeDegree_eq_degree_iff v).mp he)
      omega
  · rintro ⟨ho, hs⟩
    refine ⟨ho, ?_⟩
    intro v hv ha
    have hi := (rank_lt_length_iff ho v).mpr hv
    have he := (G.activeDegree_eq_degree_iff v).mpr ha
    obtain ⟨h₁, h₂⟩ := (prefixSafe_iff_counts ho).mp hs v hv
    constructor
    · intro ht
      exact (earlier_iff_count_pos G order v).mpr (by omega)
    · intro ht
      exact (later_iff_count_lt hi).mpr (by omega)

namespace Graph

inductive ReachesPassive (G : Graph n) : Fin n → Prop where
  | passive {v} : G.active v = false → ReachesPassive G v
  | step {v w} : G.adj v w = true → ReachesPassive G w → ReachesPassive G v

def Grounded (G : Graph n) : Prop := ∀ v, G.active v = true → G.ReachesPassive v

def Supported (G : Graph n) (q : Fin n → Int) : Prop := ∀ v, G.active v = false → q v = 0

private theorem sum_map_sub {α : Type} (xs : List α) (q r : α → Int) :
    (xs.map (fun v => q v - r v)).sum = (xs.map q).sum - (xs.map r).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem load_sub (G : Graph n) (q r : Fin n → Int) (v : Fin n) :
    G.load (fun w => q w - r w) v = G.load q v - G.load r v := by
  simp only [load, sum_map_sub, Int.mul_sub]
  omega

private theorem sum_upper {α : Type} (xs : List α) (q : α → Int) (b : Int)
    (h : ∀ w ∈ xs, q w ≤ b) :
    (xs.map q).sum ≤ (xs.length : Int) * b ∧
      ((xs.map q).sum = (xs.length : Int) * b → ∀ w ∈ xs, q w = b) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    obtain ⟨hle, heq⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ,
      Int.add_mul, Int.one_mul, List.mem_cons]
    refine ⟨by omega, ?_⟩
    intro he w hw
    rcases hw with rfl | hw
    · omega
    · exact heq (by omega) w hw

private theorem exists_max_on {α : Type} (q : α → Int) (xs : List α) (a : α) :
    ∃ m, (m = a ∨ m ∈ xs) ∧ q a ≤ q m ∧ ∀ w ∈ xs, q w ≤ q m := by
  induction xs generalizing a with
  | nil => exact ⟨a, .inl rfl, Int.le_refl _, by simp⟩
  | cons b xs ih =>
    by_cases hab : q a ≤ q b
    · obtain ⟨m, hm, hbm, hxs⟩ := ih b
      refine ⟨m, .inr (List.mem_cons.mpr hm), by omega, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hbm
      · exact hxs _ hw
    · obtain ⟨m, hm, ham, hxs⟩ := ih a
      refine ⟨m, hm.imp_right (List.mem_cons_of_mem _), ham, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · exact hxs _ hw

private theorem no_positive_kernel (G : Graph n) (hg : G.Grounded) (q : Fin n → Int)
    (hq : G.Supported q) (hz : ∀ v, G.active v = true → G.load q v = 0) (v : Fin n) : q v ≤ 0 := by
  obtain ⟨m, _, hvm, hmax⟩ := exists_max_on q (List.finRange n) v
  have propagate {u} (hp : G.ReachesPassive u) : q u = q m → q m = 0 := by
    induction hp with
    | @passive u hu => intro he; rw [← he, hq u hu]
    | @step u w huw _ ih =>
      intro he
      have hsum := (sum_upper (G.neighbors u) q (q m) (fun x _ =>
        hmax x (List.mem_finRange x))).2
      cases hu : G.active u with
      | false => rw [← he, hq u hu]
      | true =>
        have hload := hz u hu
        rw [load, he, degree] at hload
        exact ih (hsum (by omega) w ((G.mem_neighbors u w).mpr huw))
  have hm : G.ReachesPassive m := by
    cases h : G.active m with
    | false => exact .passive h
    | true => exact hg m h
  have := propagate hm rfl
  omega

/-- Active equations alone determine a supported script; passive equations still
need checking when testing whether a given displacement is compatible. -/
theorem load_injective_on_supported_of_active (G : Graph n) (hg : G.Grounded) {q r : Fin n → Int}
    (hq : G.Supported q) (hr : G.Supported r)
    (he : ∀ v, G.active v = true → G.load q v = G.load r v) : q = r := by
  have hnonpos (a b : Fin n → Int) (ha : G.Supported a) (hb : G.Supported b)
      (hab : ∀ v, G.active v = true → G.load a v = G.load b v) (v : Fin n) : a v ≤ b v := by
    have h := G.no_positive_kernel hg (fun w => a w - b w)
      (fun w hw => by dsimp; rw [ha w hw, hb w hw, Int.sub_self])
      (fun w hw => by rw [load_sub, hab w hw, Int.sub_self]) v
    omega
  funext v
  exact Int.le_antisymm (hnonpos q r hq hr he v) (hnonpos r q hr hq (fun w hw => (he w hw).symm) v)

theorem load_injective_on_supported (G : Graph n) (hg : G.Grounded) {q r : Fin n → Int}
    (hq : G.Supported q) (hr : G.Supported r) (he : ∀ v, G.load q v = G.load r v) : q = r :=
  G.load_injective_on_supported_of_active hg hq hr (fun w _ => he w)

end Graph

/-- A vertex and a sign (`true` for a positive firing). -/
abbrev Move (n : Nat) := Fin n × Bool

private def weight (m : Move n) : Int := if m.2 then 1 else -1

private def atVertex (w : Fin n) : Fin n → Int := indicator (fun v => v == w)

def net : List (Move n) → Fin n → Int
  | [], _ => 0
  | m :: ms, v => weight m * atVertex m.1 v + net ms v

def Realizes (G : Graph n) (d : Fin n → Int) (moves : List (Move n)) : Prop :=
  (∀ m ∈ moves, G.active m.1 = true) ∧ ∀ v, G.load (net moves) v = d v

def Shortest (G : Graph n) (d : Fin n → Int) (moves : List (Move n)) : Prop :=
  Realizes G d moves ∧ ∀ other, Realizes G d other → moves.length ≤ other.length

def InOnceHull (G : Graph n) (lower upper : Fin n → Nat) (moves : List (Move n)) : Prop :=
  ∀ k ≤ moves.length, ∀ v,
    min 0 (onceTarget G v) - (lower v : Int) ≤ G.load (net (moves.take k)) v ∧
    G.load (net (moves.take k)) v ≤ max 0 (onceTarget G v) + (upper v : Int)

private theorem net_supported {G : Graph n} {moves : List (Move n)}
    (h : ∀ m ∈ moves, G.active m.1 = true) : G.Supported (net moves) := by
  intro v hv
  induction moves with
  | nil => rfl
  | cons m ms ih =>
    have hne : v ≠ m.1 := by
      intro he
      have hm := h m (by simp)
      rw [he, hm] at hv
      contradiction
    have hms := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp [net, atVertex, indicator, hne, hms]

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun v => f v + g v)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_scale {α : Type} (xs : List α) (f : α → Int) (a : Int) :
    (xs.map (fun v => a * f v)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons b xs ih => simp [ih, Int.mul_add]

private theorem sum_atVertex (w : Fin n) : ((List.finRange n).map (atVertex w)).sum = 1 := by
  rw [atVertex, sum_indicator]
  have h := (List.nodup_finRange n).count_of_mem (List.mem_finRange w)
  rw [List.count_eq_countP] at h
  rw [h]
  rfl

private def balance (moves : List (Move n)) : Int := (moves.map weight).sum

private theorem sum_net (moves : List (Move n)) :
    ((List.finRange n).map (net moves)).sum = balance moves := by
  induction moves with
  | nil => exact (sum_indicator (List.finRange n) (fun _ => false)).trans (by simp [balance])
  | cons m ms ih =>
    change ((List.finRange n).map (fun v => weight m * atVertex m.1 v + net ms v)).sum =
      weight m + balance ms
    rw [sum_map_add, sum_map_scale, ih, sum_atVertex, Int.mul_one]

private theorem balance_le_length (moves : List (Move n)) : balance moves ≤ (moves.length : Int) := by
  induction moves with
  | nil => exact Int.le_refl 0
  | cons m ms ih =>
    have hw : weight m ≤ 1 := by unfold weight; split <;> omega
    change weight m + balance ms ≤ ((ms.length + 1 : Nat) : Int)
    omega

private theorem all_positive_of_length_le_balance {moves : List (Move n)}
    (h : (moves.length : Int) ≤ balance moves) : ∀ m ∈ moves, m.2 = true := by
  induction moves with
  | nil => simp
  | cons m ms ih =>
    have hb := balance_le_length ms
    change ((ms.length + 1 : Nat) : Int) ≤ weight m + balance ms at h
    have hm : m.2 = true := by
      cases hs : m.2
      · simp [weight, hs] at h
        omega
      · rfl
    simp [weight, hm] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hm
    · exact ih (by omega) a ha

private theorem balance_of_positive {moves : List (Move n)} (h : ∀ m ∈ moves, m.2 = true) :
    balance moves = (moves.length : Int) := by
  induction moves with
  | nil => rfl
  | cons m ms ih =>
    change weight m + balance ms = ((ms.length + 1 : Nat) : Int)
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    simp [weight, h m (by simp)]
    omega

private theorem net_of_positive {moves : List (Move n)} (h : ∀ m ∈ moves, m.2 = true)
    (v : Fin n) : net moves v = (((moves.map Prod.fst).count v : Nat) : Int) := by
  induction moves with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m (by simp)
    have hms := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [net, hms, List.map_cons, List.count_cons]
    by_cases he : v = m.1
    · simp [weight, atVertex, indicator, hm, he]; omega
    · simp [weight, atVertex, indicator, hm, he, Ne.symm he]

private theorem net_take_of_positive {moves : List (Move n)} (h : ∀ m ∈ moves, m.2 = true)
    (hn : (moves.map Prod.fst).Nodup) (k : Nat) (hk : k ≤ moves.length) :
    net (moves.take k) = prefixScript (moves.map Prod.fst) k := by
  funext v
  rw [net_of_positive (fun m hm => h m (List.mem_of_mem_take hm)), List.map_take]
  have hn' := (List.take_sublist k (moves.map Prod.fst)).nodup hn
  have hf := fired_iff_mem_take (moves.map Prod.fst) k (by simpa using hk) v
  rw [List.nodup_iff_count_eq_ite.mp hn']
  by_cases hm : v ∈ (moves.map Prod.fst).take k
  · simp [hm, prefixScript, indicator, hf.mpr hm]
  · have hn : fired (moves.map Prod.fst) k v = false :=
      Bool.eq_false_iff.mpr (fun hp => hm (hf.mp hp))
    simp [hm, prefixScript, indicator, hn]

private def positiveMoves (order : List (Fin n)) : List (Move n) :=
  order.map fun v => (v, true)

private theorem positive_realizes {G : Graph n} {order : List (Fin n)}
    (ho : IsActiveOrder G order) : Realizes G (onceTarget G) (positiveMoves order) := by
  have hp : ∀ m ∈ positiveMoves order, m.2 = true := by simp [positiveMoves]
  refine ⟨?_, ?_⟩
  · intro m hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    exact (ho.2 v).mp hv
  · have hnet : net (positiveMoves order) = indicator G.active := by
      funext v
      rw [net_of_positive hp]
      have hmap : (positiveMoves order).map Prod.fst = order := by simp [positiveMoves, List.map_map, Function.comp_def]
      rw [hmap, List.nodup_iff_count_eq_ite.mp ho.1]
      cases h : G.active v <;> simp [indicator, ho.2, h]
    intro v
    simp [onceTarget, hnet]

private theorem net_eq_ones {G : Graph n} (hg : G.Grounded) {moves : List (Move n)}
    (h : Realizes G (onceTarget G) moves) : net moves = indicator G.active :=
  G.load_injective_on_supported hg (net_supported h.1) (fun v hv => by simp [indicator, hv]) h.2

private theorem balance_eq_activeCard {G : Graph n} (hg : G.Grounded) {moves : List (Move n)}
    (h : Realizes G (onceTarget G) moves) :
    balance moves = ((List.finRange n).countP G.active : Int) := by
  rw [← sum_net, net_eq_ones hg h, sum_indicator]

/-- On a grounded graph the all-ones geodesics are exactly the positive
permutations of the active vertices. -/
theorem shortest_once_iff {G : Graph n} (hg : G.Grounded) (moves : List (Move n)) :
    Shortest G (onceTarget G) moves ↔
      IsActiveOrder G (moves.map Prod.fst) ∧ ∀ m ∈ moves, m.2 = true := by
  constructor
  · intro ⟨hr, hshort⟩
    let order := (List.finRange n).filter G.active
    have ho : IsActiveOrder G order := ⟨(List.filter_sublist ..).nodup (List.nodup_finRange n), by
      intro v; simp [order, List.mem_finRange]⟩
    have hlen := hshort _ (positive_realizes ho)
    have hcard := balance_eq_activeCard hg hr
    have hle : (moves.length : Int) ≤ balance moves := by
      rw [hcard]
      exact Int.ofNat_le.mpr (by simpa [positiveMoves, order, List.countP_eq_length_filter] using hlen)
    have hp := all_positive_of_length_le_balance hle
    refine ⟨⟨List.nodup_iff_count.mpr ?_, ?_⟩, hp⟩
    · intro v
      have hv := congrFun (net_eq_ones hg hr) v
      rw [net_of_positive hp] at hv
      cases h : G.active v <;> simp [indicator, h] at hv <;> omega
    · intro v
      have hv := congrFun (net_eq_ones hg hr) v
      rw [net_of_positive hp] at hv
      cases h : G.active v
      · have hz : (moves.map Prod.fst).count v = 0 := by simpa [indicator, h] using hv
        simp [List.not_mem_of_count_eq_zero hz]
      · simp [indicator, h] at hv
        simp [List.count_pos_iff.mp (by omega : 0 < (moves.map Prod.fst).count v)]
  · intro ⟨ho, hp⟩
    have he : positiveMoves (moves.map Prod.fst) = moves := by
      clear ho
      induction moves with
      | nil => rfl
      | cons m ms ih =>
        have hm := hp m (by simp)
        have htail := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
        change (m.1, true) :: positiveMoves (ms.map Prod.fst) = m :: ms
        rw [htail, show (m.1, true) = m from Prod.ext rfl hm.symm]
    have hr := positive_realizes ho
    rw [he] at hr
    refine ⟨hr, ?_⟩
    intro other hother
    have hc := balance_eq_activeCard hg hr
    have hc' := balance_eq_activeCard hg hother
    have hbal := balance_of_positive hp
    have hle := balance_le_length other
    omega

private theorem inOnceHull_iff_prefixSafe {G : Graph n} {lower upper : Fin n → Nat}
    {moves : List (Move n)} (ho : IsActiveOrder G (moves.map Prod.fst))
    (hp : ∀ m ∈ moves, m.2 = true) :
    InOnceHull G lower upper moves ↔ PrefixSafe G lower upper (moves.map Prod.fst) := by
  unfold InOnceHull PrefixSafe
  simp only [List.length_map]
  constructor <;> intro hs k hk v <;> simpa only [net_take_of_positive hp ho.1 k hk] using hs k hk v

/-- The common-order criterion exactly recognizes a safe unrestricted-length
geodesic for the all-ones displacement in its padded hull. -/
theorem exists_shortest_once_in_hull_iff (G : Graph n) (hg : G.Grounded)
    (lower upper : Fin n → Nat)
    (hl : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (lower v : Int))
    (hu : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (upper v : Int)) :
    (∃ moves, Shortest G (onceTarget G) moves ∧ InOnceHull G lower upper moves) ↔
      ∃ order, CommonOrder G lower upper order := by
  constructor
  · rintro ⟨moves, hshort, hsafe⟩
    obtain ⟨ho, hp⟩ := (shortest_once_iff hg moves).mp hshort
    refine ⟨moves.map Prod.fst, (commonOrder_iff_safeOncePositive G lower upper _ hl hu).mpr ?_⟩
    exact ⟨ho, (inOnceHull_iff_prefixSafe ho hp).mp hsafe⟩
  · rintro ⟨order, hcommon⟩
    obtain ⟨ho, hsafe⟩ := (commonOrder_iff_safeOncePositive G lower upper order hl hu).mp hcommon
    let moves := positiveMoves order
    have hmap : moves.map Prod.fst = order := by simp [moves, positiveMoves, List.map_map, Function.comp_def]
    have ho' : IsActiveOrder G (moves.map Prod.fst) := hmap.symm ▸ ho
    have hp : ∀ m ∈ moves, m.2 = true := by simp [moves, positiveMoves]
    exact ⟨moves, (shortest_once_iff hg moves).mpr ⟨ho', hp⟩,
      (inOnceHull_iff_prefixSafe ho' hp).mpr (hmap.symm ▸ hsafe)⟩

def InBox (G : Graph n) (lo hi x : Fin n → Int) (moves : List (Move n)) : Prop :=
  ∀ k ≤ moves.length, ∀ v,
    lo v ≤ x v + G.load (net (moves.take k)) v ∧ x v + G.load (net (moves.take k)) v ≤ hi v

def UniversalBoxGeodesics (G : Graph n) (lower upper : Fin n → Nat) : Prop :=
  ∀ (lo hi x c : Fin n → Int), G.Supported c →
    (∀ v, lo v + (lower v : Int) ≤ min (x v) (x v + G.load c v) ∧
      max (x v) (x v + G.load c v) ≤ hi v - (upper v : Int)) →
    ∃ moves, Shortest G (G.load c) moves ∧ InBox G lo hi x moves

/-- Necessity for the universal signed box property. The all-ones script in its
own padded hull witnesses failure whenever there is no common order. -/
theorem commonOrder_of_universalBoxGeodesics (G : Graph n) (hg : G.Grounded)
    (lower upper : Fin n → Nat)
    (hl : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (lower v : Int))
    (hu : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (upper v : Int))
    (h : UniversalBoxGeodesics G lower upper) : ∃ order, CommonOrder G lower upper order := by
  let lo := fun v => min 0 (onceTarget G v) - (lower v : Int)
  let hi := fun v => max 0 (onceTarget G v) + (upper v : Int)
  obtain ⟨moves, hm, hs⟩ := h lo hi (fun _ => 0) (indicator G.active)
    (fun v hv => by simp [indicator, hv]) (by intro v; simp [lo, hi, onceTarget])
  exact (exists_shortest_once_in_hull_iff G hg lower upper hl hu).mp
    ⟨moves, hm, by simpa only [InBox, InOnceHull, Int.zero_add, lo, hi] using hs⟩

theorem net_append (a b : List (Move n)) (v : Fin n) :
    net (a ++ b) v = net a v + net b v := by
  induction a with
  | nil => simp [net]
  | cons m ms ih => simp [net, ih, Int.add_assoc]

def scriptMass (c : Fin n → Int) : Int :=
  ((List.finRange n).map (fun v => (c v).natAbs : Fin n → Int)).sum

private theorem sum_map_mono {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ v ∈ xs, f v ≤ g v) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hxs := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem scriptMass_net_le (moves : List (Move n)) : scriptMass (net moves) ≤ moves.length := by
  induction moves with
  | nil =>
    have hz := sum_indicator (List.finRange n) (fun _ => false)
    exact Int.le_of_eq (hz.trans (by simp))
  | cons m ms ih =>
    have hm (v : Fin n) : ((weight m * atVertex m.1 v).natAbs : Int) = atVertex m.1 v := by
      by_cases h : v = m.1 <;> cases hs : m.2 <;> simp [weight, atVertex, indicator, h, hs]
    have h := sum_map_mono (List.finRange n) (fun v => ((net (m :: ms) v).natAbs : Int))
      (fun v => atVertex m.1 v + ((net ms v).natAbs : Int)) (by
        intro v _
        have h := Int.natAbs_add_le (weight m * atVertex m.1 v) (net ms v)
        rw [net]
        specialize hm v
        omega)
    rw [sum_map_add, sum_atVertex] at h
    change scriptMass (net (m :: ms)) ≤ 1 + scriptMass (net ms) at h
    simp only [List.length_cons, Int.natCast_succ]
    omega

private def block (c : Fin n → Int) (v : Fin n) : List (Move n) :=
  List.replicate (c v).natAbs (v, decide (0 ≤ c v))

private theorem net_replicate (k : Nat) (m : Move n) (v : Fin n) :
    net (List.replicate k m) v = (k : Int) * (weight m * atVertex m.1 v) := by
  induction k with
  | zero => simp [net]
  | succ k ih => rw [List.replicate_succ, net, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem net_block (c : Fin n → Int) (w v : Fin n) :
    net (block c w) v = if v = w then c v else 0 := by
  rw [block, net_replicate]
  by_cases h : v = w
  · subst w
    by_cases hc : 0 ≤ c v
    · simp [weight, atVertex, indicator, hc, Int.ofNat_natAbs_of_nonneg]
    · have hc' : c v ≤ 0 := by omega
      simp [weight, atVertex, indicator, hc, Int.ofNat_natAbs_of_nonpos hc']
  · simp [atVertex, indicator, h]

private theorem net_flatMap_block (c : Fin n → Int) (xs : List (Fin n)) (h : xs.Nodup)
    (v : Fin n) : net (xs.flatMap (block c)) v = if v ∈ xs then c v else 0 := by
  induction xs with
  | nil => simp [net]
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, net_append, net_block, ih hxs]
    by_cases he : v = a
    · subst a
      simp [ha]
    · simp [List.mem_cons, he]

private theorem flatMap_block_length (c : Fin n → Int) (xs : List (Fin n)) :
    ((xs.flatMap (block c)).length : Int) = (xs.map (fun v => ((c v).natAbs : Int))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, Int.natCast_add, ih]
    simp [block]

/-- An unrestricted firing of a supported script with exactly its ℓ¹ length. -/
theorem exists_realizes_length_eq_mass (G : Graph n) {c : Fin n → Int} (hc : G.Supported c) :
    ∃ moves, Realizes G (G.load c) moves ∧ (moves.length : Int) = scriptMass c := by
  let xs := (List.finRange n).filter G.active
  have hxs : xs.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange n)
  have hmem (v : Fin n) : v ∈ xs ↔ G.active v = true := by simp [xs, List.mem_finRange]
  let moves := xs.flatMap (block c)
  have hnet : net moves = c := by
    funext v
    rw [net_flatMap_block c xs hxs v]
    simp only [hmem]
    cases h : G.active v
    · simp [hc v h]
    · simp
  refine ⟨moves, ⟨?_, by rw [hnet]; intro v; rfl⟩, ?_⟩
  · intro m hm
    obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hm
    have he := List.eq_of_mem_replicate hb
    rw [he]
    exact (hmem v).mp hv
  · rw [flatMap_block_length]
    unfold scriptMass xs
    have hf (ys : List (Fin n)) :
        ((ys.filter G.active).map (fun v => ((c v).natAbs : Int))).sum =
          (ys.map (fun v => ((c v).natAbs : Int))).sum := by
      induction ys with
      | nil => rfl
      | cons a ys ih =>
        cases h : G.active a
        · simp [h, ih, hc a h]
        · simp [h, ih]
    exact hf _

/-- On grounded graphs, unrestricted signed firing distance is exactly script mass. -/
theorem shortest_iff_realizes_and_mass (G : Graph n) (hg : G.Grounded) {c : Fin n → Int}
    (hc : G.Supported c) (moves : List (Move n)) :
    Shortest G (G.load c) moves ↔ Realizes G (G.load c) moves ∧ (moves.length : Int) = scriptMass c := by
  have lowerBound {ms : List (Move n)} (hr : Realizes G (G.load c) ms) :
      scriptMass c ≤ (ms.length : Int) := by
    have hn := G.load_injective_on_supported hg (net_supported hr.1) hc hr.2
    rw [← hn]
    exact scriptMass_net_le ms
  constructor
  · intro ⟨hr, hs⟩
    obtain ⟨other, hreal, he⟩ := exists_realizes_length_eq_mass G hc
    have hle := hs other hreal
    have hge := lowerBound hr
    exact ⟨hr, by omega⟩
  · intro ⟨hr, he⟩
    refine ⟨hr, fun other hother => ?_⟩
    have h := lowerBound hother
    omega

end LeanProofs.TripleMoves.GraphOrder
