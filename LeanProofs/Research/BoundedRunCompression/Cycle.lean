import LeanProofs.Research.BoundedRunCompression.Vector

namespace LeanProofs.Research.BoundedRunCompression

structure Edge where
  offset : Int
  cap : Nat
  deriving DecidableEq, Inhabited

namespace Edge

def cost (e : Edge) (t : Int) : Nat := ceilRuns (t - e.offset).natAbs e.cap

end Edge

def cycleCost (edges : List Edge) (t : Int) : Nat :=
  total (edges.map (·.cost t))

theorem cycleCost_cons (e : Edge) (es : List Edge) (t : Int) :
    cycleCost (e :: es) t = e.cost t + cycleCost es t := rfl

theorem cycleCost_append (es fs : List Edge) (t : Int) :
    cycleCost (es ++ fs) t = cycleCost es t + cycleCost fs t := by
  induction es with
  | nil => simp [cycleCost, total]
  | cons e es ih => simp only [List.cons_append, cycleCost_cons, ih, Nat.add_assoc]

def predecessor (n i : Nat) : Nat := if i = 0 then n - 1 else i - 1

def balance (n : Nat) (f : Nat → Int) (i : Nat) : Int := f (predecessor n i) - f i

def prefixBalance (x : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => prefixBalance x i + x i

theorem balanced_offsets (n : Nat) (x : Nat → Int) (hx : prefixBalance x n = 0) :
    ∃ a : Nat → Int, ∀ i < n, x i = a i - a (predecessor n i) := by
  refine ⟨fun i => prefixBalance x (i+1), ?_⟩
  intro i hi
  cases i with
  | zero =>
    have he : n - 1 + 1 = n := by omega
    change x 0 = prefixBalance x 1 - prefixBalance x (n - 1 + 1)
    rw [he, hx]
    simp [prefixBalance]
  | succ i =>
    change x (i+1) = prefixBalance x (i+1+1) - prefixBalance x (i+1)
    rw [prefixBalance]
    omega

def CycleBudget (edges : List Edge) (B : Nat) : Prop :=
  ∃ s : Schedule,
    Valid s (fun i => (edges[i]?.getD default).cap) edges.length ∧ s.length ≤ B ∧
    ∀ i < edges.length, balance edges.length (extract s) i =
      (edges[i]?.getD default).offset - (edges[predecessor edges.length i]?.getD default).offset

private theorem predecessor_lt {n i : Nat} (hi : i < n) : predecessor n i < n := by
  unfold predecessor
  split <;> omega

theorem balance_iff_shift (n : Nat) (f a : Nat → Int) :
    (∀ i < n, balance n f i = a i - a (predecessor n i)) ↔
    ∃ t : Int, ∀ i < n, f i = t - a i := by
  constructor
  · intro h
    refine ⟨f 0 + a 0, ?_⟩
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi
      have hstep := h (i+1) hi
      simp [balance, predecessor] at hstep
      have hprev := ih (by omega)
      omega
  · rintro ⟨t, h⟩ i hi
    unfold balance
    rw [h i hi, h _ (predecessor_lt hi)]
    omega

private theorem vectorNeed_succ_head (x : Nat → Int) (c : Nat → Nat) (n : Nat) :
    vectorNeed x c (n+1) = ceilRuns (x 0).natAbs (c 0) +
      vectorNeed (fun i => x (i+1)) (fun i => c (i+1)) n := by
  induction n with
  | zero => simp [vectorNeed]
  | succ n ih =>
    change vectorNeed x c (n+1) + ceilRuns (x (n+1)).natAbs (c (n+1)) =
      _ + (vectorNeed (fun i => x (i+1)) (fun i => c (i+1)) n + _)
    rw [ih, Nat.add_assoc]

private theorem cost_eq_vectorNeed (edges : List Edge) (t : Int) :
    vectorNeed (fun i => t - (edges[i]?.getD default).offset)
      (fun i => (edges[i]?.getD default).cap) edges.length = cycleCost edges t := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons, vectorNeed_succ_head, cycleCost_cons]
    simpa [Edge.cost] using congrArg (ceilRuns (t - e.offset).natAbs e.cap + ·) ih

theorem shift_budget_iff (edges : List Edge) (t : Int) (B : Nat)
    (hc : ∀ e ∈ edges, 0 < e.cap) :
    (∃ s : Schedule, Valid s (fun i => (edges[i]?.getD default).cap) edges.length ∧
      s.length ≤ B ∧ ∀ i < edges.length, extract s i = t - (edges[i]?.getD default).offset) ↔
      cycleCost edges t ≤ B := by
  rw [← cost_eq_vectorNeed]
  apply vector_budget_iff
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  exact hc _ (List.getElem_mem hi)

theorem shift_unique (edges : List Edge) (hne : edges ≠ []) (t u : Int)
    (h : ∀ i < edges.length, t - (edges[i]?.getD default).offset = u - (edges[i]?.getD default).offset) :
    t = u := by
  have h0 : 0 < edges.length := List.length_pos_iff.mpr hne
  have := h 0 h0
  omega

/-- For at least three edges this is the budget on the oriented simple cycle, with no
restrictions on prefix inventories. The same equations also make sense for shorter lists. -/
theorem cycle_budget_iff (edges : List Edge) (B : Nat)
    (hc : ∀ e ∈ edges, 0 < e.cap) :
    CycleBudget edges B ↔ ∃ t : Int, cycleCost edges t ≤ B := by
  constructor
  · rintro ⟨s, hs, hB, hbal⟩
    obtain ⟨t, ht⟩ := (balance_iff_shift edges.length (extract s)
      (fun i => (edges[i]?.getD default).offset)).mp hbal
    exact ⟨t, (shift_budget_iff edges t B hc).mp ⟨s, hs, hB, ht⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs, hB, hflow⟩ := (shift_budget_iff edges t B hc).mpr ht
    exact ⟨s, hs, hB, (balance_iff_shift _ _ _).mpr ⟨t, hflow⟩⟩

end LeanProofs.Research.BoundedRunCompression
