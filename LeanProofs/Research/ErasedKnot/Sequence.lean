import Matching
import Asymptotic

/-! The marked potential gives a limsup obstruction for unmarked circle refinements. -/

open Filter
open scoped BigOperators

namespace ErasedKnot
namespace Sequence

private theorem le_of_mem_of_pairCap {xs : List ℝ} {D x : ℝ} (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hcap : PairCap D xs) (hx : x ∈ xs) : x ≤ D := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
  have hc : PairCap D (x :: (q ++ p)) := by
    simpa only [PairCap, pairSpans_rotate p, List.cons_append] using hcap
  cases h : q ++ p with
  | nil =>
    rw [h] at hc
    have hm : x + x ∈ pairSpans [x] := by
      change x + x ∈ ({x + x} : Multiset ℝ) + 0
      simp
    exact (le_add_of_nonneg_right (hxs x hx)).trans (hc _ hm)
  | cons y ys =>
    have hy : y ∈ q ++ p := by rw [h]; simp
    have hy' : y ∈ p ++ x :: q := by
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
      · exact List.mem_append_left _ hy
    rw [h] at hc
    exact (le_add_of_nonneg_right (hxs y hy')).trans (hc _ (adjacent_mem_pairSpans [] ys x y))

private theorem multiset_entropy_bounds {xs : Multiset ℝ} {m U : ℝ}
    (hn : 0 < xs.card) (hm : xs.sum = m) (hx : ∀ x ∈ xs, 0 ≤ x)
    (hcap : ∀ x ∈ xs, x ≤ U) :
    -m * Real.log U ≤ (xs.map Real.negMulLog).sum ∧
      (xs.map Real.negMulLog).sum ≤ -m * Real.log (m / (xs.card : ℝ)) := by
  let ys := xs.toList
  have he : (ys : Multiset ℝ) = xs := Multiset.coe_toList xs
  rw [← he] at hn hm hx hcap ⊢
  simp only [Multiset.coe_card, Multiset.sum_coe, Multiset.mem_coe, Multiset.map_coe] at *
  have hmass : (∑ i, ys.get i) = m := by rw [← List.sum_ofFn, List.ofFn_get, hm]
  have hent : Asymptotic.entropy ys.get = (ys.map Real.negMulLog).sum := by
    unfold Asymptotic.entropy
    rw [← List.sum_ofFn]
    change (List.ofFn (Real.negMulLog ∘ ys.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hx' (i : Fin ys.length) : 0 ≤ ys.get i := hx _ (List.mem_of_getElem rfl)
  have hcap' (i : Fin ys.length) : ys.get i ≤ U := hcap _ (List.mem_of_getElem rfl)
  have hl := Asymptotic.neg_log_mul_sum_le_entropy hx' hcap'
  rw [hmass, hent] at hl
  have hu := Asymptotic.entropy_le_of_sum hn hx' hmass
  rw [hent] at hu
  exact ⟨by linarith only [hl], hu⟩

/-- Both concrete entropies have logarithmic growth when every pair span is at most `C/n`,
where `n` is the number of gaps. Pair multiplicities are kept in all four estimates. -/
theorem entropy_log_bounds {xs : List ℝ} {C : ℝ}
    (hx : ∀ x ∈ xs, 0 < x) (hm : xs.sum = 1) (hC : 0 < C)
    (hcap : PairCap (C / (xs.length : ℝ)) xs) :
    let l := Real.log (xs.length : ℝ)
    l - Real.log C ≤ H₁ xs ∧ H₁ xs ≤ l ∧
      2 * l - 2 * Real.log C ≤ H₂ xs ∧ H₂ xs ≤ 2 * l - 2 * Real.log 2 := by
  have hn : 0 < xs.length := by
    cases xs with
    | nil => norm_num at hm
    | cons x xs => simp
  have hn' : (0 : ℝ) < xs.length := by exact_mod_cast hn
  obtain ⟨hl₁, hu₁⟩ := multiset_entropy_bounds (xs := (xs : Multiset ℝ))
    hn hm (fun x hx' => (hx x (Multiset.mem_coe.mp hx')).le)
    (fun x hx' => le_of_mem_of_pairCap (fun y hy => (hx y hy).le) hcap (Multiset.mem_coe.mp hx'))
  obtain ⟨hl₂, hu₂⟩ := multiset_entropy_bounds
    (xs := pairSpans xs) (m := 2) (by simpa using hn) (by simp [hm])
    (fun _ hz => (pairSpans_pos hx hz).le) hcap
  simp only [Real.log_div hC.ne' hn'.ne', neg_one_mul, neg_sub] at hl₁
  simp only [Multiset.coe_card, Real.log_div one_ne_zero hn'.ne', Real.log_one, zero_sub,
    neg_one_mul, neg_neg] at hu₁
  rw [Real.log_div hC.ne' hn'.ne'] at hl₂
  rw [pairSpans_card, Real.log_div (by norm_num) hn'.ne'] at hu₂
  refine ⟨hl₁, hu₁, ?_, ?_⟩
  · unfold H₂
    linarith only [hl₂]
  · unfold H₂
    linarith only [hu₂]

/-- An entire unmarked trajectory has one coherent marked lift, starting from any
valid marking of its first state. -/
theorem lift_history {xs : ℕ → List ℝ} {m : ℕ} {s₀ : State}
    (h₀ : gaps s₀ = xs m) (hv : Valid s₀)
    (hstep : ∀ n ≥ m, GapStep (xs n) (xs (n + 1))) :
    ∃ s : ℕ → State, s m = s₀ ∧ (∀ n ≥ m, gaps (s n) = xs n ∧ Valid (s n)) ∧
      ∀ n ≥ m, MarkedStep (s n) (s (n + 1)) := by
  let Fiber (n : ℕ) := {s : State // gaps s = xs (n + m) ∧ Valid s}
  have hex (n : ℕ) (s : Fiber n) : ∃ t : Fiber (n + 1), MarkedStep s.val t.val := by
    have h := hstep (n + m) (Nat.le_add_left _ _)
    rw [← s.property.1] at h
    obtain ⟨t, hst, ht⟩ := h.lifts
    exact ⟨⟨t, by simpa only [Nat.add_right_comm] using ht, hst.preserves s.property.2⟩, hst⟩
  let run : (n : ℕ) → Fiber n :=
    Nat.rec ⟨s₀, by simpa only [Nat.zero_add] using h₀, hv⟩
      (fun n s => Classical.choose (hex n s))
  have hrun (n : ℕ) : MarkedStep (run n).val (run (n + 1)).val :=
    Classical.choose_spec (hex n (run n))
  refine ⟨fun n => (run (n - m)).val, ?_, ?_, ?_⟩
  · change (run (m - m)).val = s₀
    rw [Nat.sub_self]
    rfl
  · intro n hn
    simpa only [Nat.sub_add_cancel hn] using (run (n - m)).property
  · intro n hn
    change MarkedStep (run (n - m)).val (run (n + 1 - m)).val
    rw [show n + 1 - m = (n - m) + 1 by omega]
    exact hrun (n - m)

private theorem length_of_step {xs ys : List ℝ} (h : GapStep xs ys) :
    ys.length = xs.length + 1 := by
  cases h
  simp
  omega

/-- The only insertion inequality required by the all-history argument. Three pre-cut gaps
suffice; the two earlier cuts do not enter the eventual increment comparison. -/
def MarkedStepBound : Prop :=
  ∀ ⦃s t : State⦄, MarkedStep s t → Valid s → 3 ≤ (gaps s).length →
    potential (5411 / 20000) (1 / 2000) t - potential (5411 / 20000) (1 / 2000) s ≤
      largestPair (gaps s) * (34589 / 49878)

/-- The actual marked potential has logarithmic rate at least `2 - 5411/20000` under a cap. -/
theorem potential_log_lower {s : State} {C : ℝ} (hv : Valid s) (hC : 0 < C)
    (hcap : PairCap (C / ((gaps s).length : ℝ)) (gaps s)) :
    (2 - 5411 / 20000) * Real.log ((gaps s).length : ℝ) - (2 * Real.log C + 1 / 4000) ≤
      potential (5411 / 20000) (1 / 2000) s := by
  obtain ⟨_, h₁, h₂, _⟩ := entropy_log_bounds (fun _ hx => gaps_pos hv hx) hv.2 hC hcap
  unfold potential
  linarith only [h₁, h₂, (mass_bounds hv).2]

/-- Every unmarked history beginning at a valid one-based index satisfies the limsup bound.
In particular, take `m = 1` and `s₀ = initial` for a design grown from one site. -/
theorem le_limsup_largestPair_from (hscalar : MarkedStepBound)
    {xs : ℕ → List ℝ} {m : ℕ} {s₀ : State}
    (h₀ : gaps s₀ = xs m) (hv : Valid s₀) (hm : (xs m).length = m)
    (hstep : ∀ n ≥ m, GapStep (xs n) (xs (n + 1))) :
    ((24939 / 10000 : ℝ) : EReal) ≤
      limsup (fun n : ℕ => (((n : ℝ) * largestPair (xs n) : ℝ) : EReal)) atTop := by
  obtain ⟨s, _, hs, hmarked⟩ := lift_history h₀ hv hstep
  have hlen (n : ℕ) (hn : m ≤ n) : (xs n).length = n := by
    induction n, hn using Nat.le_induction with
    | base => exact hm
    | succ n hn ih => rw [length_of_step (hstep n hn), ih]
  let D : ℕ → ℝ := fun n => largestPair (xs n)
  let P : ℕ → ℝ := fun n => potential (5411 / 20000) (1 / 2000) (s n)
  have hincr : ∀ᶠ n in atTop, P (n + 1) - P n ≤ (34589 / 49878) * D n := by
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (3 : ℕ)] with n hn h3
    obtain ⟨hg, hv⟩ := hs n hn
    have h := hscalar (hmarked n hn) hv (by rwa [hg, hlen n hn])
    simpa only [P, D, hg, mul_comm] using h
  have hlower (C : ℝ) (hC : 0 < C)
      (hcap : ∀ᶠ n : ℕ in atTop, (n : ℝ) * D n ≤ C) :
      ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, (2 - 5411 / 20000) * Real.log (n : ℝ) - L ≤ P n := by
    refine ⟨2 * Real.log C + 1 / 4000, ?_⟩
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (1 : ℕ), hcap] with n hn h1 hc
    obtain ⟨hg, hv⟩ := hs n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast h1
    have hD : D n ≤ C / (n : ℝ) := (le_div_iff₀ hn').mpr (by simpa only [mul_comm] using hc)
    have hpair : PairCap (C / ((gaps (s n)).length : ℝ)) (gaps (s n)) := by
      rw [hg, hlen n hn]
      exact fun x hx => (largestPair_cap (xs n) x hx).trans hD
    simpa only [P, hg, hlen n hn] using potential_log_lower hv hC hpair
  have h := Asymptotic.le_limsup_mul_of_log_potential (by norm_num) (by norm_num) hincr hlower
  have hratio : ((2 - 5411 / 20000) / (34589 / 49878) : ℝ) = 24939 / 10000 := by norm_num
  rwa [hratio] at h

/-- The concrete rational obstruction for every unmarked circle refinement from one site. -/
theorem le_limsup_largestPair (hscalar : MarkedStepBound) {xs : ℕ → List ℝ}
    (h₁ : xs 1 = [1]) (hstep : ∀ n ≥ 1, GapStep (xs n) (xs (n + 1))) :
    ((24939 / 10000 : ℝ) : EReal) ≤
      limsup (fun n : ℕ => (((n : ℝ) * largestPair (xs n) : ℝ) : EReal)) atTop :=
  le_limsup_largestPair_from hscalar (gaps_initial.trans h₁.symm) initial_valid
    (by rw [h₁]; rfl) hstep

/-- For a trajectory starting at time zero, the physical gap count is `n + 1`. -/
theorem le_limsup_largestPair_zero_based (hscalar : MarkedStepBound) {xs : ℕ → List ℝ}
    (h₀ : xs 0 = [1]) (hstep : ∀ n, GapStep (xs n) (xs (n + 1))) :
    ((24939 / 10000 : ℝ) : EReal) ≤
      limsup (fun n : ℕ => (((↑(n + 1) : ℝ) * largestPair (xs n) : ℝ) : EReal)) atTop := by
  let ys (n : ℕ) := xs (n - 1)
  have hy : ys 1 = [1] := h₀
  have hys (n : ℕ) (hn : 1 ≤ n) : GapStep (ys n) (ys (n + 1)) := by
    simpa only [ys, Nat.sub_add_cancel hn, Nat.add_sub_cancel] using hstep (n - 1)
  have h := le_limsup_largestPair hscalar hy hys
  rw [← map_add_atTop_eq_nat 1, ← limsup_comp] at h
  simpa only [Function.comp_def, ys, Nat.add_sub_cancel] using h

end Sequence
end ErasedKnot
