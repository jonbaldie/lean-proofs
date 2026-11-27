import LeanProofs.Research.FourIntervals.Paths
import LeanProofs.Research.FourIntervals.Interior

namespace FourIntervals.Paths

open Lean.Grind Std
open Interior (Path PathContinuous UnitTime)

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]

def Realizes (γ : Path K) (p q : Point K) : Prop :=
  PathContinuous γ ∧ γ 0 = p ∧ γ 1 = q ∧ ∀ t, UnitTime t → Dominant (γ t)

omit [DecidableLE K] in
private theorem half {e : K} (he : 0 < e) : ∃ d : K, 0 < d ∧ d+d = e := by
  let d := e * (2 : K)⁻¹
  have htwo : (0 : K) < 2 := by grind
  refine ⟨d, OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr htwo), ?_⟩
  calc
    _ = d*2 := by grind
    _ = e := by rw [show d = _ from rfl, Semiring.mul_assoc,
      Field.inv_mul_cancel (Preorder.ne_of_gt htwo), Semiring.mul_one]

private theorem upper (xs : List K) : ∃ M : K, 0 < M ∧ ∀ x ∈ xs, x ≤ M := by
  induction xs with
  | nil => exact ⟨1, OrderedRing.zero_lt_one, by simp⟩
  | cons x xs ih =>
    obtain ⟨M,hM,hxs⟩ := ih
    by_cases hx : x ≤ M
    · exact ⟨M,hM, fun _ h => (List.mem_cons.mp h).elim (by rintro rfl; exact hx) (hxs _)⟩
    · refine ⟨x, by grind, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact Std.le_refl _
      · exact Std.le_trans (hxs _ h) (Std.le_of_lt (LinearOrder.lt_of_not_le hx))

omit [DecidableLE K] in
private theorem scale_time {s t ε m M : K} (h : Within ε s t) (he : 0 ≤ ε)
    (hm : m ≤ M) (hm' : -m ≤ M) : Within (ε*M) (s*m) (t*m) := by
  have bound (a b : K) (h₁ : a ≤ b+ε) (h₂ : b ≤ a+ε) : a*m ≤ b*m+ε*M := by
    by_cases hn : 0 ≤ m
    · have hp := OrderedRing.mul_le_mul_of_nonneg_right h₁ hn
      have hu := OrderedRing.mul_le_mul_of_nonneg_left hm he
      grind only
    · have hn' : 0 ≤ -m := by grind only
      have hp := OrderedRing.mul_le_mul_of_nonneg_right h₂ hn'
      have hu := OrderedRing.mul_le_mul_of_nonneg_left hm' he
      grind only
  exact ⟨bound _ _ h.1 h.2, bound _ _ h.2 h.1⟩

private def straight (p q : Point K) (t : K) (i : Fin 7) := p i + t*(q i-p i)

private theorem segment_realizes {p q : Point K} (h : Segment p q) :
    Realizes (straight p q) p q := by
  refine ⟨?_, by funext i; simp [straight, Semiring.zero_mul, Semiring.add_zero],
    by funext i; unfold straight; grind only, ?_⟩
  · let slopes := List.ofFn (fun i => q i-p i)
    obtain ⟨M,hM,hm⟩ := upper (slopes ++ slopes.map Neg.neg)
    have bounds (i : Fin 7) : q i-p i ≤ M ∧ -(q i-p i) ≤ M := by
      have mem : q i-p i ∈ slopes := List.mem_ofFn.mpr ⟨i,rfl⟩
      exact ⟨hm _ (List.mem_append_left _ mem),
        hm _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩))⟩
    intro t ht ε he
    let d := ε * M⁻¹
    have hd : 0 < d := OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hM)
    have hmult : d*M = ε := by
      dsimp [d]; rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hM), Semiring.mul_one]
    refine ⟨d,hd,?_⟩
    intro s hs hst i
    obtain ⟨h₁,h₂⟩ := scale_time hst (Std.le_of_lt hd) (bounds i).1 (bounds i).2
    unfold straight
    constructor <;> grind only
  · intro t ht
    have eq : straight p q t = (fun i => (1-t)*p i + t*q i) := by
      funext i; unfold straight; grind only
    rw [eq]
    exact h _ _ (by obtain ⟨_,_⟩ := ht; grind only) ht.1 (by grind only)

private def leftTime (s : K) := if s+s ≤ 1 then s+s else 1
private def rightTime (s : K) := if s+s ≤ 1 then 0 else s+s-1

private theorem times {t : K} (ht : UnitTime t) : UnitTime (leftTime t) ∧ UnitTime (rightTime t) := by
  obtain ⟨_,_⟩ := ht
  simp only [leftTime,rightTime, UnitTime]; split <;> grind only

private theorem times_near {s t d : K} (hd : 0 ≤ d) (h : Within d s t) :
    Within (d+d) (leftTime s) (leftTime t) ∧ Within (d+d) (rightTime s) (rightTime t) := by
  obtain ⟨_,_⟩ := h
  simp only [leftTime,rightTime,Within]
  split <;> split <;> grind only

private def joinPaths (f g : Path K) (middle : Point K) (t : K) (i : Fin 7) :=
  f (leftTime t) i + g (rightTime t) i - middle i

private theorem join_realizes {f g : Path K} {a b c : Point K} (hf : Realizes f a b)
    (hg : Realizes g b c) : Realizes (joinPaths f g b) a c := by
  obtain ⟨cf,f₀,f₁,df⟩ := hf
  obtain ⟨cg,g₀,g₁,dg⟩ := hg
  have first (t : K) (ht : t+t ≤ 1) : joinPaths f g b t = f (leftTime t) := by
    funext i; simp only [joinPaths,rightTime,ite_eq_left ht,g₀]; grind only
  have last (t : K) (ht : ¬t+t ≤ 1) : joinPaths f g b t = g (rightTime t) := by
    funext i; simp only [joinPaths,leftTime,ite_eq_right ht,f₁]; grind only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ε hε
    obtain ⟨e,he,hhalf⟩ := half hε
    obtain ⟨d,hd,hf⟩ := cf (leftTime t) (times ht).1 e he
    obtain ⟨d',hd',hg⟩ := cg (rightTime t) (times ht).2 e he
    let m := if d ≤ d' then d else d'
    have hm : 0 < m ∧ m ≤ d ∧ m ≤ d' := by dsimp [m]; split <;> grind only
    obtain ⟨u,hu,hm'⟩ := half hm.1
    refine ⟨u,hu,?_⟩
    intro s hs hst i
    obtain ⟨⟨l₁,l₂⟩,⟨r₁,r₂⟩⟩ := times_near (Std.le_of_lt hu) hst
    obtain ⟨_,hm₁,hm₂⟩ := hm
    obtain ⟨f₁,f₂⟩ := hf _ (times hs).1 (by constructor <;> grind only) i
    obtain ⟨g₁,g₂⟩ := hg _ (times hs).2 (by constructor <;> grind only) i
    unfold joinPaths; constructor <;> grind only
  · rw [first _ (by grind), show leftTime (0 : K) = 0 by unfold leftTime; split <;> grind only, f₀]
  · rw [last _ (by grind), show rightTime (1 : K) = 1 by unfold rightTime; split <;> grind only, g₁]
  · intro t ht
    by_cases h : t+t ≤ 1
    · rw [first _ h]; exact df _ (times ht).1
    · rw [last _ h]; exact dg _ (times ht).2

/-- Every certified polygonal connection gives a continuous path of dominant points. -/
theorem PolygonalPath.continuous {p q : Point K} (h : PolygonalPath p q) :
    ∃ γ : Path K, Realizes γ p q := by
  induction h with
  | single hp =>
    rename_i p
    refine ⟨fun _ => p, ?_, rfl, rfl, fun _ _ => hp⟩
    intro t ht ε he
    exact ⟨1, OrderedRing.zero_lt_one, fun _ _ _ i => by constructor <;> grind only⟩
  | extend _ hseg ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_, join_realizes hf (segment_realizes hseg)⟩

/-- Strictly positive endpoints can be joined by a continuous path in the strict region. -/
theorem PolygonalPath.continuous_strict {p q : Point K} (h : PolygonalPath p q)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ γ : Path K, Realizes γ p q ∧ ∀ t, UnitTime t → ∀ i, 0 < γ t i := by
  obtain ⟨f,hc,f₀,f₁,hd⟩ := h.continuous
  obtain ⟨cg,g₀,g₁,hg⟩ := Interior.inward_path f hc hd (by simpa only [f₀] using hp)
    (by simpa only [f₁] using hq)
  exact ⟨_, ⟨cg, g₀.trans f₀, g₁.trans f₁, fun t ht =>
    ⟨fun i => Std.le_of_lt ((hg t ht).1 i), (hg t ht).2⟩⟩, fun t ht => (hg t ht).1⟩

end FourIntervals.Paths
