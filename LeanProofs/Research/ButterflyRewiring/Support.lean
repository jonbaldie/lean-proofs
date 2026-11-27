import LeanProofs.Research.ButterflyRewiring.Incidence

namespace ButterflyRewiring

abbrev Vertex (w : List Kind) := Sum LeftVertex (Fin w.length)

def Adjacent (w : List Kind) : Vertex w → Vertex w → Prop
  | .inl r, .inr i | .inr i, .inl r => r ∈ w[i.val].neighbors
  | _, _ => False

def GraphConnected (w : List Kind) := ∀ x y : Vertex w, Path (Adjacent w) x y

private theorem reverse_walk {w : List Kind} {x y : Vertex w} (path : Path (Adjacent w) x y) :
    Path (Adjacent w) y x := by
  induction path with
  | refl => exact .refl _
  | @tail a z _ edge ih =>
    have back : Adjacent w z a := by cases a <;> cases z <;> exact edge
    exact ((Path.refl _).tail back).trans ih

private inductive TwoMatchings | firstSecond | firstThird | secondThird

private def TwoMatchings.edges : TwoMatchings → List Kind
  | .firstSecond => [.ab,.cd,.ac,.bd]
  | .firstThird => [.ab,.cd,.ad,.bc]
  | .secondThird => [.ac,.bd,.ad,.bc]

private theorem has_two_matchings {d b : Nat} {w : List Kind} (hf : Fiber d b w)
    (interior : b+d < d*d) : ∃ m : TwoMatchings, ∀ k ∈ m.edges, k ∈ w := by
  let t := signature w
  have hs : Spectral d (b+d) t := spectral_of_fiber hf
  have hr : Realizes w t := realizes_regular hf.1
  have mem (k : Kind) (h : 0 < t.count k) : k ∈ w :=
    List.count_pos_iff.mp ((hr k).symm ▸ h)
  have eq : t.a+t.b+t.c = d := hs.1
  have he : t.a*t.a+t.b*t.b+t.c*t.c = b+d := hs.2
  have pair : (0<t.a ∧ 0<t.b) ∨ (0<t.a ∧ 0<t.c) ∨ (0<t.b ∧ 0<t.c) := by
    by_cases a : t.a = 0 <;> by_cases b' : t.b = 0 <;> by_cases c : t.c = 0
    all_goals first | omega | (simp [*] at eq he; grind)
  rcases pair with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
  · refine ⟨.firstSecond, fun k hk => mem k ?_⟩
    cases k <;> simp_all [TwoMatchings.edges, Triple.count]
  · refine ⟨.firstThird, fun k hk => mem k ?_⟩
    cases k <;> simp_all [TwoMatchings.edges, Triple.count]
  · refine ⟨.secondThird, fun k hk => mem k ?_⟩
    cases k <;> simp_all [TwoMatchings.edges, Triple.count]

private def joined (m : TwoMatchings) (r s : LeftVertex) :=
  m.edges.any fun k => r ∈ k.neighbors && s ∈ k.neighbors

private def rows : List LeftVertex := [.a,.b,.c,.d]

private theorem four_cycle (m : TwoMatchings) (r s : LeftVertex) :
    joined m r s || rows.any (fun z => joined m r z && joined m z s) := by
  cases m <;> cases r <;> cases s <;> decide

private theorem joined_walk {w : List Kind} {m : TwoMatchings}
    (mem : ∀ k ∈ m.edges, k ∈ w) {r s : LeftVertex} (edge : joined m r s) :
    Path (Adjacent w) (.inl r) (.inl s) := by
  obtain ⟨k,hk,hr,hs⟩ : ∃ k ∈ m.edges, r ∈ k.neighbors ∧ s ∈ k.neighbors := by
    simpa [joined] using edge
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (mem k hk)
  let j : Fin w.length := ⟨i, hi⟩
  have one : Adjacent w (.inl r) (.inr j) := by simpa [Adjacent, j, he] using hr
  have two : Adjacent w (.inr j) (.inl s) := by simpa [Adjacent, j, he] using hs
  exact ((Path.refl _).tail one).tail two

/-- Every labeled graph below maximal energy is connected as an undirected graph. -/
theorem graphConnected_of_nonaxial {d b : Nat} {w : List Kind} (hf : Fiber d b w)
    (interior : b+d < d*d) : GraphConnected w := by
  obtain ⟨m, mem⟩ := has_two_matchings hf interior
  have left (r s : LeftVertex) : Path (Adjacent w) (.inl r) (.inl s) := by
    have route := four_cycle m r s
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at route
    rcases route with edge | ⟨z,_,one,two⟩
    · exact joined_walk mem edge
    · exact (joined_walk mem one).trans (joined_walk mem two)
  have anchor (v : Vertex w) : ∃ r : LeftVertex, Path (Adjacent w) v (.inl r) := by
    cases v with
    | inl r => exact ⟨r,.refl _⟩
    | inr i =>
      have nonempty : w[i.val].neighbors ≠ [] := by cases w[i.val] <;> decide
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨r, (Path.refl _).tail (show Adjacent w (.inr i) (.inl r) from hr)⟩
  intro x y
  obtain ⟨r, px⟩ := anchor x
  obtain ⟨s, py⟩ := anchor y
  exact (px.trans (left r s)).trans (reverse_walk py)

theorem dyadic_graphConnected (k : Nat) {w : List Kind}
    (hf : Fiber (6*2^k) (18*4^k-6*2^k) w) : GraphConnected w := by
  apply graphConnected_of_nonaxial hf
  have pos : 0 < 4^k := Nat.pow_pos (by decide)
  have le : 2^k ≤ 4^k := Nat.pow_le_pow_left (by decide) k
  have square : 2^k*2^k = 4^k := (Nat.mul_pow 2 2 k).symm
  have scaled : (6*2^k)*(6*2^k) = 36*4^k := by
    rw [← square]
    change (6*2^k)*(6*2^k) = (6*6)*(2^k*2^k)
    ac_rfl
  omega

/-- The three possible neighborhoods at a degree-two right vertex on a left
    shore with only three vertices. -/
inductive Pair3 | ab | ac | bc deriving DecidableEq, Repr

def degrees3 (w : List Pair3) : Triple :=
  ⟨w.count .ab + w.count .ac, w.count .ab + w.count .bc, w.count .ac + w.count .bc⟩

/-- On three left vertices, any two graphs with the same labeled left degrees
    are related by a permutation of right labels. -/
theorem three_vertex_rigidity (u v : List Pair3) : degrees3 u = degrees3 v ↔ u.Perm v := by
  constructor
  · intro eq
    have ha := congrArg Triple.a eq
    have hb := congrArg Triple.b eq
    have hc := congrArg Triple.c eq
    simp only [degrees3] at ha hb hc
    apply List.perm_iff_count.mpr
    intro k
    cases k <;> omega
  · intro perm
    simp [degrees3, perm.count_eq]

end ButterflyRewiring
