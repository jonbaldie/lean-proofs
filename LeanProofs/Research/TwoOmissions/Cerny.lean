import LeanProofs.Research.TwoOmissions.Basic

namespace TwoOmissions

variable {n : Nat}

private def cernyMap (hn : 2 ≤ n) (x : Q n) : Q n :=
  if x.val = 0 then ⟨1, by omega⟩ else x

/-- The Černý automaton in coordinates where zero is the excluded state. -/
def cerny (hn : 2 ≤ n) : Automaton n where
  a := cernyMap hn
  p := ⟨0, by omega⟩
  q := ⟨1, by omega⟩
  t := ⟨1, by omega⟩
  ne := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  miss x := by unfold cernyMap; split <;> simp_all
  dup x := by
    unfold cernyMap
    split
    · rename_i h
      exact iff_of_true rfl (Or.inl (Fin.ext h))
    · rename_i h
      constructor
      · exact Or.inr
      · rintro (hx | hx)
        · exact False.elim (h (congrArg Fin.val hx))
        · exact hx
  single y h₀ h₁ := by
    refine ⟨y, by simp [cernyMap, h₀], ?_⟩
    intro z hz
    unfold cernyMap at hz
    split at hz
    · exact False.elim (h₁ hz.symm)
    · exact hz

theorem cernyUnitEdge (hn : 2 ≤ n) : UnitEdge (cerny hn) := by
  let A := cerny hn
  refine ⟨A.a, A.p, A.q, fun hr => ⟨_, Reach.a hr⟩, A.ne, A.miss, ?_, ?_, ?_⟩
  · exact congrArg Fin.val (pImage A)
  · exact congrArg Fin.val (qImage A)
  · intro y hy
    exact ⟨y, by simp [A, cerny, cernyMap, hy]⟩

private theorem cerny_fixed (hn : 2 ≤ n) (x : Q n) (hx : x.val ≠ 0) :
    (cerny hn).a x = x := by
  simp [cerny, cernyMap, hx]

private theorem singletonCost (hn : 2 ≤ n) {H : Q n → Prop} {k : Nat}
    (hr : Reach (cerny hn) k H) : ∀ x, H x → 1+x.val ≤ k := by
  induction hr with
  | start => exact fun _ hx => False.elim hx
  | a hr ih =>
    intro x hx
    by_cases h : x.val = 0
    · omega
    · have := ih x (hx x (cerny_fixed hn x h))
      omega
  | b hr ih =>
    intro x hx
    obtain ⟨u, rfl⟩ := rot_surj x 1
    have := ih u ((stepB_rot _ _).1 hx)
    have h : (rot u 1).val ≤ u.val + 1 := Nat.mod_le _ _
    omega

/-- The second endpoint of an adjacent missing pair records the extra rotation
    since the pair first crossed the cut between the last state and zero. -/
theorem cernyAdjacentCost (hn : 2 ≤ n) {H : Q n → Prop} {k : Nat}
    (hr : Reach (cerny hn) k H) :
    ∀ x, H x → H (rot x 1) → n + 1 + (rot x 1).val ≤ k := by
  induction hr with
  | start => exact fun _ hx _ => False.elim hx
  | @a k H hr ih =>
    intro x hx hy
    let y := rot x 1
    change stepA (cerny hn) H y at hy
    change n+1+y.val ≤ k+1
    by_cases h : y.val = 0
    · have last : x.val+1 = n := by
        have hxlt := x.isLt
        by_cases hlt : x.val + 1 < n
        · have hval : y.val = x.val + 1 := Nat.mod_eq_of_lt hlt
          omega
        · omega
      have hpre := singletonCost hn hr x (hx x (cerny_fixed hn x (by omega)))
      omega
    · have hy' : H y := hy y (cerny_fixed hn y h)
      have hx' : H x := by
        by_cases hx₀ : x.val = 0
        · have hy₁ : y.val = 1 := by
            change (x.val+1)%n = 1
            simp [hx₀, Nat.mod_eq_of_lt (show 1 < n by omega)]
          apply hy x
          apply Fin.ext
          simpa [cerny, cernyMap, hx₀] using hy₁.symm
        · exact hx x (cerny_fixed hn x hx₀)
      have := ih x hx' hy'
      change n+1+y.val ≤ k at this
      omega
  | b hr ih =>
    intro x hx hy
    obtain ⟨u, rfl⟩ := rot_surj x 1
    have h := ih u ((stepB_rot _ _).1 hx) ((stepB_rot _ _).1 hy)
    have : (rot (rot u 1) 1).val ≤ (rot u 1).val + 1 := Nat.mod_le _ _
    omega

/-- Omitting the last two states of the Černý automaton takes at least two full cycles. -/
theorem cernyLower (hn : 3 ≤ n) :
    ∃ x y : Q n, x ≠ y ∧ ∀ k, Reach (cerny (by omega : 2 ≤ n)) k (pair x y) → 2*n ≤ k := by
  let x : Q n := ⟨n-2, by omega⟩
  let y : Q n := ⟨n-1, by omega⟩
  have hx : x.val = n-2 := rfl
  have hy : y.val = n-1 := rfl
  have hrot : rot x 1 = y := by
    apply Fin.ext
    change (x.val+1)%n = y.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨x, y, fun he => ?_, ?_⟩
  · have := congrArg Fin.val he
    omega
  · intro k hr
    have h := cernyAdjacentCost (by omega) hr x (Or.inl rfl) (Or.inr hrot)
    rw [hrot, hy] at h
    omega

end TwoOmissions
