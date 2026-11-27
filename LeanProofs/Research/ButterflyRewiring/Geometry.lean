import LeanProofs.Research.ButterflyRewiring.Orders

namespace ButterflyRewiring

private theorem two_rises_impossible (a b c x y z : Int)
    (hs : a+b+c = x+y+z) (he : a*a+b*b+c*c = x*x+y*y+z*z)
    (h₁ : a < x) (h₂ : b ≤ y)
    (outside : (a ≤ c ∧ b ≤ c ∧ x ≤ z ∧ y ≤ z) ∨ (c ≤ a ∧ c ≤ b ∧ z ≤ x ∧ z ≤ y)) :
    False := by
  have factor : (x-a)*(c+z-a-x) + (y-b)*(c+z-b-y) = 0 := by grind
  rcases outside with big | small
  · have h := Int.mul_pos (show 0 < x-a by omega) (show 0 < c+z-a-x by omega)
    have h' := Int.mul_nonneg (show 0 ≤ y-b by omega) (show 0 ≤ c+z-b-y by omega)
    omega
  · have h := Int.mul_pos (show 0 < x-a by omega) (show 0 < -(c+z-a-x) by omega)
    have h' := Int.mul_nonneg (show 0 ≤ y-b by omega) (show 0 ≤ -(c+z-b-y) by omega)
    grind

theorem sorted_extremes {d e : Nat} {s t : Triple} (hs : Sorted s) (ht : Sorted t)
    (ss : Spectral d e s) (st : Spectral d e t) (hm : s.b ≤ t.b) :
    t.a ≤ s.a ∧ t.c ≤ s.c := by
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨ht₁,ht₂⟩ := ht
  have total : (s.a : Int) + s.b + s.c = (t.a : Int) + t.b + t.c :=
    congrArg Int.ofNat (ss.1.trans st.1.symm)
  have energy : (s.a : Int)*s.a + (s.b : Int)*s.b + (s.c : Int)*s.c =
      (t.a : Int)*t.a + (t.b : Int)*t.b + (t.c : Int)*t.c :=
    congrArg Int.ofNat (ss.2.trans st.2.symm)
  constructor
  · apply Nat.le_of_not_lt
    intro rise
    exact two_rises_impossible s.a s.b s.c t.a t.b t.c total energy
      (by omega) (by omega) (.inl ⟨by omega, by omega, by omega, by omega⟩)
  · apply Nat.le_of_not_lt
    intro rise
    exact two_rises_impossible s.c s.b s.a t.c t.b t.a (by omega) (by omega)
      (by omega) (by omega) (.inr ⟨by omega, by omega, by omega, by omega⟩)

theorem sorted_dist {d e : Nat} {s t : Triple} (hs : Sorted s) (ht : Sorted t)
    (ss : Spectral d e s) (st : Spectral d e t) (hm : s.b ≤ t.b) :
    s.dist t = 2 * (t.b - s.b) := by
  obtain ⟨ha, hc⟩ := sorted_extremes hs ht ss st hm
  have h := ss.1.trans st.1.symm
  unfold Triple.total at h
  unfold Triple.dist
  omega

private theorem span_bound (a x c u y w d : Int)
    (nonneg : 0 ≤ u) (sort₁ : a ≤ x ∧ x ≤ c) (sort₂ : u ≤ y ∧ y ≤ w)
    (sum₁ : a+x+c = d) (sum₂ : u+y+w = d)
    (energy : a*a+x*x+c*c = u*u+y*y+w*w) : 3*(y-x) ≤ d := by
  apply Int.le_of_not_gt
  intro large
  have h₁ := Int.mul_nonneg (show 0 ≤ x-a by omega) (show 0 ≤ c-x by omega)
  have h₂ := Int.mul_pos (show 0 < 3*y-d-3*x by omega) (show 0 < d-x-y by omega)
  have h₃ := Int.mul_nonneg (show 0 ≤ d-y by omega) (show 0 ≤ d-2*y by omega)
  have h₄ := Int.mul_nonneg nonneg (show 0 ≤ w by omega)
  have identity : (x-a)*(c-x) + (3*y-d-3*x)*(d-x-y) + (d-y)*(d-2*y) + u*w = 0 := by
    grind
  omega

theorem sorted_median_span {d e : Nat} {s t : Triple} (hs : Sorted s) (ht : Sorted t)
    (ss : Spectral d e s) (st : Spectral d e t) :
    3 * (t.b - s.b) ≤ d := by
  have energy : (s.a : Int)*s.a + (s.b : Int)*s.b + (s.c : Int)*s.c =
      (t.a : Int)*t.a + (t.b : Int)*t.b + (t.c : Int)*t.c :=
    congrArg Int.ofNat (ss.2.trans st.2.symm)
  obtain ⟨hs₁, hs₂⟩ := hs
  obtain ⟨ht₁, ht₂⟩ := ht
  have h := span_bound s.a s.b s.c t.a t.b t.c d (by omega) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (congrArg Int.ofNat ss.1) (congrArg Int.ofNat st.1) energy
  omega

end ButterflyRewiring
