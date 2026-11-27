import LeanProofs.Research.ButterflyRewiring.Dyadic
import LeanProofs.Research.ButterflyRewiring.Medians

namespace ButterflyRewiring

/-- On the quotient by both shores, the cutoff 2D is at most one sixth of 4S edges. -/
theorem medianGap_third_bound (S e : Nat) : 3 * medianGap S e ≤ S := by
  have step {s t : Triple} (hs : Spectral S e s) (ht : Spectral S e t)
      (ss : Sorted s) (st : Sorted t) : s.dist t ≤ 2 * (S / 3) := by
    cases Nat.le_total s.b t.b with
    | inl h =>
      rw [sorted_dist ss st hs ht h]
      have := sorted_median_span ss st hs ht
      omega
    | inr h =>
      have symm : s.dist t = t.dist s := by unfold Triple.dist; omega
      rw [symm, sorted_dist st ss ht hs h]
      have := sorted_median_span st ss ht hs
      omega
  have bound := (sorted_connected_iff_gap S e (2*(S/3))).mp
    (fun _ _ hs ht ss st => .tail (.refl _) ⟨ht,st,step hs ht ss st⟩)
  omega

theorem dyadic_sorted_iff (k : Nat) (t : Triple) :
    Sorted t ∧ Spectral (6*2^k) (18*4^k) t ↔
      t = ⟨2^k,2^k,4*2^k⟩ ∨ t = ⟨0,3*2^k,3*2^k⟩ := by
  have hm : 0 < 2^k := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨⟨hab,hbc⟩,ht,he⟩
    obtain ⟨a,b,c,ha,hb,hc,h1,h2⟩ := dyadicDescent k t.a t.b t.c ht he
    rw [ha,hb] at hab
    rw [hb,hc] at hbc
    have o₁ := Nat.le_of_mul_le_mul_left hab hm
    have o₂ := Nat.le_of_mul_le_mul_left hbc hm
    have base : ∀ x y z : Fin 7, x ≤ y → y ≤ z → x.val+y.val+z.val = 6 →
        x.val*x.val+y.val*y.val+z.val*z.val = 18 →
        (x.val=1 ∧ y.val=1 ∧ z.val=4) ∨ (x.val=0 ∧ y.val=3 ∧ z.val=3) := by decide
    have h := base ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ o₁ o₂ h1 h2
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      cases t <;> simp_all [Nat.mul_comm]
  · have square : 2^k * 2^k = 4^k := by rw [← Nat.mul_pow]
    rintro (rfl | rfl) <;> simp [Sorted, Spectral, Triple.total, Triple.energy] <;> grind

theorem dyadic_medianGap (k : Nat) : medianGap (6*2^k) (18*4^k) = 2 * 2^k := by
  let m := 2^k
  let s : Triple := ⟨m,m,4*m⟩
  let t : Triple := ⟨0,3*m,3*m⟩
  have pos : 0 < m := Nat.pow_pos (by decide)
  have hs := (dyadic_sorted_iff k s).mpr (Or.inl rfl)
  have ht := (dyadic_sorted_iff k t).mpr (Or.inr rfl)
  have gap : Consecutive (6*m) (18*4^k) s t := by
    constructor
    · change m < 3*m
      omega
    · intro z hz sz l r
      rcases (dyadic_sorted_iff k z).mp ⟨sz,hz⟩ with eq | eq
      · change z = s at eq
        rw [eq] at l
        exact (Nat.lt_irrefl _) l
      · change z = t at eq
        rw [eq] at r
        exact (Nat.lt_irrefl _) r
  let D := medianGap (6*m) (18*4^k)
  have path := (sorted_connected_iff_gap (6*m) (18*4^k) (2*D)).mpr (Nat.le_refl _) s t
    hs.2 ht.2 hs.1 ht.1
  have lower := consecutive_gap_le_of_path gap hs.2 (by rw [median_sorted hs.1]; omega)
    (by rw [median_sorted ht.1]; omega) (path.map fun he => ⟨he.1,he.2.2⟩)
  change 2*(3*m-m) ≤ 2*D at lower
  have upper : 3*D ≤ 6*m := medianGap_third_bound _ _
  change D = 2*m
  omega

end ButterflyRewiring
