import LeanProofs.Research.ButterflyRewiring.Basic

namespace ButterflyRewiring

theorem modFourSq (a : Nat) : (a*a) % 4 = a % 2 := by
  have h := Nat.mod_lt a (by decide : 0 < 4)
  rw [Nat.mul_mod]
  have h0 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h0 with h0 | h0 | h0 | h0 <;> rw [h0] <;> omega

theorem evenTripleOfFourDvdSquares (a b c : Nat)
    (h : (a*a + b*b + c*c) % 4 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := by
  have he : (a % 2 + b % 2 + c % 2) % 4 = 0 := by
    have hab : (a % 2 + b % 2) % 4 = a % 2 + b % 2 :=
      Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.add_mod (a*a + b*b) (c*c) 4, Nat.add_mod (a*a) (b*b) 4,
      modFourSq, Nat.mod_mod, hab] using h
  omega

theorem dyadicDescent (k a b c : Nat)
    (h1 : a+b+c=6*2^k) (h2 : a*a+b*b+c*c=18*4^k) :
    ∃ x y z : Nat, a = 2^k*x ∧ b = 2^k*y ∧ c = 2^k*z ∧
      x+y+z=6 ∧ x*x+y*y+z*z=18 := by
  induction k generalizing a b c with
  | zero => exact ⟨a,b,c, by simp, by simp, by simp, by simpa using h1, by simpa using h2⟩
  | succ k ih =>
      have hm : (a*a+b*b+c*c) % 4 = 0 := by
        rw [h2, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
      obtain ⟨ha,hb,hc⟩ := evenTripleOfFourDvdSquares a b c hm
      obtain ⟨a',rfl⟩ : ∃ a', a = a'*2 := ⟨a/2, by omega⟩
      obtain ⟨b',rfl⟩ : ∃ b', b = b'*2 := ⟨b/2, by omega⟩
      obtain ⟨c',rfl⟩ : ∃ c', c = c'*2 := ⟨c/2, by omega⟩
      have hn : a'+b'+c'=6*2^k := by
        rw [Nat.pow_succ, ← Nat.mul_assoc] at h1
        omega
      have hs : a'*a'+b'*b'+c'*c'=18*4^k := by
        have hm4 (d : Nat) : (d*2)*(d*2) = (d*d)*4 := by
          ac_rfl
        rw [hm4, hm4, hm4, Nat.pow_succ, ← Nat.mul_assoc] at h2
        omega
      obtain ⟨x,y,z,hx,hy,hz,hxy,hxyz⟩ := ih a' b' c' hn hs
      exact ⟨x,y,z, by rw [hx,Nat.pow_succ]; ac_rfl,
        by rw [hy,Nat.pow_succ]; ac_rfl,
        by rw [hz,Nat.pow_succ]; ac_rfl, hxy, hxyz⟩

end ButterflyRewiring
