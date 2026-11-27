import LeanProofs.Research.ButterflyRewiring.Basic

namespace ButterflyRewiring

def Sorted (t : Triple) := t.a ≤ t.b ∧ t.b ≤ t.c

inductive Order6 where
  | abc | bac | acb | bca | cab | cba
  deriving DecidableEq

def Order6.act : Order6 → Triple → Triple
  | .abc, t => t
  | .bac, t => ⟨t.b,t.a,t.c⟩
  | .acb, t => ⟨t.a,t.c,t.b⟩
  | .bca, t => ⟨t.b,t.c,t.a⟩
  | .cab, t => ⟨t.c,t.a,t.b⟩
  | .cba, t => ⟨t.c,t.b,t.a⟩

theorem Order6.spectral_iff {d e} (p : Order6) (t : Triple) :
    Spectral d e (p.act t) ↔ Spectral d e t := by
  cases p <;> simp [Spectral, Triple.total, Triple.energy, Order6.act, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc]

theorem Order6.isometry (p : Order6) (s t : Triple) : (p.act s).dist (p.act t) = s.dist t := by
  cases p <;> simp [Order6.act, Triple.dist, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem sorted_rep (t : Triple) : ∃ s, Sorted s ∧ ∃ p : Order6, p.act s = t := by
  obtain ⟨a,b,c⟩ := t
  by_cases ab : a ≤ b
  · by_cases bc : b ≤ c
    · exact ⟨_, ⟨ab,bc⟩, .abc, rfl⟩
    by_cases ac : a ≤ c
    · exact ⟨⟨a,c,b⟩, ⟨ac,by dsimp; omega⟩, .acb, rfl⟩
    · exact ⟨⟨c,a,b⟩, ⟨by dsimp; omega,ab⟩, .bca, rfl⟩
  · by_cases ac : a ≤ c
    · exact ⟨⟨b,a,c⟩, ⟨by dsimp; omega,ac⟩, .bac, rfl⟩
    by_cases bc : b ≤ c
    · exact ⟨⟨b,c,a⟩, ⟨bc,by dsimp; omega⟩, .cab, rfl⟩
    · exact ⟨⟨c,b,a⟩, ⟨by dsimp; omega,by dsimp; omega⟩, .cba, rfl⟩

end ButterflyRewiring
