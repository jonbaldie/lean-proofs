import LeanProofs.Research.ButterflyRewiring.Basic

namespace ButterflyRewiring

/-- At each of the four left vertices, count the labels incident to it. -/
def Regular (d : Nat) (w : List Kind) : Prop :=
  w.count .ab + w.count .ac + w.count .ad = d ∧
  w.count .ab + w.count .bd + w.count .bc = d ∧
  w.count .cd + w.count .ac + w.count .bc = d ∧
  w.count .cd + w.count .bd + w.count .ad = d

/-- Number of unordered pairs among n distinct labels. -/
def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

/-- A butterfly consists of two right labels with the same two neighbors. -/
def butterflies (w : List Kind) :=
  pairs (w.count .ab) + pairs (w.count .cd) + pairs (w.count .ac) +
  pairs (w.count .bd) + pairs (w.count .ad) + pairs (w.count .bc)

def Fiber (d b : Nat) (w : List Kind) := Regular d w ∧ butterflies w = b

def Connected (d b q : Nat) := ∀ u v, Fiber d b u → Fiber d b v →
  Path (fun w z => Fiber d b z ∧ removed w z ≤ q) u v

def signature (w : List Kind) : Triple := ⟨w.count .ab, w.count .ac, w.count .ad⟩

theorem realizes_signature {w t} (h : Realizes w t) : signature w = t := by
  cases t
  obtain ⟨ha,hb,hc⟩ := And.intro (h .ab) (And.intro (h .ac) (h .ad))
  simp_all [signature, Triple.count]

theorem realizes_regular {w d} (h : Regular d w) : Realizes w (signature w) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  intro k
  cases k <;> simp [signature, Triple.count] <;> omega

theorem pairs_identity (n : Nat) : 2 * pairs n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs, Nat.mul_succ, Nat.succ_mul]; omega

theorem energy_eq {w t} (h : Realizes w t) : t.energy = butterflies w + t.total := by
  unfold Realizes at h
  have ha := pairs_identity t.a
  have hb := pairs_identity t.b
  have hc := pairs_identity t.c
  simp only [butterflies, h, Triple.count, Triple.total, Triple.energy]
  omega

theorem fiber_of_realizes {w t d b} (h : Realizes w t) (hs : Spectral d (b+d) t) :
    Fiber d b w := by
  obtain ⟨ht, he⟩ := hs
  have h' := energy_eq h
  constructor
  · unfold Realizes at h
    simpa only [Regular, h, Triple.count, and_self, Triple.total] using ht
  · omega

theorem spectral_of_fiber {w d b} (h : Fiber d b w) : Spectral d (b+d) (signature w) := by
  have he := energy_eq (realizes_regular h.1)
  have ht : (signature w).total = d := h.1.1
  exact ⟨ht, by rw [he, h.2, ht]⟩

theorem fiber_perm {u v d b} (h : Fiber d b u) (p : u.Perm v) : Fiber d b v := by
  simpa only [Fiber, Regular, butterflies, ← p.count_eq] using h

theorem triple_dist_symm (s t : Triple) : s.dist t = t.dist s := by
  unfold Triple.dist
  omega

end ButterflyRewiring
