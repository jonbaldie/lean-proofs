import LeanProofs.Research.ButterflyRewiring.Fiber
import LeanProofs.Research.ButterflyRewiring.Transport
import LeanProofs.Research.ButterflyRewiring.Labels

namespace ButterflyRewiring

theorem fiber_length {w d b} (h : Fiber d b w) : w.length = 2*d := by
  have hp := (perm_blocks (realizes_regular h.1)).length_eq
  rw [blocks_length, show (signature w).a + (signature w).b + (signature w).c = d from h.1.1] at hp
  exact hp

theorem project_path {d b q u v} (hu : Fiber d b u)
    (p : Path (fun w z => Fiber d b z ∧ removed w z ≤ q) u v) :
    Fiber d b v ∧
    Path (fun x y => Spectral d (b+d) y ∧ x.dist y ≤ q) (signature u) (signature v) := by
  induction p with
  | refl => exact ⟨hu, .refl _⟩
  | tail _ h ih =>
    have hl := (fiber_length ih.1).trans (fiber_length h.1).symm
    have hd := dist_le_removed (realizes_regular ih.1.1) (realizes_regular h.1.1) hl
    exact ⟨h.1, .tail ih.2 ⟨spectral_of_fiber h.1, Nat.le_trans hd h.2⟩⟩

theorem connected_quotient {d b q} (hc : Connected d b q) : QuotConnected d (b+d) q := by
  intro s t hs ht
  have p := hc _ _ (fiber_of_realizes (realizes_blocks s) hs)
    (fiber_of_realizes (realizes_blocks t) ht)
  simpa only [realizes_signature (realizes_blocks _)] using
    (project_path (fiber_of_realizes (realizes_blocks s) hs) p).2

theorem equal_of_unit_step {d b u v} (hu : Fiber d b u) (hv : Fiber d b v)
    (h : removed u v ≤ 1) : u = v := by
  have hlen := (fiber_length hu).trans (fiber_length hv).symm
  have ru := realizes_regular hu.1
  have rv := realizes_regular hv.1
  have hd := dist_le_removed ru rv hlen
  have eqSig {s t : Triple} (h₁ : s.total = t.total) (h₂ : s.dist t ≤ 1) : s = t := by
    cases s; cases t
    dsimp [Triple.total] at h₁
    dsimp [Triple.dist] at h₂
    congr 1 <;> omega
  have he := eqSig ((spectral_of_fiber hu).1.trans (spectral_of_fiber hv).1.symm)
    (Nat.le_trans hd h)
  apply eq_of_perm_removed_le_one _ h
  exact (perm_blocks ru).trans (he ▸ (perm_blocks rv).symm)

private theorem frozen {d b q u v} (hu : Fiber d b u) (hq : q ≤ 1)
    (p : Path (fun w z => Fiber d b z ∧ removed w z ≤ q) u v) : u = v := by
  induction p with
  | refl => rfl
  | tail _ h ih => exact ih.trans (equal_of_unit_step (ih ▸ hu) h.1 (Nat.le_trans h.2 hq))

theorem two_le_of_connected {d b q t} (hs : Spectral d (b+d) t) (hd : 0 < d)
    (hc : Connected d b q) : 2 ≤ q := by
  have hr := realizes_blocks t
  have hf := fiber_of_realizes hr hs
  have mem {e : Kind} (h : 0 < t.count e) : e ∈ blocks t :=
    List.count_pos_iff.mp ((hr e).symm ▸ h)
  have diff : ∃ e f : Kind, e ≠ f ∧ e ∈ blocks t ∧ f ∈ blocks t := by
    have ht := hs.1
    unfold Triple.total at ht
    by_cases ha : 0 < t.a
    · exact ⟨.ab,.cd, by decide, mem ha, mem ha⟩
    by_cases hb : 0 < t.b
    · exact ⟨.ac,.bd, by decide, mem hb, mem hb⟩
    have h : 0 < t.c := by omega
    exact ⟨.ad,.bc, by decide, mem h, mem h⟩
  obtain ⟨e,f,hne,he,hf'⟩ := diff
  have h₁ := fiber_perm hf (List.perm_cons_erase he)
  have h₂ := fiber_perm hf (List.perm_cons_erase hf')
  apply Nat.le_of_not_lt
  intro hq
  have eq := frozen h₁ (by omega : q ≤ 1) (hc _ _ h₁ h₂)
  exact hne (List.cons.inj eq).1

theorem connected_zero (b q : Nat) : Connected 0 b q := by
  intro u v hu hv
  have eu := List.length_eq_zero_iff.mp (fiber_length hu)
  have ev := List.length_eq_zero_iff.mp (fiber_length hv)
  rw [eu, ev]
  exact .refl _

end ButterflyRewiring
