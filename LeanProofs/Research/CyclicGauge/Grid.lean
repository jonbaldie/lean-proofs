import LeanProofs.Research.CyclicGauge.Winding

namespace LeanProofs.CyclicGauge

open Lean.Grind Std

variable {n : Nat} {a : Fin n} {s : List (Gauge n)} {x : Frame n}

def OnGrid (d : Nat) (x : Frame n) : Prop :=
  (∃ k : Int, (d : Rat) * x.total = (k : Rat)) ∧
  ∀ i, ∃ k : Int, (d : Rat) * x.p i = (k : Rat)

private def residue (z : Rat) : Rat := z - (z.floor : Rat)

private theorem residue_translate (z : Rat) (k : Int) : residue (z + k) = residue z := by
  unfold residue
  rw [Rat.floor_add_intCast, Rat.intCast_add]
  grind

private theorem coordinates_on_grid (ha : x.p a = 0) (hp : Pinned a s x)
    (d : Nat) (ht : ∃ k : Int, (d : Rat) * x.total = (k : Rat)) : OnGrid d x := by
  obtain ⟨k, hk⟩ := ht
  let v : Frame n := ⟨fun i => residue ((d : Rat) * x.p i), 0⟩
  have hva : v.p a = 0 := by
    have h0 : residue (0 : Rat) = 0 := by
      unfold residue
      conv => lhs; arg 2; arg 1; rw [← Rat.intCast_zero, Rat.floor_intCast]
      grind
    change residue ((d : Rat) * x.p a) = 0
    rw [ha, Rat.mul_zero, h0]
  have hvg (g : Gauge n) (hg : g ∈ s) (h : g.read x = (g.cap : Rat)) : g.read v = 0 := by
    have he : (d : Rat) * x.p g.dst =
        (d : Rat) * x.p g.src + ((d : Int) * g.cap - g.turn * k : Int) := by
      rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      rw [Gauge.read] at h
      calc
        _ = (d : Rat) * (x.p g.src + (g.cap : Rat) - (g.turn : Rat) * x.total) := by
          rw [show x.p g.dst = x.p g.src + (g.cap : Rat) - (g.turn : Rat) * x.total by grind]
        _ = _ := by
          rw [← hk]
          grind
    change residue ((d : Rat) * x.p g.dst) - residue ((d : Rat) * x.p g.src) +
      (g.turn : Rat) * 0 = 0
    rw [he, residue_translate]
    grind
  have hv := hp v hva hvg
  refine ⟨⟨k, hk⟩, fun i => ⟨((d : Rat) * x.p i).floor, ?_⟩⟩
  have hi := congrArg (fun f : Frame n => f.p i) hv
  change residue ((d : Rat) * x.p i) = 0 at hi
  unfold residue at hi
  grind

/-- Tight circuit data determine a common denominator and the pinned frame's total. -/
theorem pinned_cycle_grid (hx : Feasible a s x) (hp : Pinned a s x) :
    ∃ d : Nat, 0 < d ∧ d < n ∧ OnGrid d x ∧
      ∃ k : Int, CycleSource s d k ∧ (d : Rat) * x.total = (k : Rat) := by
  let tight := s.filter fun g => decide (g.read x = (g.cap : Rat))
  have he (g : Gauge n) (hg : g ∈ tight) :
      x.p g.dst - x.p g.src + (g.turn : Rat) * x.total = (g.cap : Rat) := by
    have h := (List.mem_filter.mp hg).2
    exact of_decide_eq_true h
  rcases winding_or_source tight x.p x.total he with h | ⟨d, hd, hn, k, hc, hk⟩
  · obtain ⟨q, hq⟩ := h
    let v : Frame n := ⟨fun i => ((q i : Rat) - (q a : Rat)), 1⟩
    have hva : v.p a = 0 := by change (q a : Rat) - (q a : Rat) = 0; grind
    have hv := hp v hva (fun g hg ht => by
      have eq := congrArg (fun z : Int => (z : Rat))
        (hq g (List.mem_filter.mpr ⟨hg, by simp [ht]⟩))
      rw [Rat.intCast_add, Rat.intCast_sub] at eq
      change (q g.dst : Rat) - (q a : Rat) - ((q g.src : Rat) - (q a : Rat)) +
        (g.turn : Rat) * 1 = 0
      grind)
    have hcontra := congrArg Frame.total hv
    change (1 : Rat) = 0 at hcontra
    contradiction
  · refine ⟨d, hd, hn, coordinates_on_grid hx.1 hp d ⟨k, hk⟩, k, hc.mono ?_, hk⟩
    exact fun g hg => (List.mem_filter.mp hg).1

end LeanProofs.CyclicGauge
