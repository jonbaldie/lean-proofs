import LeanProofs.Research.ButterflyRewiring.Orders
import LeanProofs.Research.ButterflyRewiring.Fiber

namespace ButterflyRewiring

abbrev SpecPath (d e q : Nat) (s t : Triple) :=
  Path (fun x y => Spectral d e y ∧ x.dist y ≤ q) s t

theorem order_path {d e q s t} (p : Order6) (h : SpecPath d e q s t) :
    SpecPath d e q (p.act s) (p.act t) := by
  induction h with
  | refl => exact .refl _
  | tail _ he ih => exact .tail ih ⟨(p.spectral_iff _).mpr he.1, by simpa only [p.isometry] using he.2⟩

theorem reverse_path {s t d e q} (hs : Spectral d e s) (h : SpecPath d e q s t) :
    SpecPath d e q t s := by
  suffices Spectral d e t ∧ SpecPath d e q t s from this.2
  induction h with
  | refl => exact ⟨hs,.refl _⟩
  | @tail y z _ he ih =>
    have step : SpecPath d e q z y :=
      .tail (.refl _) ⟨ih.1, (triple_dist_symm z y) ▸ he.2⟩
    exact ⟨he.1,step.trans ih.2⟩

private theorem generate_orders {d e q} (s : Triple)
    (lo : SpecPath d e q s (Order6.act .bac s)) (hi : SpecPath d e q s (Order6.act .acb s))
    (p : Order6) : SpecPath d e q s (p.act s) := by
  have cab : SpecPath d e q s (Order6.act .cab s) := lo.trans (order_path .bac hi)
  cases p with
  | abc => exact .refl _
  | bac => exact lo
  | acb => exact hi
  | bca => exact hi.trans (order_path .acb lo)
  | cab => exact cab
  | cba => exact cab.trans (order_path .cab lo)

/-- Travel to each adjacent-coordinate swap in the sorted chamber and transport the
    return path by the same coordinate permutation. -/
theorem connected_of_chambers {d e q}
    (walk : ∀ {s t}, Spectral d e s → Spectral d e t → Sorted s → Sorted t → SpecPath d e q s t)
    (lo : ∃ w, Spectral d e w ∧ Sorted w ∧ 2*(w.b-w.a) ≤ q)
    (hi : ∃ w, Spectral d e w ∧ Sorted w ∧ 2*(w.c-w.b) ≤ q) :
    QuotConnected d e q := by
  obtain ⟨l,hl,sl,gl⟩ := lo
  obtain ⟨r,hr,sr,gr⟩ := hi
  have orbit {s} (hs : Spectral d e s) (ss : Sorted s) (p : Order6) :
      SpecPath d e q s (p.act s) := by
    apply generate_orders
    · have h := walk hs hl ss sl
      have hd : l.dist (Order6.act .bac l) ≤ q := by
        dsimp [Triple.dist, Order6.act]
        have := sl.1
        omega
      exact (h.tail ⟨(Order6.spectral_iff .bac l).mpr hl, hd⟩).trans
        (order_path .bac (walk hl hs sl ss))
    · have h := walk hs hr ss sr
      have hd : r.dist (Order6.act .acb r) ≤ q := by
        dsimp [Triple.dist, Order6.act]
        have := sr.2
        omega
      exact (h.tail ⟨(Order6.spectral_iff .acb r).mpr hr, hd⟩).trans
        (order_path .acb (walk hr hs sr ss))
  intro x y hx hy
  obtain ⟨s,ss,p,rfl⟩ := sorted_rep x
  obtain ⟨t,st,r,rfl⟩ := sorted_rep y
  have hs := (p.spectral_iff s).mp hx
  have ht := (r.spectral_iff t).mp hy
  exact ((reverse_path hs (orbit hs ss p)).trans (walk hs ht ss st)).trans (orbit ht st r)

end ButterflyRewiring
