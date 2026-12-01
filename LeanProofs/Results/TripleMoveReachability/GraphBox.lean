import LeanProofs.Results.TripleMoveReachability.GraphSafety
import LeanProofs.Results.TripleMoveReachability.GraphSchedule

namespace LeanProofs.TripleMoves.GraphOrder

/-- A single common order is necessary and sufficient for every compatible pair
in every integer box with the specified endpoint margins to retain its distance. -/
theorem universalBoxGeodesics_iff_commonOrder (G : Graph n) (hg : G.Grounded)
    (lower upper : Fin n → Nat)
    (hl : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (lower v : Int))
    (hu : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (upper v : Int))
    (hpl : ∀ v, G.active v = false → G.activeDegree v / 2 ≤ lower v)
    (hpu : ∀ v, G.active v = false → G.activeDegree v / 2 ≤ upper v) :
    UniversalBoxGeodesics G lower upper ↔ ∃ order, CommonOrder G lower upper order := by
  refine ⟨commonOrder_of_universalBoxGeodesics G hg lower upper hl hu, ?_⟩
  rintro ⟨order, ho⟩ lo hi x c hc hends
  obtain ⟨moves, hs, hp⟩ := GraphSchedule.exists_shortest_rounded_prefix G hg hc order.idxOf
  exact ⟨moves, hs, fun k hk => GraphSafety.roundedPrefix_box_safe G lower upper order ho
    hl hu hpl hpu lo hi x c _ hc (hp k hk) hends⟩

/-- The minimally padded box for the once-positive script is a complete test. -/
theorem universalBoxGeodesics_iff_once (G : Graph n) (hg : G.Grounded)
    (lower upper : Fin n → Nat)
    (hl : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (lower v : Int))
    (hu : ∀ v, G.active v = true → (G.degree v : Int) - 1 ≤ (upper v : Int))
    (hpl : ∀ v, G.active v = false → G.activeDegree v / 2 ≤ lower v)
    (hpu : ∀ v, G.active v = false → G.activeDegree v / 2 ≤ upper v) :
    UniversalBoxGeodesics G lower upper ↔
      ∃ moves, Shortest G (onceTarget G) moves ∧ InOnceHull G lower upper moves :=
  (universalBoxGeodesics_iff_commonOrder G hg lower upper hl hu hpl hpu).trans
    (exists_shortest_once_in_hull_iff G hg lower upper hl hu).symm

end LeanProofs.TripleMoves.GraphOrder
