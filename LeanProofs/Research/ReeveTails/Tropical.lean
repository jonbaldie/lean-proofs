import LeanProofs.Research.ReeveTails.Mean
import LeanProofs.Research.ReeveTails.Triangle

namespace ReeveTails.Planar

/-- Halving the number of summands at a lattice midpoint costs at most half the input energy. -/
theorem round_half_mean {E : Int × Int → Nat} (hE : Convex E) {m : Nat} (hm : 0 < m)
    (xs : List (Int × Int)) (h : Int × Int)
    (hlen : xs.length = 2 * m) (hx : sumX xs = 2 * h.1) (hy : sumY xs = 2 * h.2) :
    ∃ ys, MeanFiber m h ys ∧ 2 * totalEnergy E ys ≤ totalEnergy E xs := by
  obtain ⟨u, v, w, D, a, b, c, hD, ht, hmx, hmy, hcost⟩ := mean_triangle E hm xs h hlen hx hy
  obtain ⟨ys, hn, hX, hY, he, _⟩ := triangle_refine_list hE u v w h hm hD ht hmx hmy
  refine ⟨ys, ⟨hn, hX, hY⟩, ?_⟩
  change D * totalEnergy E ys ≤ m * (a * E u + b * E v + c * E w) at he
  apply Nat.le_of_mul_le_mul_left _ hD
  calc
    D * (2 * totalEnergy E ys) = 2 * (D * totalEnergy E ys) := by grind
    _ ≤ 2 * (m * (a * E u + b * E v + c * E w)) := Nat.mul_le_mul_left _ he
    _ = (2 * m) * (a * E u + b * E v + c * E w) := (Nat.mul_assoc ..).symm
    _ ≤ D * totalEnergy E xs := hcost

/-- Any two rows with lattice midpoint sum have a midpoint row with at most their average cost. -/
theorem tropical_midpoint_rows {E : Int × Int → Nat} (hE : Convex E) {m : Nat} (hm : 0 < m)
    {x y h : Int × Int} (hx : x.1 + y.1 = 2 * h.1) (hy : x.2 + y.2 = 2 * h.2)
    {xs ys : List (Int × Int)} (hxs : MeanFiber m x xs) (hys : MeanFiber m y ys) :
    ∃ zs, MeanFiber m h zs ∧ 2 * totalEnergy E zs ≤ totalEnergy E xs + totalEnergy E ys := by
  obtain ⟨hxn, hxx, hxy⟩ := hxs
  obtain ⟨hyn, hyx, hyy⟩ := hys
  obtain ⟨zs, hz, he⟩ := round_half_mean hE hm (xs ++ ys) h
    (by rw [List.length_append, hxn, hyn]; omega)
    (by
      change (xs.map Prod.fst).sum = _ at hxx
      change (ys.map Prod.fst).sum = _ at hyx
      simpa [sumX, List.map_append, List.sum_append, hxx, hyx] using hx)
    (by
      change (xs.map Prod.snd).sum = _ at hxy
      change (ys.map Prod.snd).sum = _ at hyy
      simpa [sumY, List.map_append, List.sum_append, hxy, hyy] using hy)
  exact ⟨zs, hz, by simpa [totalEnergy, List.map_append, List.sum_append] using he⟩

/-- The planar infimal convolution satisfies the midpoint inequality for every positive count. -/
theorem tropical_midpoint {E : Int × Int → Nat} (hE : Convex E) {m : Nat} (hm : 0 < m)
    (x y h : Int × Int) (hx : x.1 + y.1 = 2 * h.1) (hy : x.2 + y.2 = 2 * h.2) :
    2 * infimalConvolution E hm h ≤ infimalConvolution E hm x + infimalConvolution E hm y := by
  obtain ⟨xs, hxs, hre, _⟩ := infimalConvolution_spec E hm x
  obtain ⟨ys, hys, hse, _⟩ := infimalConvolution_spec E hm y
  obtain ⟨zs, hzs, he⟩ := tropical_midpoint_rows hE hm hx hy hxs hys
  obtain ⟨_, _, _, hmin⟩ := infimalConvolution_spec E hm h
  rw [← hre, ← hse]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (hmin zs hzs)) he

end ReeveTails.Planar
