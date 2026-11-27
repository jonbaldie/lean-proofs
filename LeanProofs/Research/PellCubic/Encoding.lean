import LeanProofs.Research.PellCubic.Bands
import LeanProofs.Research.PellCubic.Grid
import LeanProofs.Research.PellCubic.Local

namespace PellCubic

def siteEdits (x d : Int) : List (Int × Int) :=
  List.replicate d.natAbs (x, d.sign)

def edits (m r : Nat) (u : Int → Int) : List (Int × Int) :=
  (grid m).flatMap fun x => siteEdits x (u x-profile r x)

private theorem replicate_sum (n : Nat) (x : Int) : (List.replicate n x).sum = (n : Int)*x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]; grind

private theorem site_total (x d : Int) (f : Int → Int) :
    total (siteEdits x d) (fun z => f z.1 * z.2) = f x * d := by
  simp only [total, siteEdits, List.map_replicate, replicate_sum]
  have hx := Int.sign_mul_natAbs d
  grind only

theorem edits_total (m r : Nat) (u f : Int → Int) :
    total (edits m r u) (fun z => f z.1 * z.2) =
    gridSum m (fun x => f x * u x) - gridSum m (fun x => f x * profile r x) := by
  unfold edits gridSum
  generalize grid m = sites
  induction sites with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    have ha (a b : List (Int × Int)) (g : Int × Int → Int) :
        total (a++b) g = total a g + total b g := by simp [total, List.sum_append]
    rw [ha, site_total, ih]
    grind only

theorem edits_unit (m r : Nat) (u : Int → Int) (hu : Feasible m u) :
    UnitEdits r (edits m r u) := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := List.mem_flatMap.mp hz
  let d := u x - profile r x
  have hh : z ∈ List.replicate d.natAbs (x,d.sign) := hz
  obtain ⟨hn,he⟩ := List.mem_replicate.mp hh
  subst z
  have hb := hu.1 x hx
  change (d.sign = -1 ∨ d.sign = 1) ∧ d.sign*q r x ≤ 0
  have hd : d ≠ 0 := by intro hz; simp [hz] at hn
  have eq : d = u x - (q r x).sign := rfl
  by_cases hp : 0 < q r x
  · rw [Int.sign_eq_one_of_pos hp] at eq
    have hh : d < 0 := by omega
    simp [Int.sign_eq_neg_one_of_neg hh]; omega
  · by_cases hn : q r x < 0
    · rw [Int.sign_eq_neg_one_of_neg hn] at eq
      have hh : 0 < d := by omega
      simp [Int.sign_eq_one_of_pos hh]; omega
    · have hz : q r x = 0 := by omega
      by_cases hn : d < 0
      · simp [hz, Int.sign_eq_neg_one_of_neg hn]
      · simp [hz, Int.sign_eq_one_of_pos (show 0 < d by omega)]

theorem edits_present (m r : Nat) (u : Int → Int) (x : Int) (hx : x ∈ grid m)
    (hd : u x ≠ profile r x) :
    (x,(u x - profile r x).sign) ∈ edits m r u := by
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_replicate.mpr ⟨?_,rfl⟩⟩
  intro h
  have he := Int.natAbs_eq_zero.mp h
  omega

def band (r : Int) (z : Int × Int) : Bands.Edit where
  region := if rootIndex r z.1 = 0 then .center else if rootIndex r z.1 = 1 then .right else .left
  positive := decide (z.2 = 1)
  distance := (offset r z.1).natAbs

theorem band_spec (r : Int) (z : Int × Int) (hr : 0 < r)
    (he : z.2 = -1 ∨ z.2 = 1) (hs : z.2*q r z.1 ≤ 0) :
    (band r z).a = rootIndex r z.1 ∧ (band r z).e = z.2 ∧
    (band r z).b = offset r z.1 ∧ (band r z).t = mag (offset r z.1) := by
  have hd := edit_direction r z.1 z.2 hr he hs
  have hm := mag_eq_natAbs (offset r z.1)
  rcases rootIndex_cases r z.1 with h | h | h <;> rcases he with he | he <;>
    simp [band, Bands.Edit.a, Bands.Edit.e, Bands.Edit.b, Bands.Edit.t, h, he] at hd ⊢ <;>
    omega

structure BandMoments (r h d : Int) (xs : List Bands.Edit) : Prop where
  distance : Bands.sum xs Bands.Edit.t ≤ 6*h
  squares : Bands.sum xs (fun z => z.t^2) ≤ 36*h^2
  first : Bands.sum xs (fun z => z.b*z.e) = -2*d
  mixed : Bands.sum xs (fun z => z.a*z.b*z.e) = 0
  second : Bands.sum xs (fun z => z.b^2*z.e) = 0

theorem band_moments (r h d : Int) (xs : List (Int × Int)) (hr : 0 < r)
    (hu : UnitEdits r xs) (hs : Separated r h d xs) :
    BandMoments r h d (xs.map (band r)) ∧
    Bands.sum (xs.map (band r)) (Bands.Edit.cost r) = total xs (fun z => -(z.2*q r z.1)) := by
  have bridge (f : Bands.Edit → Int) (g : Int × Int → Int)
      (hf : ∀ z ∈ xs, f (band r z) = g z) :
      Bands.sum (xs.map (band r)) f = total xs g := by
    simpa [Bands.sum, total, List.map_map, Function.comp_def] using
      total_congr xs (fun z => f (band r z)) g hf
  have H (z) (hz : z ∈ xs) := band_spec r z hr (hu z hz).1 (hu z hz).2
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [bridge _ _ (fun z hz => (H z hz).2.2.2)]; exact hs.dist
  · rw [bridge _ (fun z => offset r z.1^2) (by
      intro z hz
      rw [(H z hz).2.2.2]
      unfold mag
      by_cases h : 0 ≤ offset r z.1
      · rw [Int.max_eq_left (by omega)]
      · rw [Int.max_eq_right (by omega)]; grind only)]
    exact hs.squares
  · rw [bridge _ _ (fun z hz => by rw [(H z hz).2.2.1,(H z hz).2.1])]
    exact hs.offsetMoment
  · rw [bridge _ _ (fun z hz => by rw [(H z hz).1,(H z hz).2.2.1,(H z hz).2.1])]
    exact hs.mixed
  · rw [bridge _ _ (fun z hz => by rw [(H z hz).2.2.1,(H z hz).2.1])]
    exact hs.offsetSquare
  · apply bridge
    intro z hz
    obtain ⟨ha,he,hb,_⟩ := H z hz
    simp only [Bands.Edit.cost,ha,he,hb,offset,q]
    grind only

theorem edits_cost (m r : Nat) (u : Int → Int) (hu : Feasible m u) :
    total (edits m r u) (fun z => -(z.2*q r z.1)) = envelope m r - moment m 3 u := by
  let xs := edits m r u
  have hc := edits_total m r u (gridQ r)
  have hneg := total_scale xs (-1) (fun z => gridQ r z.1 * z.2)
  have heq := total_congr xs (fun z => -(z.2*q r z.1)) (fun z => -1*(gridQ r z.1*z.2))
    (fun z _ => by unfold q gridQ; grind only)
  change total xs _ = _
  rw [heq,hneg]
  change total xs _ = _ at hc
  rw [hc, residual_moment]
  have hf := hu.2.2.1
  unfold envelope
  grind only

end PellCubic
