import LeanProofs.Results.TripleMoveReachability.Proof
import LeanProofs.Results.TripleMoveReachability.UnitPath

namespace LeanProofs.TripleMoves

/-- A unit triple move applies amplitude `s = ±1` at a triple of adjacent row entries. -/
inductive ListUnitMove : List Int → List Int → Prop where
  | head (a b c s : Int) (xs : List Int) (unit : s = 1 ∨ s = -1) :
      ListUnitMove (a :: b :: c :: xs) ((a + s) :: (b - 2 * s) :: (c + s) :: xs)
  | under (a : Int) : ListUnitMove xs ys → ListUnitMove (a :: xs) (a :: ys)

theorem ListUnitMove.toMove {xs ys : List Int} (h : ListUnitMove xs ys) : Move xs ys := by
  induction h with
  | head a b c s xs _ => exact .head a b c s xs
  | under a _ ih => exact .under a ih

/-- A `k`-step unit triple-move path whose intermediate and endpoint rows satisfy `allowed`. -/
inductive ListUnitPath (allowed : List Int → Prop) :
    Nat → List Int → List Int → Prop where
  | refl (h : allowed xs) : ListUnitPath allowed 0 xs xs
  | step (h : allowed xs) (move : ListUnitMove xs ys)
      (tail : ListUnitPath allowed k ys zs) :
      ListUnitPath allowed (k + 1) xs zs

theorem ListUnitPath.toReachable {allowed : List Int → Prop} {k : Nat} {xs ys : List Int}
    (hpath : ListUnitPath allowed k xs ys) : Reachable xs ys := by
  induction hpath with
  | refl => exact .refl _
  | step _ move _ ih => exact .step move.toMove ih

/-- Every entry of the row is at least `floor`. -/
def RowFloor (floor : Int) (xs : List Int) : Prop :=
  ∀ a ∈ xs, floor ≤ a

theorem rowFloor_iff_getElem (floor : Int) (xs : List Int) :
    RowFloor floor xs ↔ ∀ (j : Nat) (hj : j < xs.length), floor ≤ xs[j] := by
  constructor
  · intro h j hj
    exact h xs[j] (List.getElem_mem hj)
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact h j hj

/-- Add a uniform integer buffer to every entry of a row. -/
def withBuffer (buffer : Int) (xs : List Int) : List Int :=
  xs.map (· + buffer)

@[simp] theorem withBuffer_length (buffer : Int) (xs : List Int) :
    (withBuffer buffer xs).length = xs.length := by
  simp [withBuffer]

@[simp] theorem getElem_withBuffer (buffer : Int) (xs : List Int) (j : Nat)
    (hj : j < (withBuffer buffer xs).length) :
    (withBuffer buffer xs)[j] = xs[j]'(by simpa using hj) + buffer := by
  simp [withBuffer]

/-- Displace each entry `xs[j]` of a row by `curvature q j`. -/
def displace (xs : List Int) (q : Nat → Int) : List Int :=
  match xs with
  | [] => []
  | x :: xs => (x + curvature q 0) :: displace xs (fun i => q (i + 1))

@[simp] theorem curvature_shift (q : Nat → Int) (j : Nat) :
    curvature (fun i => q (i + 1)) j = curvature q (j + 1) := by
  dsimp [curvature]

@[simp] theorem curvature_zero (j : Nat) : curvature (fun _ => 0) j = 0 := by
  simp [curvature]

@[simp] theorem curvature_add (p q : Nat → Int) (j : Nat) :
    curvature (fun i => p i + q i) j = curvature p j + curvature q j := by
  dsimp [curvature]
  omega

@[simp] theorem displace_nil (q : Nat → Int) : displace [] q = [] := rfl

@[simp] theorem displace_cons (x : Int) (xs : List Int) (q : Nat → Int) :
    displace (x :: xs) q = (x + curvature q 0) :: displace xs (fun i => q (i + 1)) := rfl

@[simp] theorem displace_length (xs : List Int) (q : Nat → Int) :
    (displace xs q).length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons _ xs ih => simp [displace, ih]

@[simp] theorem displace_zero (xs : List Int) :
    displace xs (fun _ => 0) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [displace, ih]

theorem displace_displace (xs : List Int) (p q : Nat → Int) :
    displace (displace xs p) q = displace xs (fun i => p i + q i) := by
  induction xs generalizing p q with
  | nil => rfl
  | cons x xs ih =>
    simp [displace, ih, curvature_add, Int.add_assoc]

@[simp] theorem getElem_displace (xs : List Int) (q : Nat → Int) (j : Nat)
    (hj : j < (displace xs q).length) :
    (displace xs q)[j] = xs[j]'(by simpa using hj) + curvature q j := by
  induction xs generalizing q j with
  | nil => contradiction
  | cons x xs ih =>
    cases j with
    | zero => simp [displace]
    | succ j => simp [displace, ih (fun i => q (i + 1)) j]

theorem displace_withBuffer (buffer : Int) (xs : List Int) (q : Nat → Int) :
    displace (withBuffer buffer xs) q = withBuffer buffer (displace xs q) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [withBuffer, List.map_cons, displace_cons]
    rw [← withBuffer, ← withBuffer, ih]
    congr 1
    omega

theorem rowFloor_displace_iff (floor : Int) (xs : List Int) (q : Nat → Int) :
    RowFloor floor (displace xs q) ↔
      ∀ (j : Nat) (hj : j < xs.length), floor ≤ xs[j] + curvature q j := by
  rw [rowFloor_iff_getElem]
  constructor
  · intro h j hj
    have hj' : j < (displace xs q).length := by simpa using hj
    have := h j hj'
    simpa using this
  · intro h j hj
    have hj' : j < xs.length := by simpa using hj
    simpa using h j hj'

theorem rowFloor_displace_withBuffer_iff (floor buffer : Int) (xs : List Int) (q : Nat → Int) :
    RowFloor floor (displace (withBuffer buffer xs) q) ↔
      ∀ (j : Nat) (hj : j < xs.length), floor ≤ xs[j] + buffer + curvature q j := by
  rw [rowFloor_displace_iff]
  constructor
  · intro h j hj
    have hj' : j < (withBuffer buffer xs).length := by simpa using hj
    simpa using h j hj'
  · intro h j hj
    have hj' : j < xs.length := by simpa using hj
    simpa using h j hj'

theorem padded_zero (n : Nat) : Padded n (fun _ => 0) := by
  intro _ _
  rfl

theorem padded_add {n : Nat} {p q : Nat → Int} (hp : Padded n p) (hq : Padded n q) :
    Padded n (fun i => p i + q i) := by
  intro i hi
  simp [hp i hi, hq i hi]

theorem padded_impulse {n site : Nat} (s : Int) (lo : 2 ≤ site) (hi : site < n) :
    Padded n (impulse site s) := by
  intro i h
  unfold impulse
  have : i ≠ site := by omega
  simp [this]

theorem displace_impulse_head (a b c t : Int) (xs : List Int) :
    displace (a :: b :: c :: xs) (impulse 2 t) =
      (a + t) :: (b - 2 * t) :: (c + t) :: xs := by
  have h0 : curvature (impulse 2 t) 0 = t := by
    dsimp [curvature, impulse]
    omega
  have h1 : curvature (fun i => impulse 2 t (i + 1)) 0 = -2 * t := by
    dsimp [curvature, impulse]
    omega
  have h2 : curvature (fun i => impulse 2 t (i + 1 + 1)) 0 = t := by
    dsimp [curvature, impulse]
    omega
  have h3 : (fun i => impulse 2 t (i + 1 + 1 + 1)) = (fun _ => 0) := by
    funext i
    rfl
  simp only [displace, h0, h1, h2, h3, displace_zero]
  congr 2
  congr 1
  omega

theorem displace_impulse_cons (a : Int) (xs : List Int) (site : Nat) (t : Int)
    (lo : 2 ≤ site) :
    displace (a :: xs) (impulse (site + 1) t) =
      a :: displace xs (impulse site t) := by
  have h0 : curvature (impulse (site + 1) t) 0 = 0 := by
    dsimp [curvature, impulse]
    omega
  have hshift : (fun i => impulse (site + 1) t (i + 1)) = impulse site t := by
    funext i
    dsimp [impulse]
    by_cases h : i = site
    · subst h; simp
    · simp [h]
  simp [displace, h0, hshift]

theorem listUnitMove_displace_impulse (xs : List Int) {site : Nat} {s : Int}
    (lo : 2 ≤ site) (hi : site < xs.length) (unit : s = 1 ∨ s = -1) :
    ListUnitMove xs (displace xs (impulse site s)) := by
  induction xs generalizing site with
  | nil => simp at hi
  | cons a xs ih =>
    by_cases h2 : site = 2
    · subst h2
      rcases xs with _ | ⟨b, _ | ⟨c, rest⟩⟩
      · simp at hi
      · simp at hi
      · rw [displace_impulse_head]
        exact .head a b c s rest unit
    · obtain ⟨site', rfl⟩ : ∃ site', site = site' + 1 := ⟨site - 1, by omega⟩
      have lo' : 2 ≤ site' := by omega
      have hi' : site' < xs.length := by simpa using hi
      rw [displace_impulse_cons a xs site' s lo']
      exact .under a (ih lo' hi')

theorem ListUnitMove.exists_impulse {xs ys : List Int} (h : ListUnitMove xs ys) :
    ∃ site s, 2 ≤ site ∧ site < xs.length ∧ (s = 1 ∨ s = -1) ∧
      ys = displace xs (impulse site s) := by
  induction h with
  | head a b c s rest unit =>
    refine ⟨2, s, by omega, by simp, unit, ?_⟩
    exact (displace_impulse_head a b c s rest).symm
  | under a _ ih =>
    obtain ⟨site, s, lo, hi, unit, rfl⟩ := ih
    refine ⟨site + 1, s, by omega, by simp; omega, unit, ?_⟩
    exact (displace_impulse_cons a _ site s lo).symm

theorem Move.exists_impulse {xs ys : List Int} (h : Move xs ys) :
    ∃ site t, 2 ≤ site ∧ site < xs.length ∧
      ys = displace xs (impulse site t) := by
  induction h with
  | head a b c t rest =>
    refine ⟨2, t, by omega, by simp, ?_⟩
    exact (displace_impulse_head a b c t rest).symm
  | under a _ ih =>
    obtain ⟨site, t, lo, hi, rfl⟩ := ih
    refine ⟨site + 1, t, by omega, by simp; omega, ?_⟩
    exact (displace_impulse_cons a _ site t lo).symm

theorem Reachable.exists_padded {xs ys : List Int} (h : Reachable xs ys) :
    ∃ c : Nat → Int, Padded xs.length c ∧ ys = displace xs c := by
  induction h with
  | refl xs =>
    exact ⟨fun _ => 0, padded_zero xs.length, (displace_zero xs).symm⟩
  | @step xs ys zs hmove _ ih =>
    obtain ⟨site, t, lo, hi, rfl⟩ := hmove.exists_impulse
    obtain ⟨q, hq, rfl⟩ := ih
    have hp : Padded xs.length (impulse site t) := padded_impulse t lo hi
    have hq' : Padded xs.length q := by simpa using hq
    refine ⟨fun i => impulse site t i + q i, padded_add hp hq', ?_⟩
    exact displace_displace xs (impulse site t) q

theorem padded_displace_unique {xs : List Int} {p q : Nat → Int}
    (hp : Padded xs.length p) (hq : Padded xs.length q)
    (heq : displace xs p = displace xs q) : p = q := by
  apply padded_unique hp hq
  intro j hj
  have h1 := getElem_displace xs p j (by simpa using hj)
  have h2 := getElem_displace xs q j (by simpa using hj)
  have h12 : (displace xs p)[j]'(by simpa using hj) =
      (displace xs q)[j]'(by simpa using hj) := by simp [heq]
  omega

theorem exists_unique_padded_of_invariants {xs ys : List Int}
    (hl : xs.length = ys.length) (hs : xs.sum = ys.sum) (hm : moment xs = moment ys) :
    ∃ c : Nat → Int,
      (Padded xs.length c ∧ ys = displace xs c) ∧
      ∀ c' : Nat → Int, Padded xs.length c' → ys = displace xs c' → c' = c := by
  obtain ⟨c, hc, hys⟩ := ((reachable_iff xs ys).mpr ⟨hl, hs, hm⟩).exists_padded
  refine ⟨c, ⟨hc, hys⟩, ?_⟩
  intro c' hc' hys'
  exact padded_displace_unique hc' hc (hys'.symm.trans hys)

theorem CoeffPath.toListUnitPath
    {allowedCoeff : (Nat → Int) → Prop} {allowedList : List Int → Prop}
    (xs : List Int) {k : Nat} {p r : Nat → Int}
    (hpath : CoeffPath allowedCoeff xs.length k p r)
    (hallow : ∀ q, allowedCoeff q → allowedList (displace xs q)) :
    ListUnitPath allowedList k (displace xs p) (displace xs r) := by
  induction hpath with
  | @refl p h =>
    exact .refl (hallow p h)
  | @step p site s q k r h lo hi unit update _ ih =>
    have hq_eq : q = fun i => p i + impulse site s i := funext update
    have hdisp : displace xs q = displace (displace xs p) (impulse site s) := by
      rw [hq_eq, displace_displace]
    have hmove : ListUnitMove (displace xs p) (displace xs q) := by
      rw [hdisp]
      exact listUnitMove_displace_impulse (displace xs p) lo (by simpa using hi) unit
    exact .step (hallow p h) hmove ih

theorem CoeffPath.toListUnitPath_of_zero
    {allowedCoeff : (Nat → Int) → Prop} {allowedList : List Int → Prop}
    (xs ys : List Int) {k : Nat} {c : Nat → Int}
    (hpath : CoeffPath allowedCoeff xs.length k (fun _ => 0) c)
    (hys : ys = displace xs c)
    (hallow : ∀ q, allowedCoeff q → allowedList (displace xs q)) :
    ListUnitPath allowedList k xs ys := by
  have h := hpath.toListUnitPath xs hallow
  simpa [hys] using h

theorem CoeffPath.toListUnitPath_withBuffer
    {allowedCoeff : (Nat → Int) → Prop}
    (floor buffer : Int) (xs ys : List Int) {k : Nat} {c : Nat → Int}
    (hpath : CoeffPath allowedCoeff xs.length k (fun _ => 0) c)
    (hys : ys = displace xs c)
    (hfloor : ∀ q, allowedCoeff q →
      ∀ (j : Nat) (hj : j < xs.length), floor ≤ xs[j] + buffer + curvature q j) :
    ListUnitPath (RowFloor floor) k (withBuffer buffer xs) (withBuffer buffer ys) := by
  have hpath' : CoeffPath allowedCoeff (withBuffer buffer xs).length k (fun _ => 0) c := by
    simpa using hpath
  have hys' : withBuffer buffer ys = displace (withBuffer buffer xs) c := by
    rw [hys, displace_withBuffer]
  refine hpath'.toListUnitPath_of_zero (withBuffer buffer xs) (withBuffer buffer ys) hys' ?_
  intro q hq
  exact (rowFloor_displace_withBuffer_iff floor buffer xs q).mpr (hfloor q hq)

private theorem ListUnitPath.toCoeffPath_aux {allowed : List Int → Prop} (xs : List Int)
    {k : Nat} {ys zs : List Int} (hpath : ListUnitPath allowed k ys zs)
    (p : Nat → Int) (hp : Padded xs.length p) (hys : ys = displace xs p) :
    ∃ r : Nat → Int,
      Padded xs.length r ∧
      zs = displace xs r ∧
      CoeffPath (fun q => allowed (displace xs q)) xs.length k p r := by
  induction hpath generalizing p with
  | @refl ys h =>
    refine ⟨p, hp, hys, .refl ?_⟩
    simpa [← hys] using h
  | @step ys ws k zs h move _ ih =>
    obtain ⟨site, s, lo, hi, unit, hws⟩ := move.exists_impulse
    have hi' : site < xs.length := by
      have : ys.length = xs.length := by simp [hys]
      omega
    let q : Nat → Int := fun i => p i + impulse site s i
    have hq_pad : Padded xs.length q := padded_add hp (padded_impulse s lo hi')
    have hws' : ws = displace xs q := by
      rw [hws, hys, displace_displace]
    obtain ⟨r, hr_pad, hzs, htail⟩ := ih q hq_pad hws'
    refine ⟨r, hr_pad, hzs, .step ?_ lo hi' unit (fun _ => rfl) htail⟩
    simpa [← hys] using h

theorem ListUnitPath.toCoeffPath {allowed : List Int → Prop}
    {k : Nat} {xs ys : List Int} (hpath : ListUnitPath allowed k xs ys) :
    ∃ c : Nat → Int,
      Padded xs.length c ∧
      ys = displace xs c ∧
      CoeffPath (fun q => allowed (displace xs q)) xs.length k (fun _ => 0) c :=
  hpath.toCoeffPath_aux xs (fun _ => 0) (padded_zero xs.length) (displace_zero xs).symm

theorem ListUnitPath.lowerBound {allowed : List Int → Prop}
    {k : Nat} {xs ys : List Int} (hpath : ListUnitPath allowed k xs ys)
    {c : Nat → Int} (hc : Padded xs.length c) (hys : ys = displace xs c) :
    mass c xs.length ≤ k := by
  obtain ⟨c', hc', hys', hpath'⟩ := hpath.toCoeffPath
  have huniq : c = c' := padded_displace_unique hc hc' (hys.symm.trans hys')
  simpa [huniq] using hpath'.lowerBound

end LeanProofs.TripleMoves
