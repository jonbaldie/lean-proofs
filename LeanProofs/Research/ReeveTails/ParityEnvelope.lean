import LeanProofs.Research.GaussianMidpoint.Geometry
import LeanProofs.Research.GaussianMidpoint.Mass
import LeanProofs.Research.GaussianMidpoint.Supremum

namespace ReeveTails.Planar

open GaussianMidpoint (dyadic dyadic_add dyadic_antitone dyadic_pos geometric_mass_bound)

namespace ParityEnvelope

abbrev Point := List Int
abbrev Row := List Point

def coord (p : Point) (i : Nat) : Int := p.getD i 0

def rowCoord (r : Row) (i : Nat) : Int := (r.map (fun p => coord p i)).sum

structure Fiber (d m : Nat) (z : Point) (r : Row) : Prop where
  length_eq : r.length = m
  width : ∀ p ∈ r, p.length = d
  target : ∀ i, rowCoord r i = coord z i

def rowEnergy (E : Point → Nat) (r : Row) : Nat := (r.map E).sum

def partialMass (E : Point → Nat) (rows : List Row) : Rat :=
  (rows.map (fun r => dyadic (rowEnergy E r))).sum

def pointMidpoint (p q : Point) : Point := p.zipWith (fun a b => (a + b) / 2) q

def halfDifference (p q : Point) : Point := p.zipWith (fun a b => (a - b) / 2) q

def pointParity (p : Point) : List Bool := p.map (fun a => a % 2 == 1)

def StrongConvex (d : Nat) (E : Point → Nat) : Prop :=
  ∀ p q, p.length = d → q.length = d → pointParity p = pointParity q →
    2 * E (pointMidpoint p q) + 2 * ((halfDifference p q).map Int.natAbs).sum ≤ E p + E q

private def rowMidpoint (r s : Row) : Row := r.zipWith pointMidpoint s

private def rowHalfDifference (r s : Row) : Row := r.zipWith halfDifference s

private def rowSize (r : Row) : Nat := (r.flatten.map Int.natAbs).sum

private def parityKey (r : Row) : List Bool := pointParity r.flatten

private theorem parity_eq {a b : Int} (h : (a % 2 == 1) = (b % 2 == 1)) :
    a % 2 = b % 2 := by
  have he : (a % 2 == 1) = true ↔ (b % 2 == 1) = true := by rw [h]
  simp only [beq_iff_eq] at he
  omega

private theorem midpoint_coord {p q : Point} (h : pointParity p = pointParity q) (i : Nat) :
    2 * coord (pointMidpoint p q) i = coord p i + coord q i := by
  induction p generalizing q i with
  | nil =>
    cases q with
    | nil => simp [pointMidpoint, coord]
    | cons b bs => simp [pointParity] at h
  | cons a as ih =>
    cases q with
    | nil => simp [pointParity] at h
    | cons b bs =>
      obtain ⟨hh, ht⟩ := List.cons.inj h
      cases i with
      | zero =>
        have := parity_eq hh
        change 2 * ((a + b) / 2) = a + b
        omega
      | succ i => exact ih ht i

private theorem halfDifference_injective {p q a : Point}
    (hp : pointParity p = pointParity a) (hq : pointParity q = pointParity a)
    (h : halfDifference p a = halfDifference q a) : p = q := by
  induction a generalizing p q with
  | nil =>
    cases p <;> cases q <;> simp_all [pointParity]
  | cons b bs ih =>
    cases p with
    | nil => simp [pointParity] at hp
    | cons x xs =>
      cases q with
      | nil => simp [pointParity] at hq
      | cons y ys =>
        obtain ⟨hxp, hxs⟩ := List.cons.inj hp
        obtain ⟨hyp, hys⟩ := List.cons.inj hq
        obtain ⟨hh, ht⟩ := List.cons.inj h
        have hx := parity_eq hxp
        have hy := parity_eq hyp
        change (x - b) / 2 = (y - b) / 2 at hh
        exact List.cons.injEq .. |>.mpr ⟨by omega, ih hxs hys ht⟩

private theorem parityKey_cons {p q : Point} {r s : Row} (hlen : p.length = q.length)
    (h : parityKey (p :: r) = parityKey (q :: s)) :
    pointParity p = pointParity q ∧ parityKey r = parityKey s := by
  apply List.append_inj _ (by simpa [pointParity] using hlen)
  simpa only [parityKey, pointParity, List.flatten_cons, List.map_append] using h

private theorem parityKey_length (r : Row) (d : Nat) (hw : ∀ p ∈ r, p.length = d) :
    (parityKey r).length = d * r.length := by
  induction r with
  | nil => simp [parityKey, pointParity]
  | cons p r ih =>
    have h := hw p (by simp)
    have ht := ih (fun q hq => hw q (by simp [hq]))
    simpa [parityKey, pointParity, h, Nat.mul_succ, Nat.add_comm] using
      congrArg (d + ·) ht

private theorem midpoint_row {d : Nat} {r s : Row}
    (hr : ∀ p ∈ r, p.length = d) (hs : ∀ p ∈ s, p.length = d)
    (hl : r.length = s.length) (h : parityKey r = parityKey s) (i : Nat) :
    2 * rowCoord (rowMidpoint r s) i = rowCoord r i + rowCoord s i := by
  induction r generalizing s with
  | nil => cases s <;> simp_all [rowMidpoint, rowCoord]
  | cons p r ih =>
    cases s with
    | nil => simp at hl
    | cons q s =>
      obtain ⟨hpq, hrs⟩ := parityKey_cons ((hr p (by simp)).trans (hs q (by simp)).symm) h
      have ht := ih (fun a ha => hr a (by simp [ha])) (fun a ha => hs a (by simp [ha]))
        (by simpa using hl) hrs
      have hp := midpoint_coord hpq i
      simp only [rowMidpoint, rowCoord, List.zipWith_cons_cons, List.map_cons, List.sum_cons] at ht ⊢
      omega

private theorem zip_width (f : Point → Point → Point)
    (hf : ∀ p q, p.length = d → q.length = d → (f p q).length = d)
    {r s : Row} (hr : ∀ p ∈ r, p.length = d) (hs : ∀ q ∈ s, q.length = d) :
    ∀ a ∈ r.zipWith f s, a.length = d := by
  induction r generalizing s with
  | nil => simp
  | cons p r ih =>
    cases s with
    | nil => simp
    | cons q s =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf p q (hr p (by simp)) (hs q (by simp))
      · exact ih (fun x hx => hr x (by simp [hx])) (fun x hx => hs x (by simp [hx])) a ha

private theorem midpoint_fiber {d m z r s} (hr : Fiber d m z r) (hs : Fiber d m z s)
    (h : parityKey r = parityKey s) : Fiber d m z (rowMidpoint r s) := by
  refine ⟨by simp [rowMidpoint, hr.length_eq, hs.length_eq], ?_, ?_⟩
  · apply zip_width pointMidpoint _ hr.width hs.width
    intro p q hp hq
    simp [pointMidpoint, hp, hq]
  · intro i
    have ht := midpoint_row hr.width hs.width (hr.length_eq.trans hs.length_eq.symm) h i
    rw [hr.target, hs.target] at ht
    omega

private theorem row_convex {d E} (hE : StrongConvex d E) {r s : Row}
    (hr : ∀ p ∈ r, p.length = d) (hs : ∀ p ∈ s, p.length = d)
    (hl : r.length = s.length) (h : parityKey r = parityKey s) :
    2 * rowEnergy E (rowMidpoint r s) + 2 * rowSize (rowHalfDifference r s) ≤
      rowEnergy E r + rowEnergy E s := by
  induction r generalizing s with
  | nil => cases s <;> simp_all [rowMidpoint, rowHalfDifference, rowEnergy, rowSize]
  | cons p r ih =>
    cases s with
    | nil => simp at hl
    | cons q s =>
      have hp := hr p (by simp)
      have hq := hs q (by simp)
      obtain ⟨hpq, hrs⟩ := parityKey_cons (hp.trans hq.symm) h
      have point := hE p q hp hq hpq
      have tail := ih (fun a ha => hr a (by simp [ha])) (fun a ha => hs a (by simp [ha]))
        (by simpa using hl) hrs
      simp only [rowMidpoint, rowHalfDifference, rowEnergy, rowSize, List.zipWith_cons_cons,
        List.flatten_cons, List.map_append, List.sum_append_nat, List.map_cons, List.sum_cons]
        at tail ⊢
      omega

private theorem rowHalfDifference_injective {d : Nat} {r s a : Row}
    (hr : ∀ p ∈ r, p.length = d) (hs : ∀ p ∈ s, p.length = d)
    (ha : ∀ p ∈ a, p.length = d) (hrl : r.length = a.length) (hsl : s.length = a.length)
    (hp : parityKey r = parityKey a) (hq : parityKey s = parityKey a)
    (h : rowHalfDifference r a = rowHalfDifference s a) : r = s := by
  induction a generalizing r s with
  | nil => simp_all
  | cons b a ih =>
    cases r with
    | nil => simp at hrl
    | cons p r =>
      cases s with
      | nil => simp at hsl
      | cons q s =>
        have hb := ha b (by simp)
        obtain ⟨hpb, hra⟩ := parityKey_cons ((hr p (by simp)).trans hb.symm) hp
        obtain ⟨hqb, hsa⟩ := parityKey_cons ((hs q (by simp)).trans hb.symm) hq
        obtain ⟨hh, ht⟩ := List.cons.inj h
        have he := halfDifference_injective hpb hqb hh
        have he' := ih (fun x hx => hr x (by simp [hx])) (fun x hx => hs x (by simp [hx]))
          (fun x hx => ha x (by simp [hx])) (by simpa using hrl) (by simpa using hsl) hra hsa ht
        exact List.cons.injEq .. |>.mpr ⟨he, he'⟩

private theorem sum_majorant {xs : List α} {f g : α → Rat} {c : Rat}
    (h : ∀ x ∈ xs, f x ≤ c * g x) :
    (xs.map f).sum ≤ c * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, Rat.mul_add]
    grind

private theorem class_mass_bound {d m E z M} (hE : StrongConvex d E)
    (hmin : ∀ r, Fiber d m z r → M ≤ rowEnergy E r)
    {rows : List Row} (hd : rows.Nodup) (hf : ∀ r ∈ rows, Fiber d m z r)
    {key : List Bool} (hk : ∀ r ∈ rows, parityKey r = key) :
    partialMass E rows ≤ (4 : Rat)^(d*m) * dyadic M := by
  by_cases he : rows = []
  · subst rows
    change 0 ≤ _
    exact Rat.mul_nonneg (Rat.pow_nonneg (by decide)) (Rat.le_of_lt (dyadic_pos M))
  have hm' : rows.map (rowEnergy E) ≠ [] := fun h => he (List.map_eq_nil_iff.mp h)
  obtain ⟨a, ha, hcost⟩ := List.mem_map.mp (List.min_mem hm')
  have hleast (r) (hr : r ∈ rows) : rowEnergy E a ≤ rowEnergy E r := by
    rw [hcost]
    exact List.min_le_of_mem (List.mem_map_of_mem hr)
  have hfa := hf a ha
  have hsame (r) (hr : r ∈ rows) : parityKey r = parityKey a := (hk r hr).trans (hk a ha).symm
  let diff := fun r => rowHalfDifference r a
  have hdiff : (rows.map diff).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact hd.imp_of_mem (fun {r s} hr hs hne h =>
      hne (rowHalfDifference_injective (hf r hr).width (hf s hs).width hfa.width
        ((hf r hr).length_eq.trans hfa.length_eq.symm)
        ((hf s hs).length_eq.trans hfa.length_eq.symm) (hsame r hr) (hsame s hs) h))
  have hbound := geometric_mass_bound (rows.map diff) m d hdiff
    (by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      simp [diff, rowHalfDifference, (hf r hr).length_eq, hfa.length_eq])
    (by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      apply zip_width halfDifference _ (hf r hr).width hfa.width
      intro p q hp hq
      simp [halfDifference, hp, hq])
  -- The anchor minimizes energy in this class. The midpoint only needs to lie in the full fiber.
  have hmajor := sum_majorant (xs := rows) (f := fun r => dyadic (rowEnergy E r))
      (g := fun r => dyadic (rowSize (diff r))) (c := dyadic M) (by
    intro r hr
    rw [← dyadic_add]
    apply dyadic_antitone
    have hfr := hf r hr
    have hmid := midpoint_fiber hfr hfa (hsame r hr)
    have hbase := hmin _ hmid
    have hstrong := row_convex hE hfr.width hfa.width (hfr.length_eq.trans hfa.length_eq.symm)
      (hsame r hr)
    have hanchor := hleast r hr
    change M + rowSize (rowHalfDifference r a) ≤ rowEnergy E r
    omega)
  apply Rat.le_trans hmajor
  rw [Rat.mul_comm ((4 : Rat) ^ (d*m)) (dyadic M)]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (dyadic_pos M))
  simpa only [rowSize, List.map_map, Function.comp_def] using hbound

private theorem sum_by_head (xs : List α) (f : α → Rat) (key : α → List Bool) :
    (xs.map f).sum = ((xs.filter (fun x => (key x).headD false)).map f).sum +
      ((xs.filter (fun x => !(key x).headD false)).map f).sum := by
  have hp := (List.filter_append_perm (fun x => (key x).headD false) xs).map f
  have he := hp.foldr_eq' (f := (· + ·)) (by intros; grind) (0 : Rat)
  simpa only [← List.sum_eq_foldr, List.map_append, List.sum_append] using he.symm

private theorem parity_sum_bound (n : Nat) {α : Type} (xs : List α) (f : α → Rat)
    (key : α → List Bool) (c : Rat) (hlen : ∀ x ∈ xs, (key x).length = n)
    (hclass : ∀ k, ((xs.filter (fun x => key x == k)).map f).sum ≤ c) :
    (xs.map f).sum ≤ (2 : Rat)^n * c := by
  induction n generalizing xs key with
  | zero =>
    have he : xs.filter (fun x => key x == []) = xs := List.filter_eq_self.mpr (by
      intro x hx
      simp [List.eq_nil_of_length_eq_zero (hlen x hx)])
    simpa only [he, Rat.pow_zero, Rat.one_mul] using hclass []
  | succ n ih =>
    let branch (b : Bool) := xs.filter (fun x => (key x).headD false == b)
    have hb (b : Bool) : ((branch b).map f).sum ≤ (2 : Rat)^n * c := by
      apply ih (branch b) (fun x => (key x).tail)
      · intro x hx
        rw [List.length_tail, hlen x (List.mem_filter.mp hx).1]
        omega
      · intro k
        have he : (branch b).filter (fun x => (key x).tail == k) =
            xs.filter (fun x => key x == b :: k) := by
          dsimp only [branch]
          rw [List.filter_filter]
          apply List.filter_congr
          intro x hx
          have hl := hlen x hx
          cases h : key x with
          | nil => simp [h] at hl
          | cons a t => simp [Bool.and_comm]
        rw [he]
        exact hclass (b :: k)
    have he : (xs.map f).sum = ((branch true).map f).sum + ((branch false).map f).sum := by
      simpa [branch] using sum_by_head xs f key
    rw [he, Rat.pow_succ]
    have ht := hb true
    have hf := hb false
    grind

private theorem eight_pow (n : Nat) : (2 : Rat)^n * (4 : Rat)^n = (8 : Rat)^n := by
  rw [← Lean.Grind.CommSemiring.mul_pow]
  exact congrArg (fun a : Rat => a^n) (Rat.natCast_mul 2 4).symm

/-- The actual dyadic mass of any finite set of labeled rows in a fiber. -/
theorem finite_mass_bound {d m E z M} (hE : StrongConvex d E)
    (hmin : ∀ r, Fiber d m z r → M ≤ rowEnergy E r)
    {rows : List Row} (hd : rows.Nodup) (hf : ∀ r ∈ rows, Fiber d m z r) :
    partialMass E rows ≤ (8 : Rat)^(d*m) * dyadic M := by
  have h := parity_sum_bound (d*m) rows (fun r => dyadic (rowEnergy E r)) parityKey
    ((4 : Rat)^(d*m) * dyadic M)
    (fun r hr => by rw [parityKey_length r d (hf r hr).width, (hf r hr).length_eq])
    (fun k => class_mass_bound hE hmin (hd.filter _) (fun r hr => hf r (List.mem_filter.mp hr).1)
      (fun r hr => beq_iff_eq.mp (List.mem_filter.mp hr).2))
  simpa only [partialMass, ← Rat.mul_assoc, eight_pow] using h

/-- Every nonempty fiber attains its minimum, since its energies are natural numbers. -/
theorem minimum_exists {d m E z r} (hr : Fiber d m z r) :
    ∃ a, Fiber d m z a ∧ ∀ s, Fiber d m z s → rowEnergy E a ≤ rowEnergy E s := by
  suffices h : ∀ n, ∀ r, rowEnergy E r = n → Fiber d m z r →
      ∃ a, Fiber d m z a ∧ ∀ s, Fiber d m z s → rowEnergy E a ≤ rowEnergy E s by
    exact h _ r rfl hr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r he hr
    by_cases hl : ∃ s, Fiber d m z s ∧ rowEnergy E s < rowEnergy E r
    · obtain ⟨s, hs, hlt⟩ := hl
      exact ih _ (he ▸ hlt) s rfl hs
    · exact ⟨r, hr, fun s hs => Nat.le_of_not_lt (fun lt => hl ⟨s, hs, lt⟩)⟩

end ParityEnvelope

/-- The quantitative midpoint inequality on the planar integer lattice. -/
def ParityStrongConvex (E : Int × Int → Nat) : Prop :=
  ∀ p q : Int × Int, p.1 % 2 = q.1 % 2 → p.2 % 2 = q.2 % 2 →
    2 * E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) +
      2 * (((p.1 - q.1) / 2).natAbs + ((p.2 - q.2) / 2).natAbs) ≤ E p + E q

def parityFiber (m : Nat) (z : Int × Int) (r : List (Int × Int)) : Prop :=
  r.length = m ∧ (r.map Prod.fst).sum = z.1 ∧ (r.map Prod.snd).sum = z.2

def parityRowEnergy (E : Int × Int → Nat) (r : List (Int × Int)) : Nat := (r.map E).sum

def parityPartialMass (E : Int × Int → Nat) (rows : List (List (Int × Int))) : Rat :=
  (rows.map (fun r => dyadic (parityRowEnergy E r))).sum

private def encodePoint (p : Int × Int) : ParityEnvelope.Point := [p.1, p.2]

private def decodePoint (p : ParityEnvelope.Point) : Int × Int :=
  (ParityEnvelope.coord p 0, ParityEnvelope.coord p 1)

private theorem decode_encode (p : Int × Int) : decodePoint (encodePoint p) = p := by
  cases p
  rfl

private theorem encode_decode (p : ParityEnvelope.Point) (hp : p.length = 2) :
    encodePoint (decodePoint p) = p := by
  rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩
  · simp at hp
  · simp at hp
  · have h : p = [] := by simpa using hp
    subst p
    rfl

private theorem encode_rowEnergy (E : Int × Int → Nat) (r : List (Int × Int)) :
    ParityEnvelope.rowEnergy (fun p => E (decodePoint p)) (r.map encodePoint) =
      parityRowEnergy E r := by
  simp [ParityEnvelope.rowEnergy, parityRowEnergy, List.map_map, Function.comp_def, decode_encode]

private theorem strongConvex_encode {E : Int × Int → Nat} (hE : ParityStrongConvex E) :
    ParityEnvelope.StrongConvex 2 (E ∘ decodePoint) := by
  intro p q hp hq hparity
  let x := decodePoint p
  let y := decodePoint q
  have hpx : encodePoint x = p := encode_decode p hp
  have hqy : encodePoint y = q := encode_decode q hq
  rw [← hpx, ← hqy] at hparity ⊢
  have hpar : (x.1 % 2 == 1) = (y.1 % 2 == 1) ∧ (x.2 % 2 == 1) = (y.2 % 2 == 1) := by
    simpa [encodePoint, ParityEnvelope.pointParity] using hparity
  have h := hE x y (ParityEnvelope.parity_eq hpar.1) (ParityEnvelope.parity_eq hpar.2)
  simpa [encodePoint, decodePoint, ParityEnvelope.coord, ParityEnvelope.pointMidpoint,
    ParityEnvelope.halfDifference, Function.comp_def] using h

private theorem encode_fiber {m z r} (hr : parityFiber m z r) :
    ParityEnvelope.Fiber 2 m (encodePoint z) (r.map encodePoint) := by
  refine ⟨by simpa using hr.1, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    rfl
  · intro i
    match i with
    | 0 => simpa [ParityEnvelope.rowCoord, ParityEnvelope.coord, encodePoint, List.map_map, Function.comp_def]
        using hr.2.1
    | 1 => simpa [ParityEnvelope.rowCoord, ParityEnvelope.coord, encodePoint, List.map_map, Function.comp_def]
        using hr.2.2
    | _+2 =>
      simp only [ParityEnvelope.rowCoord, ParityEnvelope.coord, encodePoint, List.map_map,
        Function.comp_def, List.getD_cons_succ, List.getD_nil]
      change (r.map (Function.const _ (0 : Int))).sum = 0
      simp [List.map_const, List.sum_replicate_int]

private theorem decode_fiber {m z r} (hr : ParityEnvelope.Fiber 2 m (encodePoint z) r) :
    parityFiber m z (r.map decodePoint) := by
  refine ⟨by simpa using hr.length_eq, ?_, ?_⟩
  · simpa [ParityEnvelope.rowCoord, ParityEnvelope.coord, encodePoint, decodePoint, List.map_map,
      Function.comp_def] using hr.target 0
  · simpa [ParityEnvelope.rowCoord, ParityEnvelope.coord, encodePoint, decodePoint, List.map_map,
      Function.comp_def] using hr.target 1

private theorem encode_rows_nodup {rows : List (List (Int × Int))} (hd : rows.Nodup) :
    (rows.map (List.map encodePoint)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  apply hd.imp
  intro r s hne he
  have h := congrArg (List.map decodePoint) he
  exact hne (by simpa [List.map_map, Function.comp_def, decode_encode] using h)

/-- Every finite planar fiber mass is at most the stated multiple of the largest row weight. -/
theorem parity_finite_mass_bound {m z E M} (hE : ParityStrongConvex E)
    (hmin : ∀ r, parityFiber m z r → M ≤ parityRowEnergy E r)
    {rows : List (List (Int × Int))} (hd : rows.Nodup)
    (hf : ∀ r ∈ rows, parityFiber m z r) :
    parityPartialMass E rows ≤ (8 : Rat)^(2*m) * dyadic M := by
  have h := ParityEnvelope.finite_mass_bound (strongConvex_encode hE)
    (z := encodePoint z) (M := M)
    (fun r hr => by
      have hb := hmin _ (decode_fiber hr)
      simpa [ParityEnvelope.rowEnergy, parityRowEnergy, List.map_map, Function.comp_def] using hb)
    (encode_rows_nodup hd)
    (by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact encode_fiber (hf r hr))
  simpa [ParityEnvelope.partialMass, parityPartialMass, List.map_map, Function.comp_def,
    encode_rowEnergy] using h

/-- Every target has an attaining row when the row length is positive. -/
theorem parity_minimum_exists {m : Nat} (hm : 0 < m) (z : Int × Int) (E : Int × Int → Nat) :
    ∃ a, parityFiber m z a ∧ ∀ r, parityFiber m z r →
      parityRowEnergy E a ≤ parityRowEnergy E r := by
  let r := z :: List.replicate (m-1) (0, 0)
  have hr : parityFiber m z r := by
    have hl : m - 1 + 1 = m := by omega
    simp [r, parityFiber, hl, List.sum_replicate_int]
  obtain ⟨a, ha, hmin⟩ := ParityEnvelope.minimum_exists (E := fun p => E (decodePoint p)) (encode_fiber hr)
  refine ⟨a.map decodePoint, decode_fiber ha, ?_⟩
  intro s hs
  have h := hmin _ (encode_fiber hs)
  rw [encode_rowEnergy] at h
  simpa [parityRowEnergy, ParityEnvelope.rowEnergy, List.map_map, Function.comp_def] using h

/-- The list contributes a genuine product of the one-site weights for each ordered row. -/
theorem parity_tuple_weight (E : Int × Int → Nat) (r : List (Int × Int)) :
    (r.map (fun p => dyadic (E p))).prod = dyadic (parityRowEnergy E r) := by
  induction r with
  | nil => simp [parityRowEnergy, GaussianMidpoint.dyadic]
  | cons p r ih =>
    change dyadic (E p) * (r.map (fun p => dyadic (E p))).prod =
      dyadic (E p + parityRowEnergy E r)
    rw [ih, dyadic_add]

def ParityFiniteMass (m : Nat) (z : Int × Int) (E : Int × Int → Nat) (q : Rat) : Prop :=
  ∃ rows : List (List (Int × Int)), rows.Nodup ∧
    (∀ r ∈ rows, parityFiber m z r) ∧ parityPartialMass E rows = q

theorem parity_singleton_mass {m z E r} (hr : parityFiber m z r) :
    ParityFiniteMass m z E (dyadic (parityRowEnergy E r)) := by
  exact ⟨[r], by simp, by simpa using hr, by simp [parityPartialMass, Rat.add_zero]⟩

theorem parity_partialMass_nonneg (E : Int × Int → Nat) (rows : List (List (Int × Int))) :
    0 ≤ parityPartialMass E rows := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons r rows ih =>
    change 0 ≤ dyadic (parityRowEnergy E r) + parityPartialMass E rows
    have h := dyadic_pos (parityRowEnergy E r)
    grind

open Lean.Grind Std GaussianMidpoint in
private theorem parity_mass_upper_bound {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {ι : Rat → R} (e : MassEmbedding ι)
    {m z E M} {P : R} (hP : IsMassSup ι (ParityFiniteMass m z E) P)
    (hE : ParityStrongConvex E) (hmin : ∀ r, parityFiber m z r → M ≤ parityRowEnergy E r) :
    P ≤ ι ((8 : Rat)^(2*m) * dyadic M) := by
  apply hP.least
  rintro _ ⟨rows, hd, hf, rfl⟩
  exact e.le (parity_finite_mass_bound hE hmin hd hf)

open Lean.Grind Std GaussianMidpoint in
/-- An attaining row gives a lower bound on the total mass. All finite subsums give the upper bound. -/
theorem parity_mass_bounds {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {ι : Rat → R} (e : MassEmbedding ι)
    {m z E M a} {P : R} (hP : IsMassSup ι (ParityFiniteMass m z E) P)
    (hE : ParityStrongConvex E) (ha : parityFiber m z a) (haM : parityRowEnergy E a = M)
    (hmin : ∀ r, parityFiber m z r → M ≤ parityRowEnergy E r) :
    ι (dyadic M) ≤ P ∧ P ≤ ι ((8 : Rat)^(2*m) * dyadic M) := by
  constructor
  · rw [← haM]
    exact hP.upper _ (parity_singleton_mass ha)
  · exact parity_mass_upper_bound e hP hE hmin

private theorem dyadic_product_bound {C : Rat} (hC : 0 ≤ C) {Mx My Mz K : Nat}
    (ht : 2 * Mz ≤ Mx + My + K) :
    dyadic K * ((C * dyadic Mx) * (C * dyadic My)) ≤ C^2 * (dyadic Mz * dyadic Mz) := by
  have hdyad : dyadic K * (dyadic Mx * dyadic My) ≤ dyadic Mz * dyadic Mz := by
    rw [← dyadic_add, ← dyadic_add, ← dyadic_add]
    exact dyadic_antitone (by omega)
  rw [show dyadic K * ((C * dyadic Mx) * (C * dyadic My)) =
      C^2 * (dyadic K * (dyadic Mx * dyadic My)) by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    grind only [Rat.mul_assoc, Rat.mul_comm]]
  exact Rat.mul_le_mul_of_nonneg_left hdyad (Rat.pow_nonneg hC)

/-- The tropical midpoint inequality bounds the endpoint product up to a constant.
The right side uses the mass of one attaining midpoint row, counted twice. -/
theorem parity_finite_midpoint_bound {m E x y z a Mx My Mz K L U}
    (hE : ParityStrongConvex E)
    (hx : ∀ r, parityFiber m x r → Mx ≤ parityRowEnergy E r)
    (hy : ∀ r, parityFiber m y r → My ≤ parityRowEnergy E r)
    (ha : parityFiber m z a) (haM : parityRowEnergy E a = Mz)
    (hL : ParityFiniteMass m x E L) (hU : ParityFiniteMass m y E U)
    (ht : 2 * Mz ≤ Mx + My + K) :
    ∃ Q, ParityFiniteMass m z E Q ∧
      dyadic K * (L * U) ≤ ((8 : Rat)^(2*m))^2 * (Q * Q) := by
  let C := (8 : Rat)^(2*m)
  have hC : 0 ≤ C := Rat.pow_nonneg (by decide)
  have hMx := Rat.le_of_lt (dyadic_pos Mx)
  have hK := Rat.le_of_lt (dyadic_pos K)
  obtain ⟨ls, lnd, lf, rfl⟩ := hL
  obtain ⟨rs, rnd, rf, rfl⟩ := hU
  have hl := parity_finite_mass_bound hE hx lnd lf
  have hr := parity_finite_mass_bound hE hy rnd rf
  have hb := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right hl (parity_partialMass_nonneg E rs))
    (Rat.mul_le_mul_of_nonneg_left hr (Rat.mul_nonneg hC hMx))
  exact ⟨dyadic Mz, haM ▸ parity_singleton_mass ha,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hb hK) (dyadic_product_bound hC ht)⟩

open Lean.Grind Std GaussianMidpoint in
/-- The same comparison for the three total masses. -/
theorem parity_mass_midpoint_bound {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {ι : Rat → R} (e : MassEmbedding ι)
    {m E x y z a Mx My Mz K} {L U Q : R}
    (hL : IsMassSup ι (ParityFiniteMass m x E) L)
    (hU : IsMassSup ι (ParityFiniteMass m y E) U)
    (hQ : IsMassSup ι (ParityFiniteMass m z E) Q)
    (hE : ParityStrongConvex E)
    (hx : ∀ r, parityFiber m x r → Mx ≤ parityRowEnergy E r)
    (hy : ∀ r, parityFiber m y r → My ≤ parityRowEnergy E r)
    (ha : parityFiber m z a) (haM : parityRowEnergy E a = Mz)
    (ht : 2 * Mz ≤ Mx + My + K) :
    ι (dyadic K) * (L * U) ≤ ι (((8 : Rat)^(2*m))^2) * (Q * Q) := by
  let C := (8 : Rat)^(2*m)
  have hC : 0 ≤ C := Rat.pow_nonneg (by decide)
  have nonneg {q : Rat} (hq : 0 ≤ q) : 0 ≤ ι q := by
    simpa only [e.zero] using e.le hq
  have hU0 : 0 ≤ U := by
    simpa only [e.zero] using hU.upper 0 ⟨[], by simp, by simp, rfl⟩
  have hX0 := nonneg (Rat.mul_nonneg hC (Rat.le_of_lt (dyadic_pos Mx)))
  have hK0 := nonneg (Rat.le_of_lt (dyadic_pos K))
  have hZ0 := nonneg (Rat.le_of_lt (dyadic_pos Mz))
  have hC0 := nonneg (Rat.pow_nonneg (n := 2) hC)
  have hZ := hQ.upper _ (haM ▸ parity_singleton_mass ha)
  have hEnd := le_trans
    (OrderedRing.mul_le_mul_of_nonneg_right (parity_mass_upper_bound e hL hE hx) hU0)
    (OrderedRing.mul_le_mul_of_nonneg_left (parity_mass_upper_bound e hU hE hy) hX0)
  have hMid := le_trans (OrderedRing.mul_le_mul_of_nonneg_right hZ hZ0)
    (OrderedRing.mul_le_mul_of_nonneg_left hZ (le_trans hZ0 hZ))
  have hRat := e.le (dyadic_product_bound hC ht)
  simp only [e.mul] at hRat hEnd
  exact le_trans (OrderedRing.mul_le_mul_of_nonneg_left hEnd hK0)
    (le_trans hRat (OrderedRing.mul_le_mul_of_nonneg_left hMid hC0))

def parityQuadratic (p : Int × Int) : Nat :=
  GaussianMidpoint.square p.1 + GaussianMidpoint.square p.2

private theorem square_midpoint_gain (x y : Int) (h : x % 2 = y % 2) :
    2 * GaussianMidpoint.square ((x+y)/2) + 2 * ((x-y)/2).natAbs ≤
      GaussianMidpoint.square x + GaussianMidpoint.square y := by
  let u := (x+y)/2
  let v := (x-y)/2
  have hx : x = u+v := by dsimp [u, v]; omega
  have hy : y = u-v := by dsimp [u, v]; omega
  have squareCast (t : Int) : (GaussianMidpoint.square t : Int) = t*t := Int.natAbs_mul_self
  have he : 2 * GaussianMidpoint.square u + 2 * GaussianMidpoint.square v =
      GaussianMidpoint.square x + GaussianMidpoint.square y := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add, Int.natCast_mul, squareCast]
    rw [hx, hy]
    grind
  have hv : v.natAbs ≤ GaussianMidpoint.square v := Nat.le_mul_self _
  change 2 * GaussianMidpoint.square u + 2 * v.natAbs ≤ _
  omega

/-- Two unit weights in the finite rational convex inequality supply the midpoint term. -/
theorem parity_strong_convex_of_quadratic_add {V : Int × Int → Nat}
    (hV : ∀ (ws : List (Nat × (Int × Int))) (D : Nat) (p : Int × Int),
      (ws.map Prod.fst).sum = D →
      (ws.map (fun w => (w.1 : Int) * w.2.1)).sum = (D : Int) * p.1 →
      (ws.map (fun w => (w.1 : Int) * w.2.2)).sum = (D : Int) * p.2 →
      D * V p ≤ (ws.map (fun w => w.1 * V w.2)).sum) :
    ParityStrongConvex (fun p => parityQuadratic p + V p) := by
  intro p q h₁ h₂
  let mid := ((p.1+q.1)/2, (p.2+q.2)/2)
  have hx : p.1 + q.1 = 2 * mid.1 := by dsimp [mid]; omega
  have hy : p.2 + q.2 = 2 * mid.2 := by dsimp [mid]; omega
  have h := hV [(1,p),(1,q)] 2 mid rfl
    (by simpa [Int.add_zero] using hx) (by simpa [Int.add_zero] using hy)
  have hmid : 2 * V mid ≤ V p + V q := by simpa using h
  have hsq₁ := square_midpoint_gain p.1 q.1 h₁
  have hsq₂ := square_midpoint_gain p.2 q.2 h₂
  change 2 * (parityQuadratic mid + V mid) +
    2 * (((p.1-q.1)/2).natAbs + ((p.2-q.2)/2).natAbs) ≤
      (parityQuadratic p + V p) + (parityQuadratic q + V q)
  unfold parityQuadratic
  dsimp [mid] at hmid ⊢
  omega

end ReeveTails.Planar
