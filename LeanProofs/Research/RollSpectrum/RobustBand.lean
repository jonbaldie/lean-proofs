import LeanProofs.Research.RollSpectrum.WeakCells

namespace RollSpectrum.RobustBand

open Lean.Grind Std
open Cells (Cell Mat monodromy)
open OrderedRing

attribute [local instance] Semiring.natCast

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

private def InBand (x b : K) : Prop := -b ≤ x ∧ x ≤ b

/-- The maximum absolute entry is at most `b`. -/
def EntryBound (A : Mat K) (b : K) : Prop :=
  InBand A.a b ∧ InBand A.b b ∧ InBand A.c b ∧ InBand A.d b

private def entrySub (A B : Mat K) : Mat K :=
  ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩

def EntryError (A B : Mat K) (δ : K) : Prop := EntryBound (entrySub A B) δ

private theorem band_add {x y a b : K} (hx : InBand x a) (hy : InBand y b) :
    InBand (x + y) (a + b) := by
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hy
  unfold InBand
  grind

private theorem band_mul {x y a b : K} (hx : InBand x a) (hy : InBand y b) :
    InBand (x * y) (a * b) := by
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hy
  have h₁ := mul_nonneg (show 0 ≤ a - x by grind) (show 0 ≤ b - y by grind)
  have h₂ := mul_nonneg (show 0 ≤ a + x by grind) (show 0 ≤ b + y by grind)
  have h₃ := mul_nonneg (show 0 ≤ a - x by grind) (show 0 ≤ b + y by grind)
  have h₄ := mul_nonneg (show 0 ≤ a + x by grind) (show 0 ≤ b - y by grind)
  unfold InBand
  grind

private theorem bound_mul {A B : Mat K} {a b : K}
    (hA : EntryBound A a) (hB : EntryBound B b) :
    EntryBound (A.mul B) (a * (2 * b)) := by
  obtain ⟨haa, hab, hac, had⟩ := hA
  obtain ⟨hba, hbb, hbc, hbd⟩ := hB
  rw [show a * (2 * b) = a * b + a * b by grind]
  exact ⟨band_add (band_mul haa hba) (band_mul hab hbc),
    band_add (band_mul haa hbb) (band_mul hab hbd),
    band_add (band_mul hac hba) (band_mul had hbc),
    band_add (band_mul hac hbb) (band_mul had hbd)⟩

private theorem monodromy_bound {α : Type v} (f : α → Mat K) (c : α) (word : List α)
    {B : K} (hB : ∀ x ∈ c :: word, EntryBound (f x) B) :
    EntryBound (monodromy f (c :: word)) (B * (2 * B) ^ word.length) := by
  induction word generalizing c with
  | nil =>
    simpa only [Cells.monodromy_singleton, List.length_nil, Semiring.pow_zero,
      Semiring.mul_one] using hB c (by simp)
  | cons d rest ih =>
    rw [Cells.monodromy_cons, List.length_cons, Semiring.pow_succ, ← Semiring.mul_assoc]
    exact bound_mul (ih d fun x hx => hB x (List.mem_cons_of_mem _ hx)) (hB c (by simp))

private theorem dot_error {x y u v x' y' u' v' a b ε δ : K}
    (hx : InBand x' a) (hy : InBand y' a) (hu : InBand u b) (hv : InBand v b)
    (hxx : InBand (x - x') ε) (hyy : InBand (y - y') ε)
    (huu : InBand (u - u') δ) (hvv : InBand (v - v') δ) :
    InBand (x*u + y*v - (x'*u' + y'*v')) (ε * (2 * b) + a * (2 * δ)) := by
  have h := band_add (band_add (band_mul hxx hu) (band_mul hyy hv))
    (band_add (band_mul hx huu) (band_mul hy hvv))
  rw [show x*u + y*v - (x'*u' + y'*v') =
    ((x-x')*u + (y-y')*v) + (x'*(u-u') + y'*(v-v')) by grind,
    show ε * (2 * b) + a * (2 * δ) = (ε*b + ε*b) + (a*δ + a*δ) by grind]
  exact h

private theorem mul_error {A B A' B' : Mat K} {a b ε δ : K}
    (hA : EntryBound A' a) (hB : EntryBound B b)
    (eA : EntryError A A' ε) (eB : EntryError B B' δ) :
    EntryError (A.mul B) (A'.mul B') (ε * (2 * b) + a * (2 * δ)) := by
  obtain ⟨haa, hab, hac, had⟩ := hA
  obtain ⟨hba, hbb, hbc, hbd⟩ := hB
  obtain ⟨eaa, eab, eac, ead⟩ := eA
  obtain ⟨eba, ebb, ebc, ebd⟩ := eB
  exact ⟨dot_error haa hab hba hbc eaa eab eba ebc,
    dot_error haa hab hbb hbd eaa eab ebb ebd,
    dot_error hac had hba hbc eac ead eba ebc,
    dot_error hac had hbb hbd eac ead ebb ebd⟩

/-- The two products use the same order. The index may distinguish individual occurrences. -/
theorem monodromy_entryError {α : Type v} (f g : α → Mat K) (word : List α) {B δ : K}
    (hf : ∀ c ∈ word, EntryBound (f c) B)
    (hg : ∀ c ∈ word, EntryBound (g c) B)
    (hδ : ∀ c ∈ word, EntryError (f c) (g c) δ) :
    EntryError (monodromy f word) (monodromy g word)
      ((word.length : K) * (2 * B) ^ (word.length - 1) * δ) := by
  induction word with
  | nil => simp [EntryError, EntryBound, InBand, entrySub] <;> grind
  | cons c word ih =>
    cases word with
    | nil =>
      simpa [Semiring.pow_zero, Semiring.natCast_one, Semiring.one_mul] using hδ c (by simp)
    | cons d rest =>
      let w := d :: rest
      have hw (x : α) (hx : x ∈ w) : x ∈ c :: w := List.mem_cons_of_mem _ hx
      have h := mul_error (monodromy_bound g d rest (fun x hx => hg x (hw x hx)))
        (hf c (by simp)) (ih (fun x hx => hf x (hw x hx))
          (fun x hx => hg x (hw x hx)) (fun x hx => hδ x (hw x hx))) (hδ c (by simp))
      change EntryError (monodromy f (c :: w)) (monodromy g (c :: w)) _
      rw [Cells.monodromy_cons, Cells.monodromy_cons, List.length_cons,
        Nat.succ_sub_one, Semiring.natCast_succ]
      change EntryError _ _ (((w.length : K) + 1) * (2 * B) ^ w.length * δ)
      have hlen : w.length - 1 = rest.length := by simp [w]
      have hpow : (2 * B) ^ w.length = (2 * B) ^ rest.length * (2 * B) :=
        Semiring.pow_succ ..
      rw [hpow]
      rw [hlen] at h
      rw [show ((w.length : K) + 1) * ((2 * B) ^ rest.length * (2 * B)) * δ =
        (w.length : K) * (2 * B) ^ rest.length * δ * (2 * B) +
          B * (2 * B) ^ rest.length * (2 * δ) by grind]
      exact h

private theorem entryBound_of_error {A B : Mat K} {δ : K}
    (hB : EntryBound B 3) (hε : EntryError A B δ) (hδ : δ ≤ 1) :
    EntryBound A 4 := by
  simp only [EntryError, EntryBound, entrySub, InBand] at hB hε ⊢
  grind

private theorem trace_error {A B : Mat K} {ε : K} (h : EntryError A B ε) :
    InBand (A.trace - B.trace) (2 * ε) := by
  obtain ⟨ha, _, _, hd⟩ := h
  have h := band_add ha hd
  change InBand (A.a - B.a + (A.d - B.d)) (ε + ε) at h
  rw [show A.trace - B.trace = A.a - B.a + (A.d - B.d) by unfold Mat.trace; grind,
    show (2 : K) * ε = ε + ε by grind]
  exact h

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem det_monodromy_on {α : Type v} (f : α → Mat K) (word : List α)
    (h : ∀ c ∈ word, (f c).det = 1) : (monodromy f word).det = 1 := by
  induction word with
  | nil => simp [Mat.det_one]
  | cons c word ih =>
    rw [Cells.monodromy_cons, Mat.det_mul, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h c (by simp), Semiring.one_mul]

section Physical

open Field.IsOrdered

theorem weak_cell_bound {s : K} (hs : s * s = 3) (h : Nat) (cell : Cell) :
    EntryBound (WeakCells.cellMatrix (WeakCells.q h) (WeakCells.r h) s cell) 3 := by
  let b : K := 4 * (h : K) + 1
  have hh : 0 ≤ (h : K) := natCast_nonneg
  have hb : 1 ≤ b := by dsimp [b]; grind
  have hb' : 0 < b := by grind
  have hb₃ : 0 < 3 * b := by grind
  have hq : (1 : K) < WeakCells.q h := (WeakCells.ratio_order (K := K) h).2.2
  have hr : (WeakCells.r h : K) < 1 := (WeakCells.ratio_order (K := K) h).2.1
  have hq₃ : (WeakCells.q h : K) ≤ 3 := by
    change 1 + 2 / b ≤ 3
    have he := lt_mul_inv_iff_mul_lt (2 : K) 2 hb'
    rw [Field.div_eq_mul_inv]
    grind
  have hr₂ : (2 / 3 : K) ≤ WeakCells.r h := by
    change 2 / 3 ≤ 1 - 1 / (3 * b)
    have he := lt_mul_inv_iff_mul_lt (1 / 3 : K) 1 hb₃
    rw [Field.div_eq_mul_inv (1 : K) (3 * b)]
    grind
  have hs₂ : InBand s 2 := by
    unfold InBand
    constructor
    · apply Classical.byContradiction
      intro hn
      have hp := mul_nonneg (show 0 ≤ -s - 2 by grind) (show 0 ≤ -s + 2 by grind)
      grind
    · apply Classical.byContradiction
      intro hn
      have hp := mul_nonneg (show 0 ≤ s - 2 by grind) (show 0 ≤ s + 2 by grind)
      grind
  cases cell with
  | j => simp [WeakCells.cellMatrix, Cells.J, EntryBound, InBand] <;> grind
  | c =>
    have hq0 : 0 < (WeakCells.q h : K) := by grind
    have hi := inv_pos_iff.mpr hq0
    have hqi := (mul_inv_lt_iff_lt_mul (1 : K) 1 hq0).mpr (by grind)
    simp only [WeakCells.cellMatrix, WeakCells.C, EntryBound, InBand, Field.div_eq_mul_inv]
    grind
  | r =>
    let r : K := WeakCells.r h
    have hrpos : 0 < 2 * r := by grind
    have hi := inv_pos_iff.mpr hrpos
    have hri := (mul_inv_lt_iff_lt_mul (1 : K) 1 hrpos).mpr (by grind)
    have h₁ := band_mul hs₂ (show InBand (2 * r)⁻¹ 1 by unfold InBand; grind)
    have h₂ := band_mul (show InBand r 1 by unfold InBand; grind) hs₂
    simp only [InBand] at h₁ h₂
    change EntryBound (WeakCells.R r s) 3
    simp only [WeakCells.R, EntryBound, InBand, Field.div_eq_mul_inv]
    grind

end Physical

def bandRadius (L : Nat) (margin : K) : K :=
  margin / (4 * (L : K) * (8 : K) ^ (L - 1))

private theorem radius_properties {L : Nat} (hL : 0 < L) {m : K}
    (hm : 0 < m) (hm₁ : m ≤ 1) :
    0 < bandRadius L m ∧ bandRadius L m ≤ 1 ∧
      2 * ((L : K) * (8 : K) ^ (L - 1) * bandRadius L m) = m / 2 := by
  have hL₁ : (1 : K) ≤ (L : K) := by
    simpa only [Semiring.natCast_one] using natCast_le_natCast_of_le (R := K) 1 L hL
  have hp : (1 : K) ≤ (8 : K) ^ (L - 1) := by
    simpa only [Semiring.one_pow] using
      (Cells.scalar_pow_le_pow (by grind : (0 : K) ≤ 1) (by grind : (1 : K) ≤ 8) (L - 1))
  let D : K := 4 * (L : K) * (8 : K) ^ (L - 1)
  have hD : 1 ≤ D := by
    have hprod := mul_nonneg (show 0 ≤ (L : K) - 1 by grind)
      (show 0 ≤ (8 : K) ^ (L - 1) - 1 by grind)
    dsimp [D]
    grind
  have hD' : 0 < D := by grind
  change 0 < m / D ∧ m / D ≤ 1 ∧
    2 * ((L : K) * (8 : K) ^ (L - 1) * (m / D)) = m / 2
  have hpos := Field.IsOrdered.inv_pos_iff.mpr hD'
  have hone := Field.mul_inv_cancel (Preorder.ne_of_gt hD')
  have hle := mul_le_mul_of_nonneg_right (show m ≤ D by grind) (Preorder.le_of_lt hpos)
  have hmul := mul_pos hm hpos
  have hcancel := Field.div_mul_cancel (x := m) (Preorder.ne_of_gt hD')
  rw [Field.div_eq_mul_inv] at hcancel ⊢
  dsimp only [D] at hcancel
  grind

/-- Transfer and determinant bounds on one physical period. -/
theorem trace_error_of_entryError {α : Type v} (nominal perturbed : α → Mat K) (word : List α)
    (hL : 0 < word.length) {m : K} (hm : 0 < m) (hm₁ : m ≤ 1)
    (hB : ∀ c ∈ word, EntryBound (nominal c) 3)
    (herr : ∀ c ∈ word, EntryError (perturbed c) (nominal c) (bandRadius word.length m))
    (hdet : ∀ c ∈ word, (perturbed c).det = 1) :
    (monodromy perturbed word).det = 1 ∧
      -(m / 2) ≤ (monodromy perturbed word).trace - (monodromy nominal word).trace ∧
      (monodromy perturbed word).trace - (monodromy nominal word).trace ≤ m / 2 := by
  obtain ⟨_, hδ, heq⟩ := radius_properties hL hm hm₁
  have hn : ∀ c ∈ word, EntryBound (nominal c) 4 := by
    intro c hc
    have hb := hB c hc
    simp only [EntryBound, InBand] at hb ⊢
    grind
  have h := trace_error (monodromy_entryError perturbed nominal word
    (fun c hc => entryBound_of_error (hB c hc) (herr c hc) hδ) hn herr)
  rw [show (2 : K) * 4 = 8 by grind, heq] at h
  exact ⟨det_monodromy_on perturbed word hdet, h⟩

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem monodromy_map {α : Type v} {β : Type w} (f : β → Mat K)
    (label : α → β) (word : List α) :
    monodromy f (word.map label) = monodromy (f ∘ label) word := by
  induction word with
  | nil => rfl
  | cons c word ih => rw [List.map_cons, Cells.monodromy_cons, Cells.monodromy_cons, ih]; rfl

def physicalLength (n : Nat) : Nat := 8 * (4 * n + 1)

def nominalCell (s : K) (h : Nat) : Cell → Mat K :=
  WeakCells.cellMatrix (WeakCells.q h) (WeakCells.r h) s

def weakMargin (s : K) (h n : Nat) : K :=
  let gap := -2 - (monodromy (nominalCell s h) (Cells.realize n WeakCells.unstableWord)).trace
  gap / (1 + gap)

theorem weakMargin_bounds {s : K} (hs : s * s = 3) (h n : Nat) (hn : 4 * h + 1 ≤ n) :
    0 < weakMargin s h n ∧ weakMargin s h n ≤ 1 ∧
      (monodromy (nominalCell s h) (Cells.realize n WeakCells.unstableWord)).trace ≤
        -2 - weakMargin s h n := by
  let t := (monodromy (nominalCell s h) (Cells.realize n WeakCells.unstableWord)).trace
  let g := -2 - t
  have ht : t < -2 := WeakCells.unstable_trace_lt hs h n hn
  have hg : 0 < g := by dsimp [g]; grind
  have hd : 0 < 1 + g := by grind
  have hi := Field.IsOrdered.inv_pos_iff.mpr hd
  have h₁ := mul_pos hg hi
  have h₂ := mul_le_mul_of_nonneg_right (show g ≤ 1 + g by grind) (Preorder.le_of_lt hi)
  have h₃ := mul_le_mul_of_nonneg_right (show (1 : K) ≤ 1 + g by grind) (Preorder.le_of_lt hi)
  have hc := Field.mul_inv_cancel (Preorder.ne_of_gt hd)
  have h₄ := mul_le_mul_of_nonneg_left (show (1 + g)⁻¹ ≤ (1 : K) by grind)
    (Preorder.le_of_lt hg)
  change 0 < g / (1 + g) ∧ g / (1 + g) ≤ 1 ∧ t ≤ -2 - g / (1 + g)
  rw [Field.div_eq_mul_inv]
  dsimp only [g] at *
  grind

def weakRadius (s : K) (h n : Nat) : K :=
  bandRadius (physicalLength n) (weakMargin s h n)

theorem weakRadius_pos {s : K} (hs : s * s = 3) (h n : Nat) (hn : 4 * h + 1 ≤ n) :
    0 < weakRadius s h n := by
  obtain ⟨hm, hm₁, _⟩ := weakMargin_bounds hs h n hn
  exact (radius_properties (show 0 < physicalLength n by unfold physicalLength; omega) hm hm₁).1

/-- Keep the cell labels in their physical order and replace each occurrence independently. -/
theorem weak_robust_band {s : K} (hs : s * s = 3) (h n : Nat) (hn : 4 * h + 1 ≤ n)
    (stable unstable : List (Cell × Mat K))
    (hstable : stable.map Prod.fst = Cells.realize n WeakCells.stableWord)
    (hunstable : unstable.map Prod.fst = Cells.realize n WeakCells.unstableWord)
    (stableCell : ∀ p ∈ stable, p.2.det = 1 ∧
      EntryError p.2 (nominalCell s h p.1) (weakRadius s h n))
    (unstableCell : ∀ p ∈ unstable, p.2.det = 1 ∧
      EntryError p.2 (nominalCell s h p.1) (weakRadius s h n)) :
    let S := monodromy Prod.snd stable
    let U := monodromy Prod.snd unstable
    S.det = 1 ∧ -2 < S.trace ∧ S.trace < 2 ∧ U.det = 1 ∧ U.trace < -2 ∧
      U.trace ≤ -2 - weakMargin s h n / 2 := by
  obtain ⟨hm, hm₁, hu⟩ := weakMargin_bounds hs h n hn
  obtain ⟨hpos, _, hq⟩ := WeakCells.ratio_order (K := K) h
  have hs₀ := WeakCells.stable_trace (Preorder.ne_of_gt (show (0 : K) < WeakCells.q h by grind))
    (Preorder.ne_of_gt hpos) hs n
  have lengths := WeakCells.period_lengths n
  have period (word : List (Cell × Mat K)) (labels : List Cell)
      (hl : word.map Prod.fst = labels) (hL : labels.length = physicalLength n)
      (hc : ∀ p ∈ word, p.2.det = 1 ∧ EntryError p.2 (nominalCell s h p.1) (weakRadius s h n)) :
      (monodromy Prod.snd word).det = 1 ∧
        InBand ((monodromy Prod.snd word).trace - (monodromy (nominalCell s h) labels).trace)
          (weakMargin s h n / 2) := by
    have hlen : word.length = physicalLength n := by
      rw [← hL, ← hl, List.length_map]
    have hp : 0 < word.length := by rw [hlen]; unfold physicalLength; omega
    have hv := trace_error_of_entryError (nominalCell s h ∘ Prod.fst) Prod.snd word hp hm hm₁
      (fun p _ => weak_cell_bound hs h p.1) (fun p hp => by
        rw [hlen]
        exact (hc p hp).2) (fun p hp => (hc p hp).1)
    rw [← monodromy_map, hl] at hv
    exact hv
  obtain ⟨hSd, hSt₁, hSt₂⟩ := period stable _ hstable lengths.1 stableCell
  obtain ⟨hUd, _, hUt₂⟩ := period unstable _ hunstable lengths.2 unstableCell
  change (monodromy (nominalCell s h) (Cells.realize n WeakCells.stableWord)).trace = -1 at hs₀
  exact ⟨hSd, by grind, by grind, hUd, by grind, by grind⟩

/-- The shared replacement map applies to both chronological physical words. -/
theorem weak_robust_band_coherent {s : K} (hs : s * s = 3) (h n : Nat) (hn : 4 * h + 1 ≤ n)
    (perturbed : Cell → Mat K)
    (hc : ∀ cell, (perturbed cell).det = 1 ∧
      EntryError (perturbed cell) (nominalCell s h cell) (weakRadius s h n)) :
    let S := monodromy perturbed (Cells.realize n WeakCells.stableWord)
    let U := monodromy perturbed (Cells.realize n WeakCells.unstableWord)
    S.det = 1 ∧ -2 < S.trace ∧ S.trace < 2 ∧ U.det = 1 ∧ U.trace < -2 ∧
      U.trace ≤ -2 - weakMargin s h n / 2 := by
  let mark (cell : Cell) := (cell, perturbed cell)
  let stable := Cells.realize n WeakCells.stableWord
  let unstable := Cells.realize n WeakCells.unstableWord
  have labels (word : List Cell) : (word.map mark).map Prod.fst = word := by
    simp [List.map_map, Function.comp_def, mark]
  have cells (word : List Cell) (p : Cell × Mat K) (hp : p ∈ word.map mark) :
      p.2.det = 1 ∧ EntryError p.2 (nominalCell s h p.1) (weakRadius s h n) := by
    obtain ⟨cell, _, rfl⟩ := List.mem_map.mp hp
    exact hc cell
  have hb := weak_robust_band hs h n hn (stable.map mark) (unstable.map mark)
    (labels stable) (labels unstable) (cells stable) (cells unstable)
  dsimp only at hb
  simpa only [monodromy_map, Function.comp_def, mark, stable, unstable] using hb

theorem ternary_nominalCell (s : K) (cell : Cell) :
    nominalCell s 0 cell = Cells.cellMatrix s cell := by
  have hq : WeakCells.q (K := K) 0 = 3 := by
    simp only [WeakCells.q, Semiring.natCast_zero]
    grind
  have hr : WeakCells.r (K := K) 0 = 2 / 3 := by
    simp only [WeakCells.r, Semiring.natCast_zero]
    grind
  unfold nominalCell
  rw [hq, hr]
  cases cell <;> apply Mat.ext_mat <;>
    simp only [WeakCells.cellMatrix, Cells.cellMatrix, WeakCells.C, Cells.C, WeakCells.R, Cells.R] <;>
    grind

/-- With period attenuation `a`, the trace and determinant are `a * t` and `a * a`. -/
theorem damped_schur_inequalities {a t : K} (ha : 0 < a) (ha₁ : a < 1)
    (ht₁ : -2 < t) (ht₂ : t < 2) :
    0 < 1 - a * a ∧ 0 < 1 + a * t + a * a ∧ 0 < 1 - a * t + a * a := by
  have hs := mul_nonneg (show 0 ≤ 1 - a by grind) (show 0 ≤ 1 - a by grind)
  have h₁ := mul_pos (show 0 < 1 - a by grind) (show 0 < 1 + a by grind)
  have h₂ := mul_pos ha (show 0 < 2 + t by grind)
  have h₃ := mul_pos ha (show 0 < 2 - t by grind)
  grind

/-- The unstable characteristic polynomial is negative at minus one. -/
theorem damped_characteristic_neg_one {a t m : K} (hm : 0 < m) (hm₁ : m ≤ 1)
    (ha : 1 - m / 4 ≤ a) (ha₁ : a ≤ 1) (ht : t ≤ -2 - m / 2) :
    1 + a * t + a * a < 0 := by
  have ha₀ : 0 ≤ a := by grind
  have h₁ := mul_le_mul_of_nonneg_left ht ha₀
  have h₂ := mul_nonneg ha₀ (show 0 ≤ 1 - a by grind)
  have h₃ := mul_nonneg (show 0 ≤ a - 3 / 4 by grind) (show 0 ≤ m / 2 by grind)
  grind

theorem damped_negative_root (roots : Cells.HasNonnegSquareRoots K) {a t : K}
    (h : 1 + a * t + a * a < 0) :
    ∃ mu : K, mu < -1 ∧ mu * mu - (a * t) * mu + a * a = 0 := by
  let τ := a * t
  let D := τ * τ - 4 * (a * a)
  have hD : (τ + 2) * (τ + 2) < D := by dsimp [D, τ]; grind
  have hD₀ : 0 ≤ D := by
    have hsq : 0 ≤ (τ + 2) ^ 2 := sq_nonneg
    grind
  obtain ⟨r, hr, hrsq⟩ := roots D hD₀
  have hlt : τ + 2 < r := by
    apply Classical.byContradiction
    intro hn
    have hp := mul_nonneg (show 0 ≤ τ + 2 - r by grind) (show 0 ≤ τ + 2 + r by grind)
    grind
  refine ⟨(τ - r) / 2, by grind, ?_⟩
  dsimp [D, τ] at hrsq ⊢
  grind

end RollSpectrum.RobustBand
