import LeanProofs.Research.ChipStock.Dynamics.Proof

namespace LeanProofs.Research.ChipStock

open LeanProofs.Research.ChipFiringStar

/-- A prescribed set of crossing residues, given by its Boolean indicator. -/
abbrev Pattern (p : Nat) := Fin p → Bool

/-- Whether the candidate drained stock is required to reach the threshold at time `t`. -/
def accepts {p : Nat} (a : Pattern p) (hp : 0 < p) (t : Nat) : Bool :=
  a ⟨t % p, Nat.mod_lt _ hp⟩

/-- The residue of the excess leaf stock over the threshold after `t` hub firings. -/
def offset (p d : Nat) (r : Int) (t : Nat) : Int := (r + (t : Int) * d) % p

/-- The entrance test includes the last-to-first cyclic edge. -/
def Admissible {p : Nat} (a : Pattern p) (hp : 0 < p) (d : Nat) (r : Int) : Prop :=
  0 ≤ r ∧ r < p ∧ (accepts a hp 0 = true → r < d) ∧
    ∀ t < p, accepts a hp t = false → accepts a hp (t + 1) = true →
      (p : Int) ≤ offset p d r t + d

/-- A common-period star with nonnegative initial hub stock and the prescribed crossing set. -/
def Realizes {p : Nat} (a : Pattern p) (hp : 0 < p) (d : Nat) : Prop :=
  ∃ (A : Star d) (hub K : Nat),
    (∀ i, A.period i = p) ∧
    (hub : Int) + (A.profile 0 : Int) = (d : Int) + (K : Int) - 1 ∧
    ∀ t, (K ≤ A.profile t) ↔ accepts a hp t = true

private theorem offset_succ (p d : Nat) (r : Int) (t : Nat) :
    offset p d r (t + 1) = (offset p d r t + d) % p := by
  simp [offset, Int.add_mul, Int.add_assoc]

private theorem offset_mod (p d : Nat) (r : Int) (t : Nat) :
    offset p d r (t % p) = offset p d r t := by
  have h := Int.emod_add_ediv_mul (t : Int) (p : Int)
  unfold offset
  rw [Int.natCast_emod]
  have he : r + (t : Int) * d = r + ((t : Int) % p * d) + ((t : Int) / p * d) * p := by
    calc
      _ = r + (((t : Int) % p + (t : Int) / p * p) * d) := by rw [h]
      _ = _ := by rw [Int.add_mul, ← Int.add_assoc]; congr 1; ac_rfl
  rw [he, Int.add_mul_emod_self_right]

private theorem accepts_mod {p : Nat} (a : Pattern p) (hp : 0 < p) (t : Nat) :
    accepts a hp (t % p) = accepts a hp t := by
  simp [accepts]

private theorem accepts_mod_succ {p : Nat} (a : Pattern p) (hp : 0 < p) (t : Nat) :
    accepts a hp (t % p + 1) = accepts a hp (t + 1) := by
  simp [accepts, Nat.mod_add_mod]

private def phaseOf (p j : Nat) : Nat := p - 1 - j

private theorem phaseOf_lt {p : Nat} (hp : 0 < p) (j : Nat) : phaseOf p j < p := by
  unfold phaseOf
  omega

private def slotOf (p q : Nat) : Nat := p - 1 - q

private theorem phaseOf_slotOf {p q : Nat} (hq : q < p) : phaseOf p (slotOf p q) = q := by
  unfold phaseOf slotOf
  omega

private def bank (p : Nat) (slots : List Nat) (t : Nat) : Int :=
  (slots.map fun j => (((phaseOf p j + t) % p : Nat) : Int)).sum

private theorem leaf_step {p j : Nat} (hj : j < p) (t : Nat) :
    (((phaseOf p j + t + 1) % p : Nat) : Int) +
      (if j = t % p then (p : Int) else 0) =
    (((phaseOf p j + t) % p : Nat) : Int) + 1 := by
  have hres : (phaseOf p j + t) % p < p := Nat.mod_lt _ (by omega)
  have ht : t % p < p := Nat.mod_lt _ (by omega)
  have hwrap : (phaseOf p j + t) % p + 1 = p ↔ j = t % p := by
    rw [← Nat.add_mod_mod]
    unfold phaseOf
    by_cases h : p - 1 - j + t % p < p
    · rw [Nat.mod_eq_of_lt h]; omega
    · have hsub : p - 1 - j + t % p = (p - 1 - j + t % p - p) + p := by omega
      have hlt : p - 1 - j + t % p - p < p := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
  rw [← Nat.mod_add_mod]
  by_cases heq : j = t % p
  · rw [ite_eq_left heq, hwrap.mpr heq, Nat.mod_self]; omega
  · rw [ite_eq_right heq, Nat.mod_eq_of_lt (by have := mt hwrap.mp heq; omega)]; omega

private theorem bank_step {p : Nat} {slots : List Nat} (hs : ∀ j ∈ slots, j < p) (t : Nat) :
    bank p slots (t + 1) + (p : Int) * (slots.count (t % p) : Int) =
      bank p slots t + (slots.length : Int) := by
  induction slots with
  | nil => simp [bank]
  | cons j js ih =>
    have htail := ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))
    have hleaf := leaf_step (hs j (List.mem_cons_self ..)) t
    rw [Nat.add_assoc] at hleaf
    change _ + bank p js (t + 1) + (p : Int) * ((j :: js).count (t % p) : Int) =
      _ + bank p js t + ((j :: js).length : Int)
    by_cases heq : j = t % p
    · simp [heq, Int.mul_add] at hleaf htail ⊢
      omega
    · simp [heq] at hleaf htail ⊢
      omega

private theorem cast_sum_map {α : Type} (l : List α) (f : α → Nat) :
    ((l.map f).sum : Int) = (l.map fun i => (f i : Int)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem bank_star {p : Nat} (hp : 0 < p) (slots : List Nat) :
    ∃ A : Star slots.length, (∀ i, A.period i = p) ∧
      ∀ t, (A.profile t : Int) = bank p slots t := by
  let A : Star slots.length := {
    period := fun _ => p
    phase := fun i => phaseOf p slots[i]
    positive := fun _ => hp
    reduced := fun i => phaseOf_lt hp slots[i] }
  refine ⟨A, fun _ => rfl, fun t => ?_⟩
  have h : (List.finRange slots.length).map (A.residue t) =
      slots.map (fun j => (phaseOf p j + t) % p) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp [Star.residue, A]
  simp [Star.profile, h, bank, cast_sum_map]

private theorem star_bank {p d : Nat} (A : Star d) (hperiod : ∀ i, A.period i = p) :
    ∃ slots : List Nat, slots.length = d ∧ (∀ j ∈ slots, j < p) ∧
      ∀ t, bank p slots t = (A.profile t : Int) := by
  let slots := (List.finRange d).map fun i => slotOf p (A.phase i)
  have hq (i : Fin d) : A.phase i < p := hperiod i ▸ A.reduced i
  refine ⟨slots, by simp [slots], ?_, fun t => ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    have := hq i
    unfold slotOf
    omega
  · simp [slots, bank, Star.profile, List.map_map, cast_sum_map,
      Function.comp_def, Star.residue, phaseOf_slotOf (hq _), hperiod]

private theorem mod_step (p : Nat) (u v : Int) (d w : Nat)
    (h : v + (p : Int) * (w : Int) = u + d) : v % p = (u % p + d) % p := by
  rw [Int.emod_add_emod, ← h, Int.mul_comm, Int.add_mul_emod_self_right]

private theorem admissible_of_realizes {p d : Nat} {a : Pattern p} {hp : 0 < p}
    (h : Realizes a hp d) : ∃ r, Admissible a hp d r := by
  obtain ⟨A, hub, K, hperiod, hinitial, hpattern⟩ := h
  obtain ⟨slots, hlen, hs, hbank⟩ := star_bank A hperiod
  let z (t : Nat) : Int := bank p slots t - K
  let r : Int := z 0 % p
  have hpI : (0 : Int) < p := by omega
  have hstep (t : Nat) : z (t + 1) + (p : Int) * (slots.count (t % p) : Int) = z t + d := by
    have hb := bank_step hs t
    rw [hlen] at hb
    dsimp [z]
    omega
  have hz (t : Nat) : z t % p = offset p d r t := by
    induction t with
    | zero => simp [offset, r]
    | succ t ih => rw [mod_step p _ _ _ _ (hstep t), ih, offset_succ]
  have haccept (t : Nat) : 0 ≤ z t ↔ accepts a hp t = true := by
    dsimp [z]
    rw [hbank, Int.sub_nonneg, Int.ofNat_le]
    exact hpattern t
  refine ⟨r, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpI, ?_, ?_⟩
  · intro ht
    have hn := (haccept 0).mpr ht
    have hq := Int.ediv_nonneg hn (Int.le_of_lt hpI)
    have hm := Int.mul_nonneg (Int.le_of_lt hpI) hq
    have hr := Int.emod_add_mul_ediv (z 0) (p : Int)
    have hz0 : z 0 = (A.profile 0 : Int) - K := by simp [z, hbank]
    change z 0 % (p : Int) < d
    omega
  · intro t _ hfalse htrue
    have hn : z t < 0 := by
      apply Int.lt_of_not_ge
      intro hnonneg
      exact Bool.noConfusion (hfalse.symm.trans ((haccept t).mp hnonneg))
    have hq := Int.ediv_neg_of_neg_of_pos hn hpI
    have hm : (p : Int) * (z t / p) ≤ (p : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hmul := Int.emod_add_mul_ediv (z t) (p : Int)
    rw [hz] at hmul
    have hplus := (haccept (t + 1)).mpr htrue
    have hw : 0 ≤ (p : Int) * (slots.count (t % p) : Int) := Int.mul_nonneg (by omega) (by omega)
    have hstep := hstep t
    simp only [Int.mul_neg, Int.mul_one] at hm
    omega

private def loss {p : Nat} (a : Pattern p) (hp : 0 < p) (t : Nat) : Int :=
  if accepts a hp t then 0 else 1

private def lift {p : Nat} (a : Pattern p) (hp : 0 < p) (d : Nat) (r : Int) (t : Nat) : Int :=
  offset p d r t - (p : Int) * loss a hp t

private def wraps {p : Nat} (a : Pattern p) (hp : 0 < p) (d : Nat) (r : Int) (t : Nat) : Int :=
  (offset p d r t + d) / p + loss a hp (t + 1) - loss a hp t

private theorem wraps_nonneg {p d : Nat} {a : Pattern p} {hp : 0 < p} {r : Int}
    (h : Admissible a hp d r) (t : Nat) : 0 ≤ wraps a hp d r t := by
  have hpos : (0 : Int) < p := by omega
  have ho : 0 ≤ offset p d r t := Int.emod_nonneg _ (by omega)
  have hq : 0 ≤ (offset p d r t + d) / (p : Int) := Int.ediv_nonneg (by omega) (by omega)
  cases ha : accepts a hp t <;> cases hb : accepts a hp (t + 1)
  all_goals simp [wraps, loss, ha, hb] <;> try omega
  have hentrance := h.2.2.2 (t % p) (Nat.mod_lt _ hp)
    ((accepts_mod a hp t).trans ha) ((accepts_mod_succ a hp t).trans hb)
  rw [offset_mod] at hentrance
  exact (Int.le_ediv_iff_mul_le hpos).mpr (by simpa using hentrance)

private theorem lift_step {p : Nat} (a : Pattern p) (hp : 0 < p) (d : Nat) (r : Int) (t : Nat) :
    (p : Int) * wraps a hp d r t + lift a hp d r (t + 1) = lift a hp d r t + d := by
  unfold wraps lift
  rw [offset_succ, Int.mul_sub, Int.mul_add]
  have hd := Int.emod_add_mul_ediv (offset p d r t + d) (p : Int)
  omega

private theorem lift_sign {p : Nat} (a : Pattern p) (hp : 0 < p) (d : Nat) (r : Int) (t : Nat) :
    0 ≤ lift a hp d r t ↔ accepts a hp t = true := by
  have hn : 0 ≤ offset p d r t := Int.emod_nonneg _ (by omega)
  have hl : offset p d r t < (p : Int) := Int.emod_lt_of_pos _ (by omega)
  cases h : accepts a hp t <;> simp [lift, loss, h] <;> omega

private theorem count_wrap_slots (w : Nat → Nat) (n j : Nat) (hj : j < n) :
    ((List.range n).flatMap (fun t => List.replicate (w t) t)).count j = w j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.count_append, List.count_replicate]
    by_cases he : n = j
    · subst n
      have hnot : j ∉ (List.range j).flatMap (fun t => List.replicate (w t) t) := by
        intro hm
        obtain ⟨i, hi, hrep⟩ := List.mem_flatMap.mp hm
        have hlt := List.mem_range.mp hi
        have he := List.eq_of_mem_replicate hrep
        omega
      simp [List.count_eq_zero_of_not_mem hnot]
    · simp [he, ih (by omega)]

private theorem lift_sum {p d : Nat} {a : Pattern p} {hp : 0 < p} {r : Int}
    (h : Admissible a hp d r) (n : Nat) :
    (p : Int) * (((List.range n).map (fun t => (wraps a hp d r t).toNat)).sum : Int) +
      lift a hp d r n = lift a hp d r 0 + (n : Int) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append_nat, List.map_singleton,
      List.sum_singleton, Int.natCast_add, Int.toNat_of_nonneg (wraps_nonneg h n), Int.mul_add,
      Int.natCast_succ, Int.add_mul, Int.one_mul]
    have hs := lift_step a hp d r n
    omega

private theorem realizes_of_admissible {p d : Nat} {a : Pattern p} {hp : 0 < p} {r : Int}
    (hd : 0 < d) (h : Admissible a hp d r) : Realizes a hp d := by
  let w (t : Nat) := (wraps a hp d r t).toNat
  let slots := (List.range p).flatMap (fun j => List.replicate (w j) j)
  have hs : ∀ j ∈ slots, j < p := by
    intro j hj
    obtain ⟨i, hi, hrep⟩ := List.mem_flatMap.mp hj
    exact List.eq_of_mem_replicate hrep ▸ List.mem_range.mp hi
  have hperiod : lift a hp d r p = lift a hp d r 0 := by
    have ho := offset_mod p d r p
    rw [Nat.mod_self] at ho
    have ha := accepts_mod a hp p
    rw [Nat.mod_self] at ha
    simp [lift, loss, ← ho, ← ha]
  have hlen : slots.length = d := by
    have hh := lift_sum h p
    rw [hperiod] at hh
    have hprod : (p : Int) * (((List.range p).map w).sum : Int) = (d : Int) * p := by
      change (p : Int) * (((List.range p).map w).sum : Int) + lift a hp d r 0 =
        lift a hp d r 0 + (p : Int) * d at hh
      rw [Int.mul_comm (d : Int)]
      omega
    rw [Int.mul_comm (d : Int)] at hprod
    have hcast := Int.eq_of_mul_eq_mul_left (by omega : (p : Int) ≠ 0) hprod
    simpa [slots, List.length_flatMap] using Int.ofNat_inj.mp hcast
  let z := lift a hp d r
  have hwrapMod (t : Nat) : wraps a hp d r (t % p) = wraps a hp d r t := by
    simp [wraps, loss, offset_mod, accepts_mod, accepts_mod_succ]
  have heq (t : Nat) : bank p slots t - z t = bank p slots 0 - z 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hb := bank_step hs t
      rw [hlen, count_wrap_slots w p _ (Nat.mod_lt _ hp)] at hb
      have hw : (w (t % p) : Int) = wraps a hp d r t := by
        dsimp [w]
        rw [Int.toNat_of_nonneg (wraps_nonneg h _), hwrapMod]
      rw [hw] at hb
      have hz := lift_step a hp d r t
      change (p : Int) * wraps a hp d r t + z (t + 1) = z t + d at hz
      omega
  obtain ⟨A, hA, hprofile⟩ := bank_star hp slots
  rw [← hlen]
  let B := bank p slots 0 - z 0
  let K := B.toNat
  have hB : B ≤ (K : Int) := by change B ≤ (B.toNat : Int); omega
  have hz0 : z 0 < (slots.length : Int) := by
    rw [hlen]
    have hr : offset p d r 0 = r := by
      simpa [offset] using Int.emod_eq_of_lt h.1 h.2.1
    cases ha : accepts a hp 0
    · simp [z, lift, loss, ha, hr]
      have := h.2.1
      omega
    · simpa [z, lift, loss, ha, hr] using h.2.2.1 ha
  let hub := ((slots.length : Int) + (K : Int) - 1 - A.profile 0).toNat
  have hh : 0 ≤ (slots.length : Int) + (K : Int) - 1 - A.profile 0 := by
    rw [hprofile]
    dsimp [B] at hB
    omega
  refine ⟨A, hub, K, hA, ?_, fun t => ?_⟩
  · dsimp [hub]
    rw [Int.toNat_of_nonneg hh]
    omega
  · have hstock : 0 ≤ (A.profile t : Int) := by omega
    have hclamp : (K : Int) ≤ A.profile t ↔ B ≤ A.profile t := by
      change (B.toNat : Int) ≤ _ ↔ _
      omega
    rw [← Int.ofNat_le, hclamp, hprofile]
    have hz := lift_sign a hp d r t
    change 0 ≤ z t ↔ _ at hz
    have he := heq t
    have hsign : B ≤ bank p slots t ↔ 0 ≤ z t := by dsimp [B]; omega
    exact hsign.trans hz

/-- Exact feasibility at a prescribed positive leaf count. Each leaf costs `p + 1` arcs. -/
theorem realizes_iff_admissible {p d : Nat} (a : Pattern p) (hp : 0 < p) (hd : 0 < d) :
    Realizes a hp d ↔ ∃ r, Admissible a hp d r :=
  ⟨admissible_of_realizes, fun ⟨_, h⟩ => realizes_of_admissible hd h⟩

theorem realizes_of_period_le {p d : Nat} (a : Pattern p) (hp : 0 < p) (hd : p ≤ d) :
    Realizes a hp d := by
  apply (realizes_iff_admissible a hp (by omega)).mpr
  refine ⟨0, by omega, by omega, fun _ => by omega, ?_⟩
  intro t _ _ _
  have hn : 0 ≤ offset p d 0 t := Int.emod_nonneg _ (by omega : (p : Int) ≠ 0)
  omega

/-- An admissible offset gives a terminal word at the first accepted time, and no other count. -/
theorem terminal_pattern_of_admissible {p d : Nat} (a : Pattern p) (hp : 0 < p) (hd : 0 < d)
    {r : Int} (hr : Admissible a hp d r) :
    ∃ (A : Star d) (hub : Nat), (∀ i, A.period i = p) ∧ ∀ t,
      (∃ w, A.Terminal hub w ∧ w.count none = t) ↔
        accepts a hp t = true ∧ ∀ s < t, accepts a hp s = false := by
  obtain ⟨A, hub, K, hperiod, hstock, hpattern⟩ := realizes_of_admissible hd hr
  refine ⟨A, hub, hperiod, fun t => ?_⟩
  rw [Star.terminal_count_iff_firstCrossing hstock]
  unfold Star.FirstCrossing
  simp only [hpattern, ← Nat.not_le, Bool.not_eq_true]

end LeanProofs.Research.ChipStock
