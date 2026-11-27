import LeanProofs.Research.ChipStock.Phase

namespace LeanProofs.Research.ChipStock

private theorem dvd_of_equal_mod {x y p : Nat} (h : x % p = y % p) : p ∣ x - y :=
  Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)

private theorem eq_of_small_sub_dvd {x y p : Nat} (hx : x < p) (hy : y < p)
    (h₁ : p ∣ x - y) (h₂ : p ∣ y - x) : x = y := by
  by_cases hlt : x < y
  · have := Nat.le_of_dvd (by omega : 0 < y - x) h₂
    omega
  · by_cases hgt : y < x
    · have := Nat.le_of_dvd (by omega : 0 < x - y) h₁
      omega
    · omega

private theorem residue_injective {p q u x y : Nat} (hc : q.Coprime p) (hx : x < q) (hy : y < q)
    (he : (u + p*x) % q = (u + p*y) % q) : x = y := by
  have h₁ := dvd_of_equal_mod he
  have h₂ := dvd_of_equal_mod he.symm
  simp only [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib] at h₁ h₂
  exact eq_of_small_sub_dvd hx hy (hc.dvd_of_dvd_mul_left h₁) (hc.dvd_of_dvd_mul_left h₂)

private theorem residue_surjective {p q u v : Nat} (hc : q.Coprime p) (hv : v < q) :
    ∃ i, i < q ∧ (u + p*i) % q = v := by
  let f := fun i : Nat => (u + p*i) % q
  let residues := (List.range q).map f
  have hnd : residues.Nodup := by
    change ((List.range q).map f).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_mem.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro x y hn hx hy he
    exact hn (residue_injective hc (List.mem_range.mp hx) (List.mem_range.mp hy) he)
  by_cases hm : v ∈ residues
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
    exact ⟨i, List.mem_range.mp hi, he⟩
  · have hs : residues ⊆ (List.range q).erase v := by
      intro z hz
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hz
      have hzv : z ≠ v := fun h => hm (h ▸ hz)
      apply (List.mem_erase_of_ne hzv).mpr
      rw [← he]
      exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hl := hnd.length_le_of_subset hs
    have hv' := List.mem_range.mpr hv
    have hr : residues.length = q := by simp [residues]
    have hh := List.length_erase_of_mem hv'
    simp only [List.length_range] at hh
    omega

theorem crt_two (p q u v : Nat) (hc : p.Coprime q) (hu : u < p) (hv : v < q) :
    ∃ t, t < p*q ∧ t % p = u ∧ t % q = v ∧
      ∀ s, s < p*q → s % p = u → s % q = v → s = t := by
  obtain ⟨i, hi, hr⟩ := residue_surjective (u := u) hc.symm hv
  let t := u + p*i
  have hb : t < p*q := by
    have := Nat.mul_le_mul_left p (show i+1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    dsimp [t]
    omega
  have hp : t % p = u := by simp [t, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  refine ⟨t, hb, hp, hr, ?_⟩
  intro s hs hsp hsq
  apply eq_of_small_sub_dvd hs hb
  · exact hc.mul_dvd_of_dvd_of_dvd (dvd_of_equal_mod (hsp.trans hp.symm))
      (dvd_of_equal_mod (hsq.trans hr.symm))
  · exact hc.mul_dvd_of_dvd_of_dvd (dvd_of_equal_mod (hp.trans hsp.symm))
      (dvd_of_equal_mod (hr.trans hsq.symm))

def periodProduct (rs : List Forbidden) : Nat := (rs.map Forbidden.period).prod

def Matches (rs : List Forbidden) (t : Nat) : Prop :=
  ∀ f ∈ rs, t % f.period = f.residue

private theorem coprime_product (p : Nat) (rs : List Forbidden)
    (h : ∀ f ∈ rs, p.Coprime f.period) : p.Coprime (periodProduct rs) := by
  induction rs with
  | nil => simp [periodProduct]
  | cons r rs ih =>
    exact (h r (by simp)).mul_right (ih (fun f hf => h f (by simp [hf])))

theorem period_dvd_product {r : Forbidden} {rs : List Forbidden} (h : r ∈ rs) :
    r.period ∣ periodProduct rs := by
  induction rs with
  | nil => simp at h
  | cons f fs ih =>
    simp only [List.mem_cons] at h
    change r.period ∣ f.period * periodProduct fs
    rcases h with rfl | hh
    · exact Nat.dvd_mul_right ..
    · exact Nat.dvd_mul_left_of_dvd (ih hh) _

private theorem product_dvd_of_equal_mod (rs : List Forbidden) {t s : Nat}
    (hc : rs.Pairwise (fun a b => a.period.Coprime b.period))
    (hm : ∀ f ∈ rs, t % f.period = s % f.period) : periodProduct rs ∣ t - s := by
  induction rs with
  | nil => simp [periodProduct]
  | cons r rs ih =>
    have parts := List.pairwise_cons.mp hc
    exact (coprime_product _ _ parts.1).mul_dvd_of_dvd_of_dvd
      (dvd_of_equal_mod (hm r (by simp))) (ih parts.2 (fun f hf => hm f (by simp [hf])))

theorem crt (rs : List Forbidden) (hc : rs.Pairwise (fun a b => a.period.Coprime b.period)) :
    ∃ t, t < periodProduct rs ∧ Matches rs t ∧
      ∀ s, s < periodProduct rs → Matches rs s → s = t := by
  suffices ∃ t, t < periodProduct rs ∧ Matches rs t by
    obtain ⟨t, ht, hm⟩ := this
    refine ⟨t, ht, hm, fun s hs hsm => eq_of_small_sub_dvd hs ht ?_ ?_⟩
    · exact product_dvd_of_equal_mod rs hc (fun f hf => (hsm f hf).trans (hm f hf).symm)
    · exact product_dvd_of_equal_mod rs hc (fun f hf => (hm f hf).trans (hsm f hf).symm)
  induction rs with
  | nil => exact ⟨0, by simp [periodProduct], by simp [Matches]⟩
  | cons r rs ih =>
    have parts := List.pairwise_cons.mp hc
    obtain ⟨u, hu, hm⟩ := ih parts.2
    obtain ⟨t, ht, hrt, htail, _⟩ := crt_two r.period (periodProduct rs) r.residue u
      (coprime_product _ _ parts.1) r.bounded hu
    refine ⟨t, ht, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hrt
    · calc
        t % f.period = (t % periodProduct rs) % f.period :=
          (Nat.mod_mod_of_dvd t (period_dvd_product hf)).symm
        _ = f.residue := by rw [htail]; exact hm f hf

def forbidOthers (r : Forbidden) : List Forbidden :=
  ((List.range r.period).attach.filter fun a => a.val != r.residue).map fun a =>
    ⟨r.period, a.val, List.mem_range.mp a.property⟩

private theorem avoids_others_iff (r : Forbidden) (t : Nat) :
    Avoids (forbidOthers r) t ↔ t % r.period = r.residue := by
  have hp : 0 < r.period := Nat.zero_lt_of_lt r.bounded
  constructor
  · intro h
    by_cases he : t % r.period = r.residue
    · exact he
    · have hm := List.mem_range.mpr (Nat.mod_lt t hp)
      have mem : (⟨r.period, t % r.period, Nat.mod_lt t hp⟩ : Forbidden) ∈ forbidOthers r := by
        apply List.mem_map.mpr
        exact ⟨⟨t % r.period, hm⟩, by simp [he], rfl⟩
      exact False.elim (h _ mem rfl)
  · intro h f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    simp [h, ne_comm] at ha ⊢
    exact ha

def compileMatches (rs : List Forbidden) : List Forbidden := rs.flatMap forbidOthers

theorem hits_matches_iff (rs : List Forbidden) (t : Nat) :
    cap (compileMatches rs) ≤ stock (compile (compileMatches rs)) t ↔ Matches rs t := by
  rw [hits_iff]
  constructor
  · intro h f hf
    apply (avoids_others_iff f t).mp
    intro r hr
    exact h r (List.mem_flatMap.mpr ⟨f, hf, hr⟩)
  · intro h r hr
    obtain ⟨f, hf, hrf⟩ := List.mem_flatMap.mp hr
    exact (avoids_others_iff f t).mpr (h f hf) r hrf

theorem unique_peak (rs : List Forbidden) (hc : rs.Pairwise (fun a b => a.period.Coprime b.period)) :
    ∃ t, t < periodProduct rs ∧ cap (compileMatches rs) ≤ stock (compile (compileMatches rs)) t ∧
      ∀ s, s < periodProduct rs → cap (compileMatches rs) ≤ stock (compile (compileMatches rs)) s → s = t := by
  obtain ⟨t, ht, hm, hu⟩ := crt rs hc
  exact ⟨t, ht, (hits_matches_iff rs t).mpr hm,
    fun s hs h => hu s hs ((hits_matches_iff rs s).mp h)⟩

theorem periodProduct_pos (rs : List Forbidden) : 0 < periodProduct rs := by
  induction rs with
  | nil => decide
  | cons f fs ih => exact Nat.mul_pos (Nat.zero_lt_of_lt f.bounded) ih

theorem last_matches (rs : List Forbidden)
    (hl : ∀ f ∈ rs, f.residue = f.period - 1) : Matches rs (periodProduct rs - 1) := by
  intro f hf
  have hp := periodProduct_pos rs
  have hq := Nat.zero_lt_of_lt f.bounded
  rw [hl f hf, Nat.mod_eq_sub_iff (by decide : 0 < 1) hq,
    Nat.sub_add_cancel (Nat.succ_le_of_lt hp)]
  exact period_dvd_product hf

end LeanProofs.Research.ChipStock
