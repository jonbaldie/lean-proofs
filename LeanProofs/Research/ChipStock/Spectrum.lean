import LeanProofs.Research.ChipStock.Inverse

namespace LeanProofs.Research.ChipStock

/-- Two accepted residues half a turn apart; neither is the initial checkpoint. -/
def antipodal (m : Nat) : Pattern (2 * m) := fun t => t.val == 1 || t.val == m + 1

private theorem antipodal_accepts {m : Nat} (hp : 0 < 2 * m) (t : Nat) :
    accepts (antipodal m) hp t = true ↔ t % (2 * m) = 1 ∨ t % (2 * m) = m + 1 := by
  simp [antipodal, accepts]

private theorem antipodal_entrance {m t : Nat} (hm : 2 ≤ m) (hp : 0 < 2 * m) (ht : t < 2 * m) :
    (accepts (antipodal m) hp t = false ∧ accepts (antipodal m) hp (t + 1) = true) ↔
      t = 0 ∨ t = m := by
  have ht0 : t % (2 * m) = t := Nat.mod_eq_of_lt ht
  have ht1 : (t + 1) % (2 * m) = if t + 1 = 2 * m then 0 else t + 1 := by
    split
    · rename_i h; rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [← Bool.not_eq_true, antipodal_accepts, antipodal_accepts, ht0, ht1]
  split <;> omega

private theorem even_half_mod (m d : Nat) (r : Int) (he : d % 2 = 0) :
    offset (2 * m) d r m = r % (2 * (m : Int)) := by
  have hd : d = 2 * (d / 2) := by omega
  unfold offset
  simp only [Int.natCast_mul, Int.cast_ofNat_Int]
  have hw : (m : Int) * (d : Int) = (d / 2 : Nat) * (2 * (m : Int)) := by
    calc
      _ = (m : Int) * ((2 * (d / 2) : Nat) : Int) := congrArg _ (congrArg Int.ofNat hd)
      _ = _ := by simp only [Int.natCast_mul, Int.cast_ofNat_Int]; ac_rfl
  rw [hw, Int.add_mul_emod_self_right]

private theorem odd_half_mod (m d : Nat) (r : Int) (ho : d % 2 = 1) :
    offset (2 * m) d r m = (r + m) % (2 * (m : Int)) := by
  have hd : d = 2 * (d / 2) + 1 := by omega
  unfold offset
  simp only [Int.natCast_mul, Int.cast_ofNat_Int]
  have hw : (m : Int) * (d : Int) = (m : Int) + (d / 2 : Nat) * (2 * (m : Int)) := by
    calc
      _ = (m : Int) * ((2 * (d / 2) + 1 : Nat) : Int) := congrArg _ (congrArg Int.ofNat hd)
      _ = _ := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.mul_add, Int.mul_one]
        rw [Int.add_comm]
        congr 1
        ac_rfl
  rw [hw, ← Int.add_assoc, Int.add_mul_emod_self_right]

/-- Nonmonotone exact spectrum: an odd budget at most half the period is never enough. -/
theorem antipodal_spectrum {m d : Nat} (hm : 2 ≤ m) (hd : 0 < d) :
    Realizes (antipodal m) (by omega) d ↔ d % 2 = 0 ∨ m < d := by
  have hp : 0 < 2 * m := by omega
  have hzero : accepts (antipodal m) hp 0 = false := by simp [accepts, antipodal]
  have hbase (r : Int) (h0 : 0 ≤ r) (hr : r < 2 * (m : Int)) :
      offset (2 * m) d r 0 = r := by
    have h := Int.emod_eq_of_lt h0 hr
    simpa [offset] using h
  rw [realizes_iff_admissible _ hp hd]
  constructor
  · rintro ⟨r, h0, hr, _, hall⟩
    simp only [Int.natCast_mul, Int.cast_ofNat_Int] at hr
    by_cases he : d % 2 = 0
    · exact Or.inl he
    · right
      apply Nat.lt_of_not_ge
      intro hsmall
      have ho : d % 2 = 1 := by omega
      obtain ⟨hf0, ht0⟩ := (antipodal_entrance hm hp (t := 0) (by omega)).mpr (Or.inl rfl)
      obtain ⟨hfm, htm⟩ := (antipodal_entrance hm hp (t := m) (by omega)).mpr (Or.inr rfl)
      have ha := hall 0 (by omega) hf0 ht0
      have hb := hall m (by omega) hfm htm
      rw [hbase r h0 hr] at ha
      rw [odd_half_mod m d r ho] at hb
      have hm0 : 0 ≤ r - (m : Int) := by omega
      have hm1 : r - (m : Int) < 2 * (m : Int) := by omega
      have hmod : (r + (m : Int)) % (2 * (m : Int)) = r - (m : Int) := by
        rw [show r + (m : Int) = r - (m : Int) + 2 * (m : Int) by omega,
          Int.add_emod_right, Int.emod_eq_of_lt hm0 hm1]
      rw [hmod] at hb
      omega
  · intro budget
    by_cases hlarge : 2 * m ≤ d
    · exact (realizes_iff_admissible _ hp hd).mp (realizes_of_period_le _ hp hlarge)
    let r : Int := 2 * (m : Int) - d
    have hr0 : 0 ≤ r := by dsimp [r]; omega
    have hrp : r < 2 * (m : Int) := by dsimp [r]; omega
    refine ⟨r, hr0, by simpa using hrp, by simp [hzero], ?_⟩
    intro t ht hf ha
    rcases (antipodal_entrance hm hp ht).mp ⟨hf, ha⟩ with h | h
    · subst t
      rw [hbase r hr0 hrp]
      simp [r]
    · subst t
      rcases budget with he | hg
      · rw [even_half_mod m d r he, Int.emod_eq_of_lt hr0 hrp]
        simp [r]
      · by_cases he : d % 2 = 0
        · rw [even_half_mod m d r he, Int.emod_eq_of_lt hr0 hrp]
          simp [r]
        · rw [odd_half_mod m d r (by omega)]
          have hlt : r + (m : Int) < 2 * (m : Int) := by dsimp [r]; omega
          rw [Int.emod_eq_of_lt (by omega) hlt]
          dsimp [r]
          omega

/-- The concrete bank in the worked example, with a checked lower bound. -/
def twoOfSeven : Pattern 7 := fun t => t.val == 0 || t.val == 2

private theorem seven_budget (d : Nat) (hd : 0 < d) (hle : d ≤ 3) :
    Realizes twoOfSeven (by decide) d ↔ d = 3 := by
  rw [realizes_iff_admissible _ (by decide) hd]
  have hn : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hn with h | h | h <;> subst d
  · constructor
    · rintro ⟨r, h0, _, hstart, h⟩
      have hr := hstart (by decide)
      have he : r = 0 := by omega
      subst r
      have := h 1 (by decide) (by decide) (by decide)
      simp [offset] at this
    · omega
  · constructor
    · rintro ⟨r, h0, _, hstart, h⟩
      have hr := hstart (by decide)
      have he : r = 0 ∨ r = 1 := by omega
      rcases he with rfl | rfl <;>
        have hh := h 1 (by decide) (by decide) (by decide) <;>
        simp [offset] at hh
    · omega
  · refine ⟨fun _ => rfl, fun _ => ⟨1, by decide, by decide, fun _ => by decide, ?_⟩⟩
    intro t ht hf ha
    have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide

theorem twoOfSeven_minimum : Realizes twoOfSeven (by decide) 3 ∧
    ∀ d, 0 < d → Realizes twoOfSeven (by decide) d → 3 ≤ d := by
  refine ⟨(seven_budget 3 (by decide) (by decide)).mpr rfl, fun d hd hr => ?_⟩
  by_cases hle : d ≤ 3
  · have := (seven_budget d hd hle).mp hr
    omega
  · omega

end LeanProofs.Research.ChipStock
