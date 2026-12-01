import LeanProofs.Research.LaminatedGauge.Gap
import LeanProofs.Research.LaminatedGauge.Attain

namespace LeanProofs.LaminatedGauge

/-- A closed integer band of width one for every complementary reading. -/
def UnitBands (P : Plan n L) : Prop :=
  ∀ p, ∃ b : Int, (P p).lower = some b ∧ (P p).upper = some (b+1)

/-- A maximum, not just an upper bound. Infeasible records have no entrance maximum. -/
def EntranceMaximum (P : Plan n (L+1)) (v : Rat) : Prop :=
  (∃ x, Feasible P.rows x ∧ x (0,0) = v) ∧
    (∀ y, Feasible P.rows y → y (0,0) ≤ v)

theorem coordinate_noPeak (P : Plan n L) (p : Cell n L) : NoPeak P.rows (fun x => x p) := by
  intro x v l r hl hr _ _
  simp only [move, reverse]
  by_cases h : 0 ≤ v p
  · exact Or.inr (by have := Rat.mul_nonneg (Rat.le_of_lt hr) h; grind)
  · exact Or.inl (by
      have hn : 0 ≤ -v p := by grind
      have := Rat.mul_nonneg (Rat.le_of_lt hl) hn
      grind)

/-- Upper inclusion for arbitrary integer bands, including one-sided and absent observations. -/
theorem entranceMaximum_mem {P : Plan n (L+1)} {v : Rat} (hn : 0 < n)
    (h : EntranceMaximum P v) : Spectrum n (L+1) v := by
  obtain ⟨⟨x,hx,hxv⟩, hu⟩ := h
  obtain ⟨y,⟨hy,d,hd, hg⟩, hxy⟩ := grid_dominates P hn (coordinate_noPeak P (0,0)) hx
  have hey : y (0,0) = v := by have := hu y hy; grind
  rw [← hey]
  exact ⟨P.box hy _,d,hd,hg _⟩

/-- Reverse inclusion: even records with both bounds and unit width realize every value. -/
theorem entranceMaximum_realize {v : Rat} (hv : Spectrum n (L+1) v) :
    ∃ P : Plan n (L+1), UnitBands P ∧ EntranceMaximum P v := by
  obtain ⟨⟨hv0,hv1⟩,d,hd,⟨z,hz⟩⟩ := hv
  have hdp := hd.pos
  have hdn := Rat.natCast_pos.mpr hdp
  have hz0 : 0 ≤ z := Rat.intCast_le_intCast.mp (by
    simpa [← hz] using Rat.mul_nonneg (Rat.le_of_lt hdn) hv0)
  have hzd : z ≤ (d : Int) := Rat.intCast_le_intCast.mp (by
    rw [Rat.intCast_natCast, ← hz]
    simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hv1 (Rat.le_of_lt hdn))
  let m := z.toNat
  have hm : m ≤ d := by omega
  have he : v = (m : Rat) / (d : Rat) := by
    calc
      v = ((d : Rat) * v) / (d : Rat) := by
        rw [Rat.mul_comm, Rat.mul_div_cancel (Rat.ne_of_gt hdn)]
      _ = (m : Rat) / (d : Rat) := by
        rw [hz]
        have hmz : (m : Rat) = (z : Rat) := by
          change (z.toNat : Rat) = (z : Rat)
          rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hz0]
        rw [hmz]
  obtain ⟨fs, hlen, hf, hprod⟩ := hd
  let k (r : Fin (L+1)) := fs[r.val]'(by omega)
  have hfs : List.ofFn k = fs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      rw [List.getElem_ofFn]
  have hkp : (List.ofFn k).prod = d := hfs ▸ hprod
  have hk (r : Fin (L+1)) : 1 ≤ k r ∧ k r ≤ n := hf _ (List.getElem_mem (by omega))
  obtain ⟨P,x,hP,hx,hxe,hxu⟩ := entranceMaximum_attain k hk m (hkp ▸ hm)
  refine ⟨P,hP,⟨x,hx,?_⟩,?_⟩
  · simpa only [he, hkp] using hxe
  · intro y hy
    simpa only [he, hkp] using hxu y hy

/-- The exact spectrum is unchanged if every inspection band must have width one. -/
theorem entrance_spectrum {v : Rat} (hn : 0 < n) :
    (∃ P : Plan n (L+1), EntranceMaximum P v) ↔ Spectrum n (L+1) v := by
  constructor
  · rintro ⟨P,hP⟩
    exact entranceMaximum_mem hn hP
  · intro h
    obtain ⟨P,_,hp⟩ := entranceMaximum_realize h
    exact ⟨P,hp⟩

/-- Sharp separation between distinct maxima of equally sized open arrays. -/
theorem entrance_resolution {n L : Nat} (hn : 2 ≤ n) :
    let gap : Rat := 1 / (((n * (n-1))^(L+1) : Nat) : Rat)
    (∀ {P Q : Plan n (L+1)} {u v}, EntranceMaximum P u → EntranceMaximum Q v →
      u < v → gap ≤ v-u) ∧
    ∃ (P Q : Plan n (L+1)) (u v : Rat), UnitBands P ∧ UnitBands Q ∧
      EntranceMaximum P u ∧ EntranceMaximum Q v ∧ u < v ∧ v-u = gap := by
  have hn' : 0 < n := by omega
  dsimp
  constructor
  · intro P Q u v hu hv huv
    exact spectrum_gap_lower_bound hn (entranceMaximum_mem hn' hu) (entranceMaximum_mem hn' hv) huv
  · obtain ⟨u,v,hu,hv,hlt,he⟩ := spectrum_gap_attained (L := L+1) hn
    obtain ⟨P,hP,hu'⟩ := entranceMaximum_realize hu
    obtain ⟨Q,hQ,hv'⟩ := entranceMaximum_realize hv
    exact ⟨P,Q,u,v,hP,hQ,hu',hv',hlt,he⟩

/-- An absolute error strictly below half the gap identifies a reported maximum.
At or above half the gap, two width-one records have a shared report. -/
theorem entrance_reports {n L : Nat} (hn : 2 ≤ n) (ε : Rat) :
    let gap : Rat := 1 / (((n * (n-1))^(L+1) : Nat) : Rat)
    (2*ε < gap ↔ ∀ {P Q : Plan n (L+1)} {u v t},
      EntranceMaximum P u → EntranceMaximum Q v →
      (t-ε ≤ u ∧ u ≤ t+ε) → (t-ε ≤ v ∧ v ≤ t+ε) → u = v) := by
  dsimp
  constructor
  · intro h P Q u v t hu hv htu htv
    have hn' : 0 < n := by omega
    exact spectrum_eq_of_common_report hn (entranceMaximum_mem hn' hu)
      (entranceMaximum_mem hn' hv) h htu htv
  · intro h
    apply Classical.byContradiction
    intro hn'
    obtain ⟨P,Q,u,v,_,_,hu,hv,hlt,he⟩ := (entrance_resolution (L := L) hn).2
    let t := (u+v)/2
    have h1 : t-ε ≤ u ∧ u ≤ t+ε := by dsimp [t]; grind
    have h2 : t-ε ≤ v ∧ v ≤ t+ε := by dsimp [t]; grind
    exact (Rat.ne_of_lt hlt) (h hu hv h1 h2)

end LeanProofs.LaminatedGauge
