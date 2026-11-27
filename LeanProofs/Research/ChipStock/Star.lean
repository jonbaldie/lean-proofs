import LeanProofs.Research.ChipStock.Residues
import LeanProofs.Research.ChipStock.Dynamics.Proof

namespace LeanProofs.Research.ChipStock

open LeanProofs.Research.ChipFiringStar

private theorem phases_reduced (f : Forbidden) (x : Item) (hx : x ∈ f.items) : x.2 < x.1 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  split
  · exact Nat.mod_lt _ (Nat.zero_lt_of_lt f.bounded)
  · exact List.mem_range.mp hq

private theorem compiled_reduced (fs : List Forbidden) (x : Item) (hx : x ∈ compile fs) : x.2 < x.1 := by
  obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp hx
  exact phases_reduced f x hf

def compiledStar (fs : List Forbidden) : Star (compile fs).length where
  period i := (compile fs)[i].1
  phase i := (compile fs)[i].2
  positive i := Nat.zero_lt_of_lt (compiled_reduced fs _ (List.getElem_mem i.isLt))
  reduced i := compiled_reduced fs _ (List.getElem_mem i.isLt)

theorem profile_compiled (fs : List Forbidden) (t : Nat) :
    (compiledStar fs).profile t = stock (compile fs) t := by
  unfold Star.profile Star.residue compiledStar stock
  let l := compile fs
  change ((List.finRange l.length).map fun i => (l[i].2 + t) % l[i].1).sum =
    (l.map fun x => (t + x.2) % x.1).sum
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [Nat.add_comm]

def hubStock (fs : List Forbidden) := (compile fs).length + cap fs - ((compiledStar fs).profile 0 + 1)

private theorem hubStock_spec (fs : List Forbidden) (hne : fs ≠ []) :
    (hubStock fs : Int) + ((compiledStar fs).profile 0 : Int) =
      ((compile fs).length : Int) + (cap fs : Int) - 1 := by
  have hcap := stock_bound fs 0
  rw [← profile_compiled] at hcap
  have hlen : 0 < (compile fs).length := by
    rw [compile_length]
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have := f.bounded
      simp only [List.map_cons, List.sum_cons]
      omega
  unfold hubStock
  omega

theorem stable_iff_avoids (fs : List Forbidden) (hne : fs ≠ []) :
    (∃ w, (compiledStar fs).Terminal (hubStock fs) w) ↔ ∃ t, Avoids fs t := by
  rw [Star.terminal_iff_exists_hit (hubStock_spec fs hne)]
  simp only [profile_compiled, hits_iff]

theorem terminal_hub_count_iff (fs : List Forbidden) (hne : fs ≠ []) (t : Nat) :
    (∃ w, (compiledStar fs).Terminal (hubStock fs) w ∧ w.count none = t) ↔
      Avoids fs t ∧ ∀ s < t, ¬ Avoids fs s := by
  rw [Star.terminal_count_iff_firstCrossing (hubStock_spec fs hne)]
  simp only [Star.FirstCrossing, profile_compiled, hits_iff, ← Nat.not_le]

theorem exact_last_hub_count (rs : List Forbidden)
    (hc : rs.Pairwise (fun a b => a.period.Coprime b.period))
    (hl : ∀ f ∈ rs, f.residue = f.period - 1) (hne : compileMatches rs ≠ []) (t : Nat) :
    (∃ w, (compiledStar (compileMatches rs)).Terminal (hubStock (compileMatches rs)) w ∧
      w.count none = t) ↔ t = periodProduct rs - 1 := by
  have hm := last_matches rs hl
  have hb : periodProduct rs - 1 < periodProduct rs := by have := periodProduct_pos rs; omega
  obtain ⟨u, _, _, hu⟩ := crt rs hc
  have hlast := hu _ hb hm
  rw [terminal_hub_count_iff _ hne]
  simp only [← hits_iff, hits_matches_iff]
  constructor
  · rintro ⟨ht, hmin⟩
    have hle : t ≤ periodProduct rs - 1 := by
      by_cases h : periodProduct rs - 1 < t
      · exact False.elim (hmin _ h hm)
      · omega
    exact (hu _ (by omega) ht).trans hlast.symm
  · rintro rfl
    refine ⟨hm, fun s hs hsm => ?_⟩
    have he := (hu _ (by omega) hsm).trans hlast.symm
    omega

end LeanProofs.Research.ChipStock
