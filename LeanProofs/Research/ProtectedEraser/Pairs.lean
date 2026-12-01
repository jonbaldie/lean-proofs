import LeanProofs.Research.ProtectedEraser.Binary

namespace LeanProofs.Research.ProtectedEraser

open LeanProofs.Results.EraserFork

def pairPrice (x y : Letter) : Nat := if x = y then 8 else 5

def pairBill : List (Letter × Letter) → Nat
  | [] => 0
  | (x, y) :: ps => pairPrice x y + pairBill ps

def pairWord (ps : List (Letter × Letter)) : Word := ps.flatMap fun (x, y) => [x, y]

theorem pair_extension (p : Option Letter) (x y : Letter) :
    ∃ s : Word, s.length = pairPrice x y ∧ AdjFrom p s ∧ Fork s [x, y] := by
  by_cases eq : x = y
  · subst y
    let z := other x
    have ne : z ≠ x := other_ne x
    rw [pairPrice, ite_eq_left rfl]
    by_cases hp : p = some x
    · have hz : p ≠ some z := fun e => ne (Option.some.inj (e.symm.trans hp))
      have ha := alternate_adj z x 8 ne p hz
      refine ⟨alternate z x 8, by simp, ha, adj_weak ha, ?_,
        alternate_erase z x ne 8 (by decide) (by decide)⟩
      exact .tail (Step.sandwich [] [x,z,x,z,x] z x ne)
        (.tail (Step.sandwich [x] [x] z x ne) (.refl _))
    · have ha := alternate_adj x z 8 (Ne.symm ne) p hp
      refine ⟨alternate x z 8, by simp, ha, adj_weak ha, ?_,
        alternate_erase x z (Ne.symm ne) 8 (by decide) (by decide)⟩
      exact .tail (Step.sandwich [x] [x,z,x,z] z x ne)
        (.tail (Step.sandwich [x,x] [] z x ne) (.refl _))
  · rw [pairPrice, ite_eq_right eq]
    by_cases hp : p = some x
    · have hy : p ≠ some y := fun e => eq (Option.some.inj (hp.symm.trans e))
      have ha := alternate_adj y x 5 (Ne.symm eq) p hy
      exact ⟨alternate y x 5, by simp, ha, adj_weak ha,
        .tail (Step.sandwich [] [x,y] y x (Ne.symm eq)) (.refl _),
        alternate_erase y x (Ne.symm eq) 5 (by decide) (by decide)⟩
    · have ha := alternate_adj x y 5 eq p hp
      exact ⟨alternate x y 5, by simp, ha, adj_weak ha,
        .tail (Step.sandwich [x,y] [] x y eq) (.refl _),
        alternate_erase x y eq 5 (by decide) (by decide)⟩

theorem Fits.snoc_pair {t : Word} {n : Nat} (h : Fits t n) (x y : Letter) :
    Fits (t ++ [x, y]) (n + pairPrice x y) := by
  obtain ⟨s, hs, hf⟩ := h
  obtain ⟨u, hu, ha, hg⟩ := pair_extension s.getLast? x y
  exact ⟨s ++ u, by simp only [List.length_append, hu]; omega, hf.join hg ha⟩

theorem Fits.reverse {t : Word} {n : Nat} (h : Fits t n) : Fits t.reverse n := by
  obtain ⟨s, hs, hf⟩ := h
  exact ⟨s.reverse, by simpa using hs, hf.reverse⟩

theorem Fits.cons_pair {t : Word} {n : Nat} (h : Fits t n) (x y : Letter) :
    Fits ([x, y] ++ t) (n + pairPrice x y) := by
  have price : pairPrice y x = pairPrice x y := by simp only [pairPrice, eq_comm (a := y)]
  simpa [price] using (h.reverse.snoc_pair y x).reverse

theorem pairPrice_le (x y : Letter) : pairPrice x y ≤ 8 := by unfold pairPrice; split <;> omega

theorem Fits.left_pairs {t : Word} {n : Nat} (h : Fits t n) (ps : List (Letter × Letter)) :
    Fits (pairWord ps ++ t) (n + pairBill ps) := by
  induction ps with
  | nil => simpa [pairWord, pairBill] using h
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    simpa [pairWord, pairBill, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.cons_pair x y

theorem Fits.right_pairs {t : Word} {n : Nat} (h : Fits t n) (ps : List (Letter × Letter)) :
    Fits (t ++ pairWord ps) (n + pairBill ps) := by
  induction ps generalizing t n with
  | nil => simpa [pairWord, pairBill] using h
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    simpa [pairWord, pairBill, List.append_assoc, Nat.add_assoc] using ih (h.snoc_pair x y)

theorem Fits.around_pairs {t : Word} {n : Nat} (h : Fits t n) (left right : List (Letter × Letter)) :
    Fits (pairWord left ++ t ++ pairWord right) (n + pairBill left + pairBill right) :=
  (h.left_pairs left).right_pairs right

end LeanProofs.Research.ProtectedEraser
