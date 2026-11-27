import LeanProofs.Research.UniversalEraser.Lower
import LeanProofs.Research.UniversalEraser.WindowShape

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

private theorem extension_offsets {s t : Word} {p i : Nat} {x : Letter}
    (ha : AdjFrom none s) (hp : Ends s t p) (least : ∀ k, Ends s t k → p ≤ k)
    (hi : Ends s (t ++ [x]) i) (small : i ≤ p + 5) :
    i = p+1 ∨ (i = p+3 ∧ s[p+2]? = s[p]?) ∨
    (i = p+4 ∧ (s[p+3]? = s[p]? ∨ s[p+1]? = s[p+3]?)) ∨
    (i = p+5 ∧ s[p+4]? = s[p]?) := by
  obtain ⟨pre, post, ts, y, len, e, rfl, keep⟩ := hp
  have old : Ends s (ts ++ [y]) p := Ends.snoc_iff.mpr ⟨_, _, len, e, keep⟩
  obtain ⟨k, hk, h⟩ := short_transition ha least hi small
  have lower := least k hk
  have same : s[k]? = s[p]? := hk.letter_at.trans old.letter_at.symm
  have skip : k ≠ p+1 := by
    rintro rfl
    exact adj_index ha _ old.letter_at hk.letter_at
  rcases h with rfl | ⟨rfl, pal⟩
  · rcases (by omega : k = p ∨ k = p+2 ∨ k = p+3 ∨ k = p+4) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, same⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl same⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, same⟩))
  · obtain rfl : k = p := by omega
    exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr pal⟩))

private theorem extension_after {s t : Word} {p i : Nat} {x : Letter}
    (ha : AdjFrom none s) (hp : Ends s t p) (least : ∀ k, Ends s t k → p ≤ k)
    (hi : Ends s (t ++ [x]) i) : p < i ∧ i ≠ p+2 := by
  by_cases h : i ≤ p+5
  · rcases extension_offsets ha hp least hi h with h | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  · omega

set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 4096

local instance windowForallDec {P : Letter → Prop} [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P .a ∧ P .b ∧ P .c) ⟨fun ⟨ha, hb, hc⟩ x => by cases x <;> assumption,
    fun h => ⟨h .a, h .b, h .c⟩⟩

private abbrev canFollow (a b c d e f x : Letter) : Prop :=
  x = b ∨ (c = a ∧ x = d) ∨ ((d = a ∨ b = d) ∧ x = e) ∨ (e = a ∧ x = f)

private theorem six_letters (a b c d e f : Letter)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hde : d ≠ e) (hef : e ≠ f)
    (all : ∀ x, canFollow a b c d e f x) :
    d = b ∧ e = a ∧ a ≠ f ∧ b ≠ f ∧ (c = a ∨ c = f) := by
  have cover : ∀ a b c d e f : Letter, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ f →
      canFollow a b c d e f .a → canFollow a b c d e f .b → canFollow a b c d e f .c →
      d = b ∧ e = a ∧ a ≠ f ∧ b ≠ f ∧ (c = a ∨ c = f) := by
    unfold canFollow
    decide +kernel
  exact cover _ _ _ _ _ _ hab hbc hcd hde hef (all .a) (all .b) (all .c)

/-- Fitting every one-letter extension by offset five determines the six source letters. -/
theorem tight_window_of_extensions {s t : Word} {p : Nat}
    (ha : AdjFrom none s) (hp : Ends s t p) (least : ∀ k, Ends s t k → p ≤ k)
    (all : ∀ x : Letter, ∃ i, Ends s (t ++ [x]) i ∧ i ≤ p+5) : TightWindow s p := by
  obtain ⟨x, hx⟩ := endpoint_increment ha hp least
  obtain ⟨i, hi, small⟩ := all x
  obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi.letter_at
  have h5 : p+5 < s.length := by have := hx i hi; omega
  let u (k : Nat) := s[p+k]?.getD .a
  have atU (k : Nat) (hk : k ≤ 5) : s[p+k]? = some (u k) := by
    dsimp [u]
    rw [List.getElem?_eq_getElem (show p+k < s.length by omega)]
    rfl
  have adj (k : Nat) (hk : k < 5) : u k ≠ u (k+1) := by
    intro he
    apply adj_index ha (p+k) (atU k (by omega))
    exact (atU (k+1) (by omega)).trans (congrArg some he.symm)
  have possible (y : Letter) : canFollow (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) y := by
    obtain ⟨j, hj, hsmall⟩ := all y
    have letter := hj.letter_at
    rcases extension_offsets ha hp least hj hsmall with rfl | ⟨rfl, old⟩ | ⟨rfl, old⟩ | ⟨rfl, old⟩
    · exact Or.inl (Option.some.inj (letter.symm.trans (atU 1 (by decide))))
    · exact Or.inr (Or.inl ⟨Option.some.inj ((atU 2 (by decide)).symm.trans (old.trans (atU 0 (by decide)))),
        Option.some.inj (letter.symm.trans (atU 3 (by decide)))⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨?_, Option.some.inj (letter.symm.trans (atU 4 (by decide)))⟩))
      rcases old with o | o
      · exact Or.inl (Option.some.inj ((atU 3 (by decide)).symm.trans (o.trans (atU 0 (by decide)))))
      · exact Or.inr (Option.some.inj ((atU 1 (by decide)).symm.trans (o.trans (atU 3 (by decide)))))
    · exact Or.inr (Or.inr (Or.inr ⟨Option.some.inj ((atU 4 (by decide)).symm.trans (old.trans (atU 0 (by decide)))),
        Option.some.inj (letter.symm.trans (atU 5 (by decide)))⟩))
  obtain ⟨hb, he, haf, hbf, hc⟩ := six_letters _ _ _ _ _ _ (adj 0 (by decide)) (adj 1 (by decide))
    (adj 2 (by decide)) (adj 3 (by decide)) (adj 4 (by decide)) possible
  exact ⟨u 0, u 1, u 2, u 5, atU 0 (by decide), atU 1 (by decide), atU 2 (by decide),
    hb ▸ atU 3 (by decide), he ▸ atU 4 (by decide), atU 5 (by decide), adj 0 (by decide),
    haf, hbf, hc⟩


/-- Each middle letter has a single position compatible with both open embeddings. -/
def MiddleFits (s t v : Word) : Prop :=
  ∀ x : Letter, ∃ i, Ends s (t ++ [x]) i ∧ Ends s.reverse (v ++ [x]) (s.length - 1 - i) ∧
    i < s.length

theorem window_separation {s t v : Word} {p q : Nat}
    (ha : AdjFrom none s) (hra : AdjFrom none s.reverse)
    (hp : Ends s t p) (least : ∀ k, Ends s t k → p ≤ k)
    (hq : Ends s.reverse v q) (rleast : ∀ k, Ends s.reverse v k → q ≤ k)
    (fit : MiddleFits s t v) : p + q + 8 ≤ s.length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨hard, late⟩ := endpoint_increment ha hp least
  obtain ⟨i, hi, ri, il⟩ := fit hard
  have ⟨after, _⟩ := extension_after hra hq rleast ri
  have := late i hi
  have all (z : Letter) : ∃ k, Ends s (t ++ [z]) k ∧ k ≤ p+5 := by
    obtain ⟨k, hk, rk, kl⟩ := fit z
    have ⟨strict,_⟩ := extension_after hra hq rleast rk
    exact ⟨k, hk, by omega⟩
  obtain ⟨x,y,z,last, _, one, _, three, _, five, xy, xl, _, _⟩ :=
    tight_window_of_extensions ha hp least all
  obtain ⟨j,hj,rj,jl⟩ := fit x
  have ⟨strict,skip⟩ := extension_after hra hq rleast rj
  have letter := hj.letter_at
  rcases extension_offsets ha hp least hj (by omega) with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact xy (Option.some.inj (letter.symm.trans one))
  · exact xy (Option.some.inj (letter.symm.trans three))
  · omega
  · exact xl (Option.some.inj (letter.symm.trans five))

theorem window_seven_loose {s t v : Word} {p q : Nat}
    (ha : AdjFrom none s) (hra : AdjFrom none s.reverse)
    (hp : Ends s t p) (least : ∀ k, Ends s t k → p ≤ k)
    (hq : Ends s.reverse v q) (rleast : ∀ k, Ends s.reverse v k → q ≤ k)
    (fit : MiddleFits s t v) (eq : s.length = p + q + 8) :
    ∃ x : Letter, ∀ i, Ends s (t ++ [x]) i → p+6 ≤ i := by
  apply Classical.byContradiction
  intro none
  have all (z : Letter) : ∃ k, Ends s (t ++ [z]) k ∧ k ≤ p+5 := by
    apply Classical.byContradiction
    intro no
    exact none ⟨z, fun k hk => Nat.le_of_not_gt fun h => no ⟨k, hk, by omega⟩⟩
  obtain ⟨x,y,z,last, _, one, _, three, four, five, _, xl, yl, _⟩ :=
    tight_window_of_extensions ha hp least all
  obtain ⟨j,hj,rj,jl⟩ := fit last
  have ⟨strict,skip⟩ := extension_after hra hq rleast rj
  have letter := hj.letter_at
  have short : j ≤ p+5 := by
    have diff : j ≠ p+6 := by
      rintro rfl
      exact adj_index ha (p+5) five letter
    omega
  rcases extension_offsets ha hp least hj short with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact yl (Option.some.inj (one.symm.trans letter))
  · exact yl (Option.some.inj (three.symm.trans letter))
  · exact xl (Option.some.inj (four.symm.trans letter))
  · omega

end LeanProofs.Research.UniversalEraser
