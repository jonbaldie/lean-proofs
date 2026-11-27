import LeanProofs.Research.UniversalEraser.Finite
import LeanProofs.Research.UniversalEraser.Lower
import LeanProofs.Research.UniversalEraser.WindowShape

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

private def earlySingle (w : Word) (x : Letter) : Bool :=
  (List.range 6).any fun i => w[i]? == some x && reaches (w.take i) []

private theorem earlySingle_of_ends {s : Word} {x : Letter} {i : Nat} (hi : i ≤ 5)
    (h : Ends s [x] i) : earlySingle (s.take 6) x := by
  obtain ⟨pre, post, rfl, rfl, erase⟩ := Ends.snoc_iff (t := []) |>.mp h
  apply List.any_eq_true.mpr
  refine ⟨pre.length, List.mem_range.mpr (by omega), ?_⟩
  simp [show pre.length < 6 by omega, List.take_take,
    Nat.min_eq_left (show pre.length ≤ 6 by omega), reaches_iff, erase]

private theorem adj_take (s : Word) (n : Nat) (prev : Option Letter) (h : AdjFrom prev s) :
    AdjFrom prev (s.take n) := by
  cases n with
  | zero => simp [AdjFrom]
  | succ n =>
    cases s with
    | nil => trivial
    | cons x xs => exact ⟨h.1, adj_take xs n (some x) h.2⟩

local instance rigidityForallDec {P : Letter → Prop} [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P .a ∧ P .b ∧ P .c)
    ⟨fun ⟨ha,hb,hc⟩ x => by cases x <;> assumption, fun h => ⟨h .a,h .b,h .c⟩⟩

private theorem first_six :
    ∀ x₀ x₁ x₂ x₃ x₄ x₅ : Letter,
      let w := [x₀,x₁,x₂,x₃,x₄,x₅]
      AdjFrom none w → (∀ x, earlySingle w x) →
        (x₀ = x₂ ∧ x₁ = x₃ ∧ x₀ = x₄ ∧ x₀ ≠ x₁ ∧ x₀ ≠ x₅ ∧ x₁ ≠ x₅) := by
  simp [AdjFrom]
  intro x₀ x₁
  cases x₀ <;> cases x₁ <;> decide +kernel

/-- If all singletons have a survivor in the first six positions, those letters are
    an alternating five-letter block followed by the third letter. -/
theorem first_tight_block {s : Word} (adj : AdjFrom none s)
    (early : ∀ x : Letter, ∃ i ≤ 5, Ends s [x] i) :
    ∃ x y t, s.take 6 = [x,y,x,y,x,t] ∧ x ≠ y ∧ x ≠ t ∧ y ≠ t := by
  obtain ⟨z, delayed⟩ := first_endpoint_bound s adj
  obtain ⟨i, hi, endpoint⟩ := early z
  have low := delayed i endpoint
  obtain ⟨pre, post, hlen, hs, _⟩ := (Ends.snoc_iff (t := [])).mp endpoint
  have six : 6 ≤ s.length := by simp [hs]; omega
  have ha := adj_take s 6 none adj
  have he (x₀ : Letter) : earlySingle (s.take 6) x₀ := by
    obtain ⟨j,hj,x₄⟩ := early x₀
    exact earlySingle_of_ends hj x₄
  have len : (s.take 6).length = 6 := by simp [Nat.min_eq_left six]
  generalize s.take 6 = w at ha he len ⊢
  match w with
  | [x₀,x₁,x₂,x₃,x₄,x₅] =>
    obtain ⟨rfl,rfl,rfl,ab,af,bf⟩ := first_six x₀ x₁ x₂ x₃ x₄ x₅ ha he
    exact ⟨_,_,_,rfl,ab,af,bf⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp at len

/-- A cut of length `5*n+4` carries a window every five letters from each end. -/
structure TightCut (s : Word) (n : Nat) : Prop where
  length_eq : s.length = 5*n+4
  forward : ∀ i, i+3 ≤ n → TightWindow s (5*i)
  backward : ∀ i, i+3 ≤ n → TightWindow s.reverse (5*i)

def startLetter (s : Word) (i : Nat) : Letter := s[5*i]?.getD .a

private theorem choose_third {x y t : Letter} (xy : x ≠ y) (xt : x ≠ t) (yt : y ≠ t) :
    choose (some x) y = t := by
  cases x <;> cases y <;> cases t <;> simp_all [choose]

/-- The overlap with the reverse window fixes the four letters following the block
    start. The next start is the unique letter different from the last two starts. -/
theorem tight_interior_block {s : Word} {n i : Nat} (cut : TightCut s n)
    (lo : 3 ≤ i) (hi : i+3 ≤ n) :
    ∃ x y t, s[5*(i-1)]? = some y ∧ s[5*i]? = some x ∧
      s[5*i+1]? = some y ∧ s[5*i+2]? = some x ∧ s[5*i+3]? = some y ∧
      s[5*i+4]? = some x ∧ s[5*(i+1)]? = some t ∧
      x ≠ y ∧ x ≠ t ∧ y ≠ t := by
  obtain ⟨x,y,z,t,h₀,h₁,h₂,h₃,h₄,h₅,xy,xt,yt,_⟩ := cut.forward i hi
  obtain ⟨u,_,_,_,prev,_,_,_,prev₄,_⟩ := cut.forward (i-1) (by omega)
  obtain ⟨v,r,_,_,rev₀,rev₁,_,rev₃,rev₄,_⟩ := cut.backward (n-i) (by omega)
  have len := cut.length_eq
  rw [List.getElem?_reverse (by omega), show s.length-1-5*(n-i) = 5*i+3 by omega] at rev₀
  rw [List.getElem?_reverse (by omega), show s.length-1-(5*(n-i)+1) = 5*i+2 by omega] at rev₁
  rw [List.getElem?_reverse (by omega), show s.length-1-(5*(n-i)+3) = 5*i by omega] at rev₃
  rw [List.getElem?_reverse (by omega), show s.length-1-(5*(n-i)+4) = 5*(i-1)+4 by omega] at rev₄
  obtain rfl : v = y := Option.some.inj (rev₀.symm.trans h₃)
  obtain rfl : u = v := Option.some.inj (prev₄.symm.trans rev₄)
  obtain rfl : r = x := Option.some.inj (rev₃.symm.trans h₀)
  exact ⟨_,_,_,prev,h₀,h₁,rev₁,h₃,h₄,by simpa [Nat.mul_add] using h₅,xy,xt,yt⟩

private theorem next_start {s : Word} {n i : Nat} (cut : TightCut s n)
    (lo : 3 ≤ i) (hi : i+3 ≤ n) :
    startLetter s (i-1) ≠ startLetter s i ∧
      startLetter s (i+1) = choose (some (startLetter s i)) (startLetter s (i-1)) := by
  obtain ⟨x,y,t,hp,h,_,_,_,_,ht,xy,xt,yt⟩ := tight_interior_block cut lo hi
  simp only [startLetter,hp,h,ht,Option.getD_some]
  exact ⟨Ne.symm xy, (choose_third xy xt yt).symm⟩

/-- Three successive five-letter blocks return to the same starting letter. -/
theorem tight_starts_periodic {s : Word} {n i : Nat} (cut : TightCut s n)
    (lo : 2 ≤ i) (hi : i+5 ≤ n) : startLetter s (i+3) = startLetter s i := by
  obtain ⟨ne,ha⟩ := next_start (i := i+1) cut (by omega) (by omega)
  obtain ⟨_,hb⟩ := next_start (i := i+2) cut (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at ha ne
  rw [show i+2-1 = i+1 by omega,ha] at hb
  rw [hb]
  generalize startLetter s i = x at ne ⊢
  generalize startLetter s (i+1) = y at ne ⊢
  cases x <;> cases y <;> simp_all [choose]

/-- Every interior letter repeats after fifteen positions wherever both blocks
    and their preceding starts are fixed by overlapping windows. -/
theorem tight_interior_periodic {s : Word} {n i r : Nat} (cut : TightCut s n)
    (lo : 3 ≤ i) (hi : i+6 ≤ n) (offset : r < 5) :
    s[5*(i+3)+r]? = s[5*i+r]? := by
  obtain ⟨x,y,_,hp,h₀,h₁,h₂,h₃,h₄,_⟩ := tight_interior_block (i := i) cut lo (by omega)
  obtain ⟨v,u,_,hq,k₀,k₁,k₂,k₃,k₄,_⟩ := tight_interior_block (i := i+3) cut (by omega) hi
  have aeq := tight_starts_periodic (i := i) cut (by omega) (by omega)
  have beq := tight_starts_periodic (i := i-1) cut (by omega) (by omega)
  rw [show i-1+3 = i+3-1 by omega] at beq
  simp only [startLetter,hp,hq,h₀,k₀,Option.getD_some] at aeq beq
  obtain rfl := aeq
  obtain rfl := beq
  obtain rfl | rfl | rfl | rfl | rfl : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  all_goals simp_all

end LeanProofs.Research.UniversalEraser
