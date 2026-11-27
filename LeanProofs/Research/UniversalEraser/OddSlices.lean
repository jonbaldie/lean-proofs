import LeanProofs.Research.UniversalEraser.Templates

namespace LeanProofs.Research.UniversalEraser.Odd

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

private theorem slice {f : Int → Letter} {start n k l : Nat} (h : k+l ≤ n) :
    ((readLetters f start n).drop k).take l = readLetters f ((start+k : Nat) : Int) l := by
  apply List.ext_getElem (by simp; omega)
  intro i hi hj
  simp [readLetters, Int.add_assoc]

private theorem read_congr {f g : Int → Letter} {a b : Int} {l : Nat}
    (h : ∀ i : Nat, i < l → f (a+i) = g (b+i)) : readLetters f a l = readLetters g b l := by
  unfold readLetters
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem template_init (alt variant : Bool) {n : Nat} (hn : 7 ≤ n) :
    (template alt variant n).take 25 = readLetters (normalLetter alt) 0 25 := by
  have h := slice (f := templateLetter alt variant n) (start := 0) (k := 0)
    (l := 25) (n := 5*n+4) (by omega)
  simp only [List.drop_zero, Nat.zero_add, Int.natCast_zero] at h
  refine h.trans (read_congr fun i hi => ?_)
  simp [templateLetter, show ¬ 5*(n:Int)-10 ≤ (i:Int) by omega]

private theorem normal_congr (alt : Bool) {i j : Int} (lo : 10 ≤ i) (lo' : 10 ≤ j)
    (phase : i % 15 = j % 15) : normalLetter alt i = normalLetter alt j := by
  cases alt
  · simp [normalLetter, period, phase]
  · have phase' : (i-10)%15 = (j-10)%15 := by omega
    simp [normalLetter, lo, lo', phase']

theorem template_mid (alt variant : Bool) {n k : Nat} (hk : 4 ≤ k) (hn : k < n-3) :
    ((template alt variant n).drop (5*k-5)).take 15 =
      readLetters (normalLetter alt) (5*(3+((k%3 : Nat):Int))-5) 15 := by
  refine (slice (f := templateLetter alt variant n) (start := 0) (n := 5*n+4) (by omega)).trans ?_
  apply read_congr
  intro i hi
  have away : ¬ 5*(n:Int)-10 ≤ ((0+(5*k-5) : Nat):Int)+i := by omega
  simp only [templateLetter, decide_eq_false away, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  apply normal_congr alt <;> omega

private theorem end_phase (alt variant : Bool) {n : Nat} (hn : 7 ≤ n) {i : Nat} (hi : i < 24) :
    templateLetter alt variant n (5*(n:Int)-20+i) =
    templateLetter alt variant (6+n%3) (5*(6+((n%3 : Nat):Int))-20+i) := by
  let r := n%3
  let m := 6+r
  have phase {d : Int} (hd : -20 ≤ d) :
      normalLetter alt (5*(n:Int)+d) = normalLetter alt (5*(m:Int)+d) := by
    apply normal_congr alt <;> (try dsimp [m,r]) <;> omega
  change templateLetter alt variant n _ = templateLetter alt variant m _
  have offset : 5*(6+((n%3:Nat):Int))-20+i = 5*(m:Int)-20+i := by dsimp [m,r]
  rw [offset]
  unfold templateLetter
  have range : (5*(n:Int)-10 ≤ 5*n-20+i) ↔ (5*(m:Int)-10 ≤ 5*m-20+i) := by omega
  simp only [range]
  split
  · have h0 := phase (d := -10) (by decide)
    have h1 := phase (d := -9) (by decide)
    have h5 := phase (d := -5) (by decide)
    simp only [show 5*(n:Int)-10 = 5*n + (-10) by omega,
      show 5*(m:Int)-10 = 5*m+(-10) by omega,
      show 5*(n:Int)+(-10)+1=5*n+(-9) by omega, show 5*(m:Int)+(-10)+1=5*m+(-9) by omega,
      show 5*(n:Int)+(-10)+5=5*n+(-5) by omega, show 5*(m:Int)+(-10)+5=5*m+(-5) by omega,
      show 5*(n:Int)-20+i-(5*n+(-10)) = 5*m-20+i-(5*m+(-10)) by omega, h0, h1, h5]
  · simpa only [show 5*(n:Int)-20+i=5*n+(i-20) by omega,
      show 5*(m:Int)-20+i=5*m+(i-20) by omega] using phase (d := i-20) (by omega)

theorem template_end (alt variant : Bool) {n : Nat} (hn : 7 ≤ n) :
    (template alt variant n).drop (5*(n-3)-5) =
      readLetters (templateLetter alt variant (6+n%3)) (5*(6+((n%3 : Nat):Int))-20) 24 := by
  have len : ((template alt variant n).drop (5*(n-3)-5)).length = 24 := by simp; omega
  rw [← List.take_of_length_le (i := 24) (Nat.le_of_eq len)]
  refine (slice (f := templateLetter alt variant n) (start := 0) (n := 5*n+4) (by omega)).trans ?_
  apply read_congr
  intro i hi
  rw [show ((0+(5*(n-3)-5):Nat):Int) = 5*(n:Int)-20 by omega]
  exact end_phase alt variant hn hi


private theorem normal_ne (alt : Bool) (i : Int) (nonneg : 0 ≤ i) :
    normalLetter alt i ≠ normalLetter alt (i+1) := by
  have check : ∀ (a : Bool) (j : Fin 25),
      normalLetter a j.val ≠ normalLetter a ((j.val:Int)+1) := by decide
  by_cases small : i < 10
  · let j : Fin 25 := ⟨i.toNat, by omega⟩
    have same : (j.val:Int) = i := by dsimp [j]; omega
    simpa only [same] using check alt j
  · let j : Fin 25 := ⟨(10 + (i-10)%15).toNat, by omega⟩
    have eq : (j.val:Int) = 10+(i-10)%15 := by dsimp [j]; omega
    rw [normal_congr alt (j := j.val) (by omega) (by omega) (by omega),
      normal_congr alt (i := i+1) (j := (j.val:Int)+1) (by omega) (by omega) (by omega)]
    exact check alt j

private theorem adj_of_pairs (w : Word)
    (h : ∀ (i : Nat) (hi : i+1 < w.length),
       w[i]'(by omega) ≠ w[i+1]'hi) : AdjFrom none w := by
  induction w with
  | nil => trivial
  | cons x rest ih =>
    refine ⟨Or.inl rfl, ?_⟩
    cases rest with
    | nil => trivial
    | cons y more =>
      have ne : x ≠ y := h 0 (by simp)
      have tail := ih (fun k hk => h (k+1) (by simp at hk ⊢; omega))
      exact ⟨Or.inr fun eq => ne (Option.some.inj eq), tail.2⟩

theorem template_adj (alt variant : Bool) {n : Nat} (size : 5 ≤ n) (odd : n%2=1) :
    AdjFrom none (template alt variant n) := by
  apply adj_of_pairs
  intro i hi
  simp only [template_length] at hi
  simp only [template, readLetters, List.getElem_map, List.getElem_range, Int.zero_add, Int.natCast_add,
    Int.natCast_one]
  by_cases small : n = 5
  · subst n
    have check : ∀ (a v : Bool) (j : Fin 28),
        templateLetter a v 5 j.val ≠ templateLetter a v 5 ((j.val:Int)+1) := by decide
    exact check alt variant ⟨i, by omega⟩
  have hn : 7 ≤ n := by omega
  by_cases mid : (i:Int)+1 < 5*(n:Int)-10
  · simp only [templateLetter, decide_eq_false (show ¬ 5*(n:Int)-10 ≤ (i:Int) by omega),
      decide_eq_false (show ¬ 5*(n:Int)-10 ≤ (i:Int)+1 by omega), Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    exact normal_ne alt i (by omega)
  · let j : Fin 23 := ⟨i-(5*n-20), by omega⟩
    have eq : 5*(n:Int)-20+j.val = (i:Int) := by dsimp [j]; omega
    have a := end_phase alt variant hn (i := j.val) (by omega)
    have b := end_phase alt variant hn (i := j.val+1) (by omega)
    rw [eq] at a
    rw [Int.natCast_add, Int.natCast_one, ← Int.add_assoc, eq] at b
    rw [a, b, ← Int.add_assoc]
    have check : ∀ (a v : Bool) (r : Fin 3) (pos : Fin 23),
        let off := 5*(6+(r.val:Int))-20+pos.val
        templateLetter a v (6+r.val) off ≠ templateLetter a v (6+r.val) (off+1) := by decide
    exact check alt variant ⟨n%3, by omega⟩ j


private theorem letter_at {alt variant : Bool} {n i : Nat} (hi : i < 5*n+4) :
    (template alt variant n)[i]? = some (templateLetter alt variant n i) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [template,readLetters]

/-- The fixed first six letters determine the alphabet map. The eleventh index determines
    the continuation and the final twenty-four letters distinguish its two endings. -/
theorem template_orbits {n : Nat} (size : 5 ≤ n) (odd : n%2=1) {alt variant otherAlt otherVariant : Bool}
    {f : Letter → Letter} (eq : (template alt variant n).map f = template otherAlt otherVariant n) :
    alt = otherAlt ∧ variant = otherVariant ∧ ∀ x, f x = x := by
  have front (i : Fin 12) : f (normalLetter alt i.val) = normalLetter otherAlt i.val := by
    have h := congrArg (fun w : Word => w[i.val]?) eq
    simp only [List.getElem?_map, letter_at (show i.val < 5*n+4 by omega), Option.map_some] at h
    simpa [templateLetter, show ¬5*(n:Int)-10 ≤ (i.val:Int) by omega] using h
  have fixed : ∀ x : Letter, f x = x := by
    intro x
    cases x
    · cases alt <;> cases otherAlt <;> exact front 0
    · cases alt <;> cases otherAlt <;> exact front 1
    · cases alt <;> cases otherAlt <;> exact front 5
  have identify := front 11
  rw [fixed] at identify
  have sameAlt : alt = otherAlt := by
    cases alt <;> cases otherAlt <;> first | rfl | contradiction
  subst otherAlt
  refine ⟨rfl, ?_, fixed⟩
  have same : template alt variant n = template alt otherVariant n := by
    simpa only [List.map_congr_left (f := f) (g := id) (fun x _ => fixed x), List.map_id] using eq
  by_cases five : n = 5
  · subst n
    cases alt <;> cases variant <;> cases otherVariant <;> first | rfl | contradiction
  have hn : 7 ≤ n := by omega
  have tail := congrArg (List.drop (5*(n-3)-5)) same
  rw [template_end alt variant hn,template_end alt otherVariant hn] at tail
  have test : ∀ (a : Bool) (r : Fin 3),
      readLetters (templateLetter a false (6+r.val)) (5*(6+(r.val:Int))-20) 24 ≠
      readLetters (templateLetter a true (6+r.val)) (5*(6+(r.val:Int))-20) 24 := by decide
  have diff := test alt ⟨n%3,by omega⟩
  cases variant <;> cases otherVariant <;> first | rfl | exact False.elim (diff tail) | exact False.elim (diff tail.symm)

end LeanProofs.Research.UniversalEraser.Odd
