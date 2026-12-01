import LeanProofs.Research.ProtectedEraser.Minimum

namespace LeanProofs.Research.ProtectedEraser

open LeanProofs.Results.EraserFork

def alternate (x y : Letter) : Nat → Word
  | 0 => []
  | n + 1 => x :: alternate y x n

@[simp] theorem alternate_length (x y : Letter) (n : Nat) : (alternate x y n).length = n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp [alternate, ih]

theorem alternate_adj (x y : Letter) (n : Nat) (hne : x ≠ y) (p : Option Letter)
    (hp : p ≠ some x) : AdjFrom p (alternate x y n) := by
  induction n generalizing x y p with
  | zero => trivial
  | succ n ih =>
    exact ⟨Or.inr hp, ih y x (Ne.symm hne) (some x) (fun e => hne (Option.some.inj e))⟩

private theorem alternate_split (x y : Letter) (m n : Nat) :
    alternate x y (m + n) = alternate x y m ++
      (if m % 2 = 0 then alternate x y n else alternate y x n) := by
  induction m generalizing x y with
  | zero => simp [alternate]
  | succ m ih =>
    rw [Nat.succ_add, alternate, ih, alternate]
    by_cases h : m % 2 = 0
    · simp [h, show (m + 1) % 2 ≠ 0 by omega]
    · simp [h, show (m + 1) % 2 = 0 by omega]

private theorem alt_three (x y : Letter) (ne : x ≠ y) : Steps [x,y,x] [] :=
  .tail (Step.sandwich [] [] x y ne) (.refl [])

private theorem alt_five (x y : Letter) (ne : x ≠ y) : Steps (alternate x y 5) [] :=
  .tail (Step.sandwich [x] [x] y x (Ne.symm ne)) (.tail (Step.pair [] [] x) (.refl []))

private theorem alternate_erase_odd (x y : Letter) (ne : x ≠ y) :
    ∀ n, 3 ≤ n → n % 2 = 1 → Steps (alternate x y n) [] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ge odd
    by_cases h3 : n = 3
    · subst n; exact alt_three x y ne
    by_cases h5 : n = 5
    · subst n; exact alt_five x y ne
    let m := n - 4
    have eq : n = (m + 2) + 2 := by dsimp [m]; omega
    have hm : m % 2 = 1 := by dsimp [m]; omega
    have er := ih m (by dsimp [m]; omega) (by dsimp [m]; omega) hm
    rw [eq]
    change Steps ([x,y] ++ alternate x y (m + 2)) []
    rw [alternate_split, ite_eq_right (by omega : m % 2 ≠ 0), ← List.append_assoc]
    exact (er.context [x,y] [y,x]).trans
      (.tail (Step.pair [x] [x] y) (.tail (Step.pair [] [] x) (.refl [])))

theorem alternate_erase (x y : Letter) (ne : x ≠ y) (n : Nat)
    (ge : 3 ≤ n) (not4 : n ≠ 4) : Steps (alternate x y n) [] := by
  by_cases odd : n % 2 = 1
  · exact alternate_erase_odd x y ne n ge odd
  · have eq : n = (n - 3) + 3 := by omega
    conv in alternate x y n => rw [eq]
    change Steps ([x,y,x] ++ alternate y x (n - 3)) []
    exact .tail (Step.sandwich [] _ x y ne)
      (alternate_erase_odd y x (Ne.symm ne) _ (by omega) (by omega))

def InPalette (x y : Letter) (w : Word) : Prop := ∀ z ∈ w, z = x ∨ z = y

private theorem alternate_keep (t : Word) (x y : Letter) (ne : x ≠ y) (ht : InPalette x y t) :
    Steps (alternate x y (1 + t.length + 3 * repeatsAfter x t)) (x :: t) := by
  induction t generalizing x y with
  | nil => exact .refl _
  | cons z zs ih =>
    rcases ht z (by simp) with eq | eq
    · subst z
      have he : 1 + (x :: zs).length + 3 * repeatsAfter x (x :: zs) =
          (1 + zs.length + 3 * repeatsAfter x zs) + 4 := by
        simp [repeatsAfter]
        omega
      rw [he]
      exact .tail (Step.sandwich [x] _ y x (Ne.symm ne))
        (by simpa using (ih x y ne (fun w hw => ht w (List.mem_cons_of_mem _ hw))).context [x] [])
    · subst z
      have he : 1 + (y :: zs).length + 3 * repeatsAfter x (y :: zs) =
          (1 + zs.length + 3 * repeatsAfter y zs) + 1 := by
        simp only [List.length_cons, repeatsAfter, ite_eq_right ne]; omega
      rw [he]
      simpa [alternate] using
        (ih y x (Ne.symm ne) (fun w hw => (ht w (List.mem_cons_of_mem _ hw)).symm)).context [x] []

def binaryCost (t : Word) : Nat :=
  let m := t.length + 3 * repeats t
  if m = 1 then 6 else if m = 2 ∨ m = 4 then m + 3 else m

theorem empty_optimal : Optimal [] 0 := ⟨⟨[], by decide, ⟨trivial, .refl _, .refl _⟩⟩, by simp⟩

theorem singleton_optimal (x : Letter) : Optimal [x] 6 := by
  obtain ⟨s, len, adj, erase, keep⟩ := local_six_is_sharp x
  exact ⟨⟨s, by omega, ⟨adj, keep, erase⟩⟩, fun u hu => local_lower_bound u x hu.adj hu.erase hu.keep⟩

theorem binary_optimal {t : Word} {p q : Letter} (ne : p ≠ q) (palette : InPalette p q t) :
    Optimal t (binaryCost t) := by
  cases t with
  | nil => exact empty_optimal
  | cons x xs =>
    let m := (x :: xs).length + 3 * repeats (x :: xs)
    change Optimal (x :: xs) (if m = 1 then 6 else if m = 2 ∨ m = 4 then m + 3 else m)
    have len : (x :: xs).length ≤ m := Nat.le_add_right ..
    by_cases one : m = 1
    · have hnil : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst xs
      exact singleton_optimal x
    have enough : 2 ≤ m := by simp only [List.length_cons] at len; omega
    obtain ⟨y, hxy, hpal⟩ : ∃ y, x ≠ y ∧ InPalette x y xs := by
      rcases palette x (by simp) with rfl | rfl
      · exact ⟨q, ne, fun z hz => palette z (List.mem_cons_of_mem _ hz)⟩
      · exact ⟨p, Ne.symm ne, fun z hz => (palette z (List.mem_cons_of_mem _ hz)).symm⟩
    have keep : Steps (alternate x y m) (x :: xs) := by
      dsimp only [m, repeats]
      simpa only [List.length_cons, Nat.add_comm xs.length 1] using alternate_keep xs x y hxy hpal
    simp only [ite_eq_right one]
    by_cases exc : m = 2 ∨ m = 4
    · rw [ite_eq_left exc]
      constructor
      · refine ⟨alternate y x (m + 3), by simp, alternate_adj y x _ (Ne.symm hxy) none (by simp), ?_, ?_⟩
        · exact .tail (Step.sandwich [] _ y x (Ne.symm hxy)) keep
        · exact alternate_erase y x (Ne.symm hxy) _ (by omega) (by omega)
      · intro s hf
        have bound := run_lower_bound hf.adj hf.keep
        change m ≤ s.length at bound
        have notEq : s.length ≠ m := by
          obtain ⟨_, no2, no4⟩ := protected_erase_small hf.adj hf.erase
          omega
        cases hf.keep with
        | refl => simp only [List.length_cons] at *; omega
        | tail step rest =>
          have loss := protected_step_length hf.adj step
          have remaining := steps_length rest
          have hm : m = (x :: xs).length + 3 * repeats (x :: xs) := rfl
          have hl : 2 ≤ (x :: xs).length := by
            cases xs with
            | nil => exact False.elim (one rfl)
            | cons => simp
          omega
    · rw [ite_eq_right exc]
      exact ⟨⟨alternate x y m, by simp, alternate_adj x y _ hxy none (by simp), keep,
        alternate_erase x y hxy _ (by omega) (by omega)⟩, fun _ hf => run_lower_bound hf.adj hf.keep⟩

end LeanProofs.Research.ProtectedEraser
