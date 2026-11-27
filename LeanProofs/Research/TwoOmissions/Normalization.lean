import LeanProofs.Research.TwoOmissions.Fibers
import LeanProofs.Research.TwoOmissions.Orbit

namespace TwoOmissions

/-- A binary automaton with arbitrary state labels and arbitrary total letters.
The predicate records the states omitted by the image of the word. -/
def omittedBy (f : S → S) (H : S → Prop) : S → Prop :=
  fun y => ∀ x, f x = y → H x

inductive BinaryReach (f g : S → S) : Nat → (S → Prop) → Prop where
  | start : BinaryReach f g 0 (fun _ => False)
  | first : BinaryReach f g k H → BinaryReach f g (k+1) (omittedBy f H)
  | second : BinaryReach f g k H → BinaryReach f g (k+1) (omittedBy g H)

def BinaryComplete (f g : S → S) :=
  ∀ H : S → Prop, (∃ x, ¬ H x) → ∃ k, BinaryReach f g k H

private theorem swapLetters {f g : S → S} (h : BinaryReach f g k H) : BinaryReach g f k H := by
  induction h with
  | start => exact .start
  | first _ ih => exact .second ih
  | second _ ih => exact .first ih

private theorem surj_of_inj {f : Q n → Q n} (inj : Function.Injective f) :
    Function.Surjective f := by
  classical
  intro y
  apply Classical.byContradiction
  intro h
  have hn : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp fun hxy he => hxy (inj he))
  have ha : (y :: (List.finRange n).map f).Nodup :=
    List.nodup_cons.mpr ⟨fun hy => by
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hy
      exact h ⟨x, hx⟩, hn⟩
  have bound := ha.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  simp at bound
  omega

private theorem inj_of_surj {f : Q n → Q n} (surj : Function.Surjective f) :
    Function.Injective f := by
  let r := fun y => Classical.choose (surj y)
  have hr : ∀ y, f (r y) = y := fun y => Classical.choose_spec (surj y)
  have ri : Function.Injective r := fun _ _ e => by simpa only [hr] using congrArg f e
  have rs := surj_of_inj ri
  intro x y h
  obtain ⟨x', rfl⟩ := rs x
  obtain ⟨y', rfl⟩ := rs y
  exact congrArg r (by simpa only [hr] using h)

private theorem singleton_possible (hn : 3 ≤ n) (hc : BinaryComplete f g) (z : Q n) :
    ∃ k, BinaryReach f g k (one z) := by
  obtain ⟨y, hy, _⟩ := thirdState hn z z
  exact hc _ ⟨y, hy⟩

private theorem hasMissing {f : Q n → Q n} (hf : ¬ Function.Surjective f) :
    ∃ e, ∀ x, f x ≠ e := by
  classical
  apply Classical.byContradiction
  intro h
  apply hf
  intro y
  apply Classical.byContradiction
  intro hy
  exact h ⟨y, fun x hx => hy ⟨x, hx⟩⟩

private theorem oneSurjective {f g : Q n → Q n} (hn : 3 ≤ n) (hc : BinaryComplete f g)
    (hnf : ¬ Function.Surjective f) : Function.Surjective g := by
  apply Classical.byContradiction
  intro hng
  obtain ⟨e, he⟩ := hasMissing hnf
  obtain ⟨d, hd⟩ := hasMissing hng
  obtain ⟨z, hze, hzd⟩ := thirdState hn e d
  obtain ⟨k, h⟩ := singleton_possible hn hc z
  generalize hH : one z = H at h
  cases h with
  | start => exact (congrFun hH z).mp rfl
  | first => exact hze (((congrFun hH e).mpr (fun x hx => (he x hx).elim)).symm)
  | second => exact hzd (((congrFun hH d).mpr (fun x hx => (hd x hx).elim)).symm)

private theorem notBothSurjective {f g : Q n → Q n} (hn : 3 ≤ n) (hc : BinaryComplete f g)
    (hf : Function.Surjective f) : ¬ Function.Surjective g := by
  intro hg
  let z : Q n := ⟨0, by omega⟩
  obtain ⟨k, h⟩ := singleton_possible hn hc z
  have allEmpty : ∀ {k H}, BinaryReach f g k H → ∀ x, ¬ H x := by
    intro k H hr
    induction hr with
    | start => exact fun _ h => h
    | first _ ih =>
      intro y hy
      obtain ⟨x, hx⟩ := hf y
      exact ih x (hy x hx)
    | second _ ih =>
      intro y hy
      obtain ⟨x, hx⟩ := hg y
      exact ih x (hy x hx)
  exact allEmpty h z rfl

private theorem orbit_inj {b : Q n → Q n} (hb : Function.Injective b) (i : Nat) :
    Function.Injective (fun x => iter b x i) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih => exact fun _ _ h => ih (hb h)

private theorem singleton_trace {a b : Q n → Q n} (hb : Function.Surjective b)
    (h : BinaryReach a b k H) :
    (∀ x, ¬ H x) ∨ ∃ i, ∀ e, (∀ x, a x ≠ e) → H (iter b e i) := by
  induction h with
  | start => exact .inl (fun _ h => h)
  | first => exact .inr ⟨0, fun _ he x hx => (he x hx).elim⟩
  | second _ ih =>
    rcases ih with hempty | ⟨i, hi⟩
    · left
      intro y hy
      obtain ⟨x, hx⟩ := hb y
      exact hempty x (hy x hx)
    · right
      refine ⟨i+1, fun e he x hx => ?_⟩
      exact inj_of_surj hb hx ▸ hi e he

private theorem orbit_full {a b : Q n → Q n} (hn : 3 ≤ n) (hc : BinaryComplete a b)
    (hb : Function.Surjective b) (e : Q n) (he : ∀ x, a x ≠ e) :
    (∀ y, ∃ i, iter b e i = y) ∧ (∀ y, y ≠ e → ∃ x, a x = y) := by
  have trace : ∀ y, ∃ i, ∀ d, (∀ x, a x ≠ d) → iter b d i = y := by
    intro y
    obtain ⟨_, h⟩ := singleton_possible hn hc y
    rcases singleton_trace hb h with hf | ⟨i, hi⟩
    · exact (hf y rfl).elim
    · exact ⟨i, hi⟩
  constructor
  · intro y
    obtain ⟨i, hi⟩ := trace y
    exact ⟨i, hi e he⟩
  · intro y hy
    apply Classical.byContradiction
    intro h
    obtain ⟨i, hi⟩ := trace e
    exact hy (orbit_inj (inj_of_surj hb) i ((hi y (fun x hx => h ⟨x, hx⟩)).trans (hi e he).symm))

private theorem omitted_relabel {L : T → S} (inj : Function.Injective L) (surj : Function.Surjective L)
    (f : S → S) (a : T → T) (hf : ∀ x, L (a x) = f (L x)) (H : S → Prop) :
    (fun y => omittedBy f H (L y)) = omittedBy a (fun y => H (L y)) := by
  funext y
  apply propext
  constructor
  · intro h z hz
    exact h (L z) ((hf z).symm.trans (congrArg L hz))
  · intro h w hw
    obtain ⟨z, rfl⟩ := surj w
    exact h z (inj ((hf z).trans hw))

private theorem pullReach {L : T → S} (inj : Function.Injective L) (surj : Function.Surjective L)
    {f g : S → S} {a b : T → T} (hf : ∀ x, L (a x) = f (L x)) (hg : ∀ x, L (b x) = g (L x))
    (h : BinaryReach f g k H) : BinaryReach a b k (fun y => H (L y)) := by
  induction h with
  | start => exact .start
  | first _ ih =>
      rw [omitted_relabel inj surj f a hf]
      exact .first ih
  | second _ ih =>
      rw [omitted_relabel inj surj g b hg]
      exact .second ih

theorem normalizedBinaryReach (A : Automaton n) {k H} :
    BinaryReach A.a (fun x => rot x 1) k H ↔ Reach A k H := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | first _ ih => exact .a ih
    | second _ ih => exact .b ih
  · intro h
    induction h with
    | start => exact .start
    | a _ ih => exact .first ih
    | b _ ih => exact .second ih

private theorem relabelReach {a b : Q n → Q n} {A : Automaton n}
    (L : Q n → Q n) (inj : Function.Injective L) (surj : Function.Surjective L)
    (ha : ∀ x, L (A.a x) = a (L x)) (hb : ∀ x, L (rot x 1) = b (L x)) :
    ∀ k H, BinaryReach a b k H ↔ Reach A k (fun x => H (L x)) := by
  let R := fun x => Classical.choose (surj x)
  have hr : ∀ x, L (R x) = x := fun x => Classical.choose_spec (surj x)
  have hl : ∀ x, R (L x) = x := fun x => inj (hr _)
  have ri : Function.Injective R := fun _ _ he => by simpa only [hr] using congrArg L he
  have rs : Function.Surjective R := fun x => ⟨_, hl x⟩
  intro k H
  rw [← normalizedBinaryReach]
  constructor
  · exact pullReach inj surj ha hb
  · intro h
    have fa : ∀ x, R (a x) = A.a (R x) := fun x => inj (by rw [hr, ha, hr])
    have fb : ∀ x, R (b x) = rot (R x) 1 := fun x => inj (by rw [hr, hb, hr])
    simpa only [hr] using pullReach ri rs fa fb h

/-- A binary automaton on the original state labels admits an exact-length
presentation on the cycle, possibly interchanging the names of its letters. -/
def CyclePresentation (a b : Q n → Q n) : Prop :=
  ∃ (A : Automaton n) (label : Q n → Q n),
    Function.Injective label ∧ Function.Surjective label ∧
    ∀ k H, BinaryReach a b k H ↔ Reach A k (fun x => H (label x))

private theorem presentationFromLabels {a b : Q n → Q n} (e : Q n)
    (he : ∀ x, a x ≠ e) (hfull : ∀ y, y ≠ e → ∃ x, a x = y)
    (L : Q n → Q n) (inj : Function.Injective L) (surj : Function.Surjective L)
    (atZero : ∀ i : Q n, i.val = 0 → L i = e) (hb : ∀ i, L (rot i 1) = b (L i)) :
    CyclePresentation a b := by
  let z : Q n := ⟨0, Nat.zero_lt_of_lt e.isLt⟩
  let R := fun x => Classical.choose (surj x)
  have hr : ∀ x, L (R x) = x := fun x => Classical.choose_spec (surj x)
  let f := fun x => R (a (L x))
  have hf : ∀ x, L (f x) = a (L x) := fun x => hr _
  have miss : ∀ x, f x ≠ z := fun x hx =>
    he _ ((hf x).symm.trans ((congrArg L hx).trans (atZero z rfl)))
  have onto : ∀ y, y ≠ z → ∃ x, f x = y := by
    intro y hy
    have hy' : L y ≠ e := fun ey => hy (inj (ey.trans (atZero z rfl).symm))
    obtain ⟨w, hw⟩ := hfull (L y) hy'
    obtain ⟨x, rfl⟩ := surj w
    exact ⟨x, inj ((hf _).trans hw)⟩
  obtain ⟨p, q, t, hpq, dup, single⟩ := defectOneFibers f z miss onto
  let A : Automaton n := ⟨f, p, q, t, hpq, fun x hx => miss x (Fin.ext hx), dup,
    fun y hy => single y (fun h => hy (congrArg Fin.val h))⟩
  exact ⟨A, L, inj, surj, relabelReach (A := A) L inj surj hf hb⟩

private theorem orderedPresentation {a b : Q n → Q n} (hn : 3 ≤ n)
    (hc : BinaryComplete a b) (hna : ¬ Function.Surjective a) (hb : Function.Surjective b) :
    CyclePresentation a b := by
  obtain ⟨e, he⟩ := hasMissing hna
  obtain ⟨hvisit, hfull⟩ := orbit_full hn hc hb e he
  obtain ⟨L, hi, hs, hzero, hrot⟩ := orbitLabels b e hb hvisit
  exact presentationFromLabels e he hfull L (fun _ _ => hi _ _) hs hzero hrot

/-- Every completely reachable binary automaton with at least three states
admits cyclic coordinates preserving the length of each reaching word. -/
theorem binary_normalize {a b : Q n → Q n} (hn : 3 ≤ n) (hc : BinaryComplete a b) :
    ∃ (A : Automaton n) (label : Q n → Q n),
      Function.Injective label ∧ Function.Surjective label ∧ Complete A ∧
      ∀ k H, BinaryReach a b k H ↔ Reach A k (fun x => H (label x)) := by
  have presentation : CyclePresentation a b := by
    by_cases ha : Function.Surjective a
    · have hc' : BinaryComplete b a := by
        intro H hH
        obtain ⟨k, hk⟩ := hc H hH
        exact ⟨k, swapLetters hk⟩
      obtain ⟨A, L, hi, hs, h⟩ := orderedPresentation hn hc' (notBothSurjective hn hc ha) ha
      exact ⟨A, L, hi, hs, fun k H => (Iff.intro swapLetters swapLetters).trans (h k H)⟩
    · exact orderedPresentation hn hc ha (oneSurjective hn hc ha)
  obtain ⟨A, L, hi, hs, h⟩ := presentation
  refine ⟨A, L, hi, hs, ?_, h⟩
  intro G nonfull
  let R := fun z => Classical.choose (hs z)
  have hR : ∀ i, R (L i) = i := fun i => hi (Classical.choose_spec (hs (L i)))
  obtain ⟨x, hx⟩ := nonfull
  have ne : ¬ G (R (L x)) := by simpa only [hR] using hx
  obtain ⟨k, hk⟩ := hc (fun z => G (R z)) ⟨L x, ne⟩
  exact ⟨k, by simpa only [hR] using (h k _).mp hk⟩

/-- Run the letters from left to right. False selects the first letter. -/
def runWord (a b : S → S) (w : List Bool) (x : S) : S :=
  w.foldl (fun z c => if c then b z else a z) x

def wordHoles (a b : S → S) (w : List Bool) (y : S) : Prop :=
  ∀ x, runWord a b w x ≠ y

private theorem holesAppend (a b : S → S) (w : List Bool) (c : Bool) :
    wordHoles a b (w ++ [c]) = omittedBy (if c then b else a) (wordHoles a b w) := by
  funext y
  apply propext
  have append (x : S) :
      runWord a b (w ++ [c]) x = (if c then b else a) (runWord a b w x) := by
    cases c <;> simp [runWord, List.foldl_append]
  constructor
  · intro h z hz x hx
    exact h x ((append x).trans ((congrArg _ hx).trans hz))
  · intro h x hx
    exact h _ ((append x).symm.trans hx) x rfl

private theorem holesNil (a b : S → S) : wordHoles a b [] = (fun _ => False) := by
  funext y
  exact propext ⟨fun h => h y rfl, False.elim⟩

/-- The inductive relation counts ordinary binary words and describes exactly
the complement of their image on the full state set. -/
theorem binaryReach_iff_word {a b : S → S} {k H} :
    BinaryReach a b k H ↔ ∃ w : List Bool, w.length = k ∧ H = wordHoles a b w := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[], rfl, (holesNil _ _).symm⟩
    | first _ ih =>
      obtain ⟨w, rfl, rfl⟩ := ih
      exact ⟨w++[false], by simp, (holesAppend a b w false).symm⟩
    | second _ ih =>
      obtain ⟨w, rfl, rfl⟩ := ih
      exact ⟨w++[true], by simp, (holesAppend a b w true).symm⟩
  · rintro ⟨w, rfl, rfl⟩
    have go (v : List Bool) : BinaryReach a b v.reverse.length (wordHoles a b v.reverse) := by
      induction v with
      | nil => rw [List.reverse_nil, holesNil]; exact .start
      | cons c cs ih =>
        rw [List.reverse_cons, holesAppend, List.length_append]
        cases c
        · exact .first ih
        · exact .second ih
    simpa only [List.reverse_reverse] using go w.reverse

end TwoOmissions
