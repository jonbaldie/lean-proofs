import LeanProofs.Research.RestrictedOverlap.Sync

namespace RestrictedOverlap

/-- Forbidden overlap lengths, quantified over ordered pairs including equal words. -/
def OverlapFree (t₁ t₂ n : Nat) (C : Word q → Bool) : Prop :=
  ∀ a b : Word q, a.length = n → b.length = n → C a = true → C b = true →
  ∀ t, t₁ ≤ t → t ≤ t₂ → a.drop (n-t) = b.take t → False

theorem safe_iff_overlapFree (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ n) (C : Word q → Bool) :
    Safe (List.range' (n-t₂) (t₂-t₁+1)) n C ↔ OverlapFree t₁ t₂ n C := by
  have mem (d : Nat) : d ∈ List.range' (n-t₂) (t₂-t₁+1) ↔ n-t₂ ≤ d ∧ d ≤ n-t₁ := by
    rw [List.mem_range']
    simp only [Nat.one_mul]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro h
      exact ⟨d-(n-t₂), by omega, by omega⟩
  constructor
  · intro h a b ha hb hCa hCb t hlo hhi he
    let s := a ++ b.drop t
    have hs : s.length = n+(n-t) := by simp [s, ha, hb]
    have hleft : s.take n = a := by rw [← ha]; exact List.take_append_length
    have hright : s.drop (n-t) = b := by
      simp [s, List.drop_append_of_le_length (show n-t ≤ a.length by omega), he]
    apply h s (n-t) ((mem _).mpr (by omega)) (by omega) (hleft ▸ hCa)
    simpa [hright, List.take_of_length_le (show b.length ≤ n by omega)] using hCb
  · intro h s d hd hs hCa hCb
    have hdm := (mem d).mp hd
    have hlen₁ : n ≤ s.length := by omega
    have hlen₂ : n ≤ s.length-d := by omega
    apply h (s.take n) ((s.drop d).take n) (by simp [Nat.min_eq_left hlen₁])
      (by simp [Nat.min_eq_left hlen₂]) hCa hCb (n-d) (by omega) (by omega)
    simp [show n-(n-d) = d by omega, List.drop_take, List.take_take,
      Nat.min_eq_left (show n-d ≤ n by omega)]

private theorem safe_single_shift {q n d : Nat} {C : Word q → Bool}
    (h : (words q (n+d)).all
      (fun w => !(C (w.take n) && C ((w.drop d).take n))) = true) :
    Safe [d] n C := by
  intro s e he hlen hs ht
  simp only [List.mem_singleton] at he
  subst e
  have hmem : s.take (n+d) ∈ words q (n+d) := by
    simp [Nat.min_eq_left hlen]
  have hw := List.all_eq_true.mp h _ hmem
  simp [List.take_take, List.drop_take, Nat.min_eq_left (show n ≤ n+d by omega),
    hs, ht] at hw

theorem safe_prefix_extension {C : Word q → Bool} (h : Safe D n C) (r : Nat) :
    Safe D (n+r) (fun w => C (w.take n)) := by
  intro s d hd hlen hs ht
  apply h s d hd (by omega)
  · simpa [List.take_take, Nat.min_eq_left (show n ≤ n+r by omega)] using hs
  · simpa [List.take_take, Nat.min_eq_left (show n ≤ n+r by omega)] using ht

private theorem size_prefix_extension (q n r : Nat) (C : Word q → Bool) :
    size q (n+r) (fun w => C (w.take n)) = q^r * size q n C := by
  have H := size_padded q n r 0 (Nat.zero_le _) C
  simpa [padded, Function.comp_def] using (show size q (n+r) (fun w => C ((w.drop 0).take n)) = _ from H)

def starts01 (w : Word 2) : Bool := w.take 2 == [0, 1]

theorem starts01_family (r : Nat) :
    Safe [1] (2+r) starts01 ∧ size 2 (2+r) starts01 = 2^r := by
  let C (w : Word 2) : Bool := w == [0, 1]
  have hc : Safe [1] 2 C := safe_single_shift (by decide)
  refine ⟨safe_prefix_extension hc r, ?_⟩
  have hsize : size 2 2 C = 1 := by decide
  change size 2 (2+r) (fun w => C (w.take 2)) = _
  simpa [hsize] using size_prefix_extension 2 2 r C

/-- Proposition 2 claims a strict inequality, so equality already contradicts it at n=3. -/
theorem stanovnik_counterexamples (r : Nat) :
    Safe [1] (3+r) starts01 ∧ 2^(3+r) ≤ (3+r+1) * size 2 (3+r) starts01 := by
  have ⟨hc, hn⟩ := starts01_family (1+r)
  rw [show 2+(1+r) = 3+r by omega] at hc hn
  refine ⟨hc, ?_⟩
  rw [hn, Nat.pow_add, Nat.pow_add]
  have h : 4 * (2^1 * 2^r) ≤ (3+r+1) * (2^1 * 2^r) :=
    Nat.mul_le_mul_right _ (by omega)
  simpa [← Nat.mul_assoc] using h

def sixWords : List (Word 2) :=
  [[0,0,0,1], [0,1,0,0], [0,1,0,1], [0,1,1,1], [1,1,0,0], [1,1,0,1]]

def startsWithSix (w : Word 2) : Bool := sixWords.contains (w.take 4)

/-- The six-word witness extends by an arbitrary suffix, keeping density 3/8. -/
theorem blackburn_counterexamples (r : Nat) :
    Safe [1] (4+r) startsWithSix ∧
    size 2 (4+r) startsWithSix = 6*2^r ∧
    2^(4+r) < 3 * size 2 (4+r) startsWithSix := by
  let C := sixWords.contains
  have hc : Safe [1] 4 C := safe_single_shift (by decide)
  have hn : size 2 4 C = 6 := by decide
  have hs : size 2 (4+r) startsWithSix = 6*2^r := by
    change size 2 (4+r) (fun w => C (w.take 4)) = _
    simpa [hn, Nat.mul_comm] using size_prefix_extension 2 4 r C
  refine ⟨safe_prefix_extension hc r, hs, ?_⟩
  rw [hs, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))

private theorem last_overlap {n q : Nat} (hn : 1 ≤ n) {C : Word q → Bool} (hs : Safe [1] n C) :
    OverlapFree (n-1) (n-1) n C := by
  apply (safe_iff_overlapFree (Nat.le_refl _) (by omega) C).mp
  simpa [show n-(n-1) = 1 by omega] using hs

/-- The actual Proposition 2 denominator, including its floor, at t₁=t₂=n−1. -/
theorem stanovnik_published_denominator {n : Nat} (hn : 3 ≤ n) :
    n ≤ 2*(n-1) ∧ 2*(n-1) < 2*n ∧ OverlapFree (n-1) (n-1) n starts01 ∧
    2^n ≤ ((2*n-(n-1))/(n-(n-1))) * size 2 n starts01 := by
  obtain ⟨hs, h⟩ := stanovnik_counterexamples (n-3)
  rw [show 3+(n-3)=n by omega] at hs h
  refine ⟨by omega, by omega, last_overlap (by omega) hs, ?_⟩
  simpa [show 2*n-(n-1)=n+1 by omega, show n-(n-1)=1 by omega] using h

/-- The actual Theorem II.1 denominator at k=n−1. -/
theorem blackburn_published_denominator {n : Nat} (hn : 4 ≤ n) :
    OverlapFree (n-1) (n-1) n startsWithSix ∧
    2^n < (2*n-2*(n-1)+1) * size 2 n startsWithSix := by
  obtain ⟨hs, _, h⟩ := blackburn_counterexamples (n-4)
  rw [show 4+(n-4)=n by omega] at hs h
  exact ⟨last_overlap (by omega) hs, by simpa [show 2*n-2*(n-1)+1=3 by omega] using h⟩

/-- The unbordered word consisting of one marker followed by zeros can lose its
marker under either of two right shifts. The plain overlap converse then fails. -/
theorem safe_but_ambiguous {B L n : Nat} (hL : 2 ≤ L) (hB : L ≤ B) (hn : B < n) :
    ∃ C : Word 2 → Bool, Safe (List.range' 1 B) n C ∧ ¬ Identifies B L n C := by
  let marker : Word 2 := 1 :: List.replicate (n-1) 0
  let C (w : Word 2) := w == marker
  have hm : marker.length = n := by simp [marker]; omega
  refine ⟨C, ?_, ?_⟩
  · intro s d hd _ hs ht
    obtain ⟨r,hr,rfl⟩ := List.mem_range'.mp hd
    simp only [Nat.one_mul] at *
    have e₁ := congrArg (fun u : Word 2 => u[1+r]?) (eq_of_beq hs)
    have e₂ := congrArg (fun u : Word 2 => u[0]?) (eq_of_beq ht)
    have a : s[1+r]? = some 0 := by
      simpa [marker, List.getElem?_take_of_lt (show r+1 < n by omega),
        Nat.add_comm 1 r, List.getElem?_replicate_of_lt (show r < n-1 by omega)] using e₁
    have b : s[1+r]? = some 1 := by
      simpa [marker, List.getElem?_take_of_lt (show 0 < n by omega), List.getElem?_drop] using e₂
    rw [a] at b
    contradiction
  · intro id
    let y : Word 2 := List.replicate n 0
    have hy : y.length = n := by simp [y]
    have obs (r : Nat) (hr : r+1 ≤ L) : Possible L n (L-(r+1)) C y := by
      apply (possible_iff_shift (by decide) hy (by omega) (by omega) C).mpr
      refine ⟨marker,hm,by simp [C],?_⟩
      simp [Nat.sub_le, show L-(L-(r+1)) = r+1 by omega, RightShift, hm, marker,
        y, List.take_replicate, List.drop_replicate, Nat.min_eq_left (show n-1-r ≤ n by omega),
        show n-(r+1) = n-1-r by omega]
    exact id y (L-2) (L-1) (by omega) (by omega) (obs 1 (by omega)) (obs 0 (by omega))

end RestrictedOverlap
