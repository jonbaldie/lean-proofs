import LeanProofs.Results.MajorityMask.Proof

namespace LeanProofs.Results.MajorityMask

abbrev Point := Nat × Nat

def inTriangle (n : Nat) (p : Point) : Prop := p.1 ≤ p.2 ∧ p.2 ≤ n

def offset (p : Point) : Nat := if p.1 ≠ 0 then 0 else if p.2 ≠ 0 then 1 else 2

def down (p : Point) : Point := (p.1 - 1, p.2 - 1)

def block (o : Nat) : List Bool := [o == 0, o == 1, o == 2]

def word : Nat → Point → List Bool
  | 0, _ => []
  | n + 1, p => block (offset p) ++ word n (down p)

private theorem offset_lt (p : Point) : offset p < 3 := by
  unfold offset
  split <;> first | decide | (split <;> decide)

private theorem down_mem {n : Nat} {p : Point} (h : inTriangle (n + 1) p) :
    inTriangle n (down p) := by
  rcases p with ⟨a,b⟩; simp [inTriangle, down] at *; omega

private theorem offset_mono (p : Point) : offset p ≤ offset (down p) := by
  rcases p with ⟨a,b⟩
  simp only [offset, down]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [ha, hb]
    · by_cases hd : b - 1 = 0 <;> simp [ha, hb, hd]
  · simp [ha]

private theorem quiet_tail (h : quiet (a :: b :: c :: xs)) : quiet xs := by
  match xs with
  | [] | [_] | [_,_] => trivial
  | _ :: _ :: _ :: _ => exact h.2.2.2

private theorem first_block {a b : Nat} (ha : a < 3) (hb : b < 3) (xs : List Bool) :
    quiet (block a ++ block b ++ xs) ↔ a ≤ b ∧ quiet (block b ++ xs) := by
  have ea : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have eb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ea with rfl | rfl | rfl <;> rcases eb with rfl | rfl | rfl <;>
    simp [quiet, block, bit]

private theorem block_data {o : Nat} (h : o < 3) (xs : List Bool) :
    quiet (block o) ∧ ones (block o ++ xs) = 1 + ones xs := by
  have e : o = 0 ∨ o = 1 ∨ o = 2 := by omega
  rcases e with rfl | rfl | rfl <;> simp [quiet, block, ones, bit]

theorem word_saturated (n : Nat) (p : Point) (h : inTriangle n p) :
    quiet (word n p) ∧ (word n p).length = 3*n ∧ ones (word n p) = n := by
  induction n generalizing p with
  | zero => simp [word, quiet, ones]
  | succ n ih =>
    obtain ⟨hq, hl, hw⟩ := ih _ (down_mem h)
    have hdata := block_data (offset_lt p) (word n (down p))
    refine ⟨?_, ?_, ?_⟩
    · cases n with
      | zero => simpa [word] using hdata.1
      | succ k =>
        rw [word, word, ← List.append_assoc, first_block (offset_lt _) (offset_lt _)]
        exact ⟨offset_mono p, hq⟩
    · simp [word, block, hl]; omega
    · rw [word, hdata.2, hw]; omega

private theorem identify_block {a b c : Bool} (hs : bit a + bit b + bit c = 1) :
    ∃ o < 3, [a,b,c] = block o := by
  cases a <;> cases b <;> cases c <;> simp [bit] at hs <;>
    first | exact ⟨0, by decide, rfl⟩ | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩

private theorem prepend_point (n : Nat) (p : Point) (o : Nat)
    (hp : inTriangle n p) (ho : o < 3) (hm : 0 < n → o ≤ offset p) :
    ∃ q, inTriangle (n+1) q ∧ offset q = o ∧ down q = p := by
  rcases p with ⟨a,b⟩
  have e : o = 0 ∨ o = 1 ∨ o = 2 := by omega
  simp only [inTriangle] at hp
  rcases e with rfl | rfl | rfl
  · exact ⟨(a+1,b+1), by simp [inTriangle]; omega, by simp [offset], by simp [down]⟩
  · have ha : a = 0 := by
      by_cases ha : a = 0
      · exact ha
      · have ht := hm (by omega); simp [offset, ha] at ht
    exact ⟨(0,b+1), by simp [inTriangle]; omega, by simp [offset], by simp [down, ha]⟩
  · have hz : a = 0 ∧ b = 0 := by
      by_cases hb : b = 0
      · omega
      · have hm' := hm (by omega)
        by_cases ha : a = 0 <;> simp [offset, ha, hb] at hm'
    exact ⟨(0,0), by simp [inTriangle], by simp [offset], by simp [down, hz.1, hz.2]⟩

theorem saturated_word (n : Nat) (xs : List Bool) (hq : quiet xs)
    (hl : xs.length = 3*n) (hw : ones xs = n) :
    ∃ p, inTriangle n p ∧ xs = word n p := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨(0,0), by simp [inTriangle], by simp [word, this]⟩
  | succ n ih =>
    match xs with
    | [] | [_] | [_,_] => simp at hl <;> omega
    | a :: b :: c :: ys =>
      have hyt : quiet ys := quiet_tail hq
      have hyl : ys.length = 3*n := by simp at hl; omega
      have hb := bound_of_length ys n hyt hyl
      have ho : bit a + bit b + bit c = 1 := by
        have hw' : bit a + bit b + bit c + ones ys = n + 1 := by simpa [ones, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hw
        have hq' : bit a + bit b + bit c ≤ 1 := hq.1
        omega
      have hyw : ones ys = n := by simp only [ones] at hw; omega
      obtain ⟨o, ho', ht⟩ := identify_block ho
      obtain ⟨p, hp, rfl⟩ := ih ys hyt hyl hyw
      have hx : a :: b :: c :: word n p = block o ++ word n p := by
        change [a,b,c] ++ word n p = _; rw [ht]
      have hm : 0 < n → o ≤ offset p := by
        intro hn
        cases n with
        | zero => omega
        | succ k =>
          rw [hx, word, ← List.append_assoc, first_block ho' (offset_lt _)] at hq
          exact hq.1
      obtain ⟨q, hq', he, hd⟩ := prepend_point n p o hp ho' hm
      exact ⟨q, hq', by rw [hx, word, he, hd]⟩

def hamming : List Bool → List Bool → Nat
  | x :: xs, y :: ys => (if x = y then 0 else 1) + hamming xs ys
  | _, _ => 0

private theorem hamming_block {o v : Nat} (ho : o < 3) (hv : v < 3) (xs ys : List Bool) :
    hamming (block o ++ xs) (block v ++ ys) =
      2 * (if o = v then 0 else 1) + hamming xs ys := by
  have e : o = 0 ∨ o = 1 ∨ o = 2 := by omega
  have f : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases e with rfl | rfl | rfl <;> rcases f with rfl | rfl | rfl <;>
    simp [block, hamming] <;> omega

def diff (a b : Nat) : Nat := a-b + (b-a)

def lee (p q : Point) : Nat := diff p.1 q.1 + diff p.2 q.2

def mismatch (p q : Point) : Nat := lee p q - (q.1 - p.2) - (p.1 - q.2)

theorem mismatch_self (p : Point) : mismatch p p = 0 := by
  simp [mismatch, lee, diff]

private theorem down_sub (a b : Nat) :
    (a-1)-(b-1) = (a-b) - (if b = 0 then 1 else 0) := by
  by_cases h : b = 0 <;> simp [h] <;> omega

set_option maxHeartbeats 800000 in
private theorem mismatch_step {p q : Point} (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2) :
    mismatch p q = (if offset p = offset q then 0 else 1) + mismatch (down p) (down q) := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
  simp only [mismatch, lee, diff, offset, down, down_sub] at *
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp [ha,hb,hc,hd] <;> omega

theorem hamming_word (n : Nat) (p q : Point) (hp : inTriangle n p) (hq : inTriangle n q) :
    hamming (word n p) (word n q) = 2 * mismatch p q := by
  induction n generalizing p q with
  | zero =>
    rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
    simp [inTriangle] at hp hq
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    simp [word, hamming, mismatch, lee, diff, ha, hp.2, hc, hq.2]
  | succ n ih =>
    rw [word, word, hamming_block (offset_lt _) (offset_lt _), ih _ _ (down_mem hp) (down_mem hq), mismatch_step hp.1 hq.1]
    omega

theorem mismatch_le_lee (p q : Point) : mismatch p q ≤ lee p q := by
  unfold mismatch; omega

theorem mismatch_interior {d : Nat} {p q : Point}
    (hp : p.1 + d/2 ≤ p.2) (hq : q.1 + d/2 ≤ q.2) (hl : d ≤ lee p q) :
    d ≤ mismatch p q := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,e⟩
  simp only [mismatch, lee, diff] at *
  omega

private theorem hamming_self (xs : List Bool) : hamming xs xs = 0 := by
  induction xs <;> simp_all [hamming]

theorem word_injective_on {n : Nat} {p q : Point} (hp : inTriangle n p) (hq : inTriangle n q)
    (h : word n p = word n q) : p = q := by
  have hz := hamming_word n p q hp hq
  rw [h, hamming_self] at hz
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
  simp only [inTriangle] at hp hq
  simp only [mismatch, lee, diff] at hz
  apply Prod.ext <;> omega

end LeanProofs.Results.MajorityMask
