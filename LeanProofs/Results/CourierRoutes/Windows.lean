import LeanProofs.Results.CourierRoutes.Corridor
import LeanProofs.Results.CourierRoutes.Proof

namespace LeanProofs.Results.CourierRoutes

private theorem travel {w : Height} {n i j : Nat} (h : ∀ i, i < n → Step (w i) (w (i+1))) (hi : i ≤ j) (hj : j ≤ n) :
    w i - ((j : Int) - i) ≤ w j ∧ w j ≤ w i + ((j : Int) - i) := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; omega
    · have hp := ih (by omega) (by omega)
      have hs := h j (by omega)
      unfold Step at hs
      omega

private def cone (a : Height) (j i : Nat) : Int :=
  min (a j + (i : Int) - j) (a j + (j : Int) - i)

def lowerEnvelope (a : Height) (n : Nat) : Height :=
  match n with
  | 0 => cone a 0
  | k+1 => fun i => max (lowerEnvelope a k i) (cone a (k+1) i)

def upperEnvelope (b : Height) (n : Nat) : Height := fun i => -lowerEnvelope (fun j => -b j) n i

private theorem cone_step (a : Height) (j i : Nat) : Step (cone a j i) (cone a j (i+1)) := by
  simp only [Step, cone, Int.min_def]
  split <;> split <;> omega

private theorem lower_step (a : Height) (n i : Nat) :
    Step (lowerEnvelope a n i) (lowerEnvelope a n (i+1)) := by
  induction n with
  | zero => exact cone_step a 0 i
  | succ n ih =>
    have hs := cone_step a (n+1) i
    simp only [Step, lowerEnvelope, Int.max_def] at *
    split <;> split <;> omega

private theorem upper_step (b : Height) (n i : Nat) :
    Step (upperEnvelope b n i) (upperEnvelope b n (i+1)) := by
  have hs := lower_step (fun j => -b j) n i
  unfold Step upperEnvelope at *
  omega

private theorem raw_le_lower (a : Height) (hi : i ≤ n) : a i ≤ lowerEnvelope a n i := by
  induction n with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp [lowerEnvelope, cone]
  | succ n ih =>
    by_cases he : i = n+1
    · subst i
      simpa [lowerEnvelope, cone] using Int.le_max_right (lowerEnvelope a n (n+1)) (a (n+1))
    · exact Int.le_trans (ih (by omega)) (Int.le_max_left ..)

private theorem upper_le_raw (b : Height) (hi : i ≤ n) : upperEnvelope b n i ≤ b i := by
  have := raw_le_lower (fun j => -b j) hi
  unfold upperEnvelope
  omega

private theorem lower_le_route (h : Fits a b w n) (hi : i ≤ n) : lowerEnvelope a n i ≤ w i := by
  have hc : ∀ j, j ≤ n → cone a j i ≤ w i := by
    intro j hj
    have hlo := (h.within j hj).1
    unfold cone
    by_cases he : i ≤ j
    · have ht := travel h.step he hj
      exact Int.le_trans (Int.min_le_left ..) (by omega)
    · have ht := travel h.step (show j ≤ i by omega) hi
      exact Int.le_trans (Int.min_le_right ..) (by omega)
  have hs : ∀ m, m ≤ n → lowerEnvelope a m i ≤ w i := by
    intro m
    induction m with
    | zero => intro _; exact hc 0 (by omega)
    | succ m ih =>
      intro hm
      exact Int.max_le.mpr ⟨ih (by omega), hc (m+1) hm⟩
  exact hs n (by omega)

private theorem route_le_upper (h : Fits a b w n) (hi : i ≤ n) : w i ≤ upperEnvelope b n i := by
  have hn : Fits (fun j => -b j) (fun j => -a j) (fun j => -w j) n := by
    refine ⟨?_, ?_⟩
    · intro j hj
      have := h.within j hj
      omega
    · intro j hj
      have := h.step j hj
      simp only [Step] at *
      omega
  have := lower_le_route hn hi
  unfold upperEnvelope
  omega

theorem fits_tight_iff : Fits a b w n ↔ Fits (lowerEnvelope a n) (upperEnvelope b n) w n := by
  constructor
  · intro h
    exact ⟨fun i hi => ⟨lower_le_route h hi, route_le_upper h hi⟩, h.step⟩
  · intro h
    exact ⟨fun i hi => ⟨Int.le_trans (raw_le_lower a hi) (h.within i hi).1,
      Int.le_trans (h.within i hi).2 (upper_le_raw b hi)⟩, h.step⟩

private theorem tight_envelope (ok : ∀ i, i ≤ n → lowerEnvelope a n i ≤ upperEnvelope b n i) :
    Envelope (lowerEnvelope a n) (upperEnvelope b n) n :=
  ⟨⟨fun i hi => ⟨Int.le_refl _, ok i hi⟩, fun i _ => lower_step a n i⟩,
    ⟨fun i hi => ⟨ok i hi, Int.le_refl _⟩, fun i _ => upper_step b n i⟩⟩

theorem window_spectrum (h0 : a 0 = b 0) (hn : a n = b n) (f : Nat) :
    (∃ w, Fits a b w n ∧ flats w n = f) ↔
    (∀ i, i ≤ n → lowerEnvelope a n i ≤ upperEnvelope b n i) ∧
    forced (lowerEnvelope a n) (upperEnvelope b n) n ≤ f ∧
    f ≤ flats (greedy (lowerEnvelope a n) (upperEnvelope b n)) n ∧
    (f : Int) % 2 = (a n + (n : Int) - a 0) % 2 := by
  have pins (ok : ∀ i, i ≤ n → lowerEnvelope a n i ≤ upperEnvelope b n i)
      {i : Nat} (hi : i ≤ n) (he : a i = b i) : lowerEnvelope a n i = a i ∧ upperEnvelope b n i = a i := by
    have ha := raw_le_lower a hi
    have hb := upper_le_raw b hi
    have hc := ok i hi
    omega
  have spectrum (ok : ∀ i, i ≤ n → lowerEnvelope a n i ≤ upperEnvelope b n i) :=
    flat_spectrum (tight_envelope ok) (by have := pins ok (show 0 ≤ n by omega) h0; omega)
      (by have := pins ok (Nat.le_refl n) hn; omega) f
  have parity (ok : ∀ i, i ≤ n → lowerEnvelope a n i ≤ upperEnvelope b n i) :
      (flats (lowerEnvelope a n) n : Int) % 2 = (a n + (n : Int) - a 0) % 2 := by
    have hp := flats_endpoint_parity (tight_envelope ok).lower
    rw [(pins ok (show 0 ≤ n by omega) h0).1, (pins ok (Nat.le_refl n) hn).1] at hp
    exact hp
  constructor
  · rintro ⟨w, hw, hf⟩
    have ht := fits_tight_iff.mp hw
    have ok : ∀ i, i ≤ n → lowerEnvelope a n i ≤ upperEnvelope b n i :=
      fun i hi => Int.le_trans (ht.within i hi).1 (ht.within i hi).2
    obtain ⟨hl, hu, hp⟩ := (spectrum ok).mp ⟨w, ht, hf⟩
    exact ⟨ok, hl, hu, by have := parity ok; omega⟩
  · rintro ⟨ok, hl, hu, hp⟩
    obtain ⟨w, hw, hf⟩ := (spectrum ok).mpr ⟨hl, hu, by have := parity ok; omega⟩
    exact ⟨w, fits_tight_iff.mpr hw, hf⟩

theorem reachable_iff_height_walk (x y : Nat) : Reachable x y ↔
    ∃ n : Nat, x+y = 3*n ∧ ∃ w : Height, w 0 = 0 ∧ w n = (y : Int)-n ∧
      ∀ i, i < n → Step (w i) (w (i+1)) := by
  rw [reachable_iff]
  constructor
  · intro h
    let n := (x+y)/3
    let z : Int := (y : Int)-n
    have hz : -(n : Int) ≤ z ∧ z ≤ (n : Int) := by unfold z n; omega
    refine ⟨n, by unfold n; omega, fun i => clip (-(i : Int)) i z, ?_, ?_, ?_⟩
    · simp [clip, Int.max_def, Int.min_def]; split <;> omega
    · simp only [clip, Int.max_def, Int.min_def]; split <;> (try split) <;> omega
    · intro i _
      simp only [Step, clip, Int.max_def, Int.min_def]
      repeat' split <;> omega
  · rintro ⟨n, hxy, w, h0, hn, hs⟩
    have ht := travel hs (Nat.zero_le n) (Nat.le_refl n)
    omega

end LeanProofs.Results.CourierRoutes
