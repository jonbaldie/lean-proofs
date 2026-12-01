import LeanProofs.Results.AdjacentTransfer.Preview

namespace LeanProofs.AdjacentTransfer

def Request.project (r : Request) (x : Int) : Int := max r.lo (min r.hi x)

theorem Request.project_allows (r : Request) (x : Int) : r.allows (r.project x) := by
  unfold Request.allows Request.project Request.lo Request.hi
  omega

private theorem projection_split (r : Request) (x z : Int) (hz : r.allows z) :
    (r.project x - x).natAbs + (r.project x - z).natAbs = (x - z).natAbs := by
  have hab : r.lo ≤ r.hi := by simp only [Request.lo, Request.hi]; omega
  obtain ⟨hl, hh⟩ := hz
  by_cases hlow : x < r.lo
  · have hp : r.project x = r.lo := by unfold Request.project; omega
    rw [hp]
    have h1 := Int.natAbs_of_nonneg (show 0 ≤ r.lo - x by omega)
    have h2 := Int.ofNat_natAbs_of_nonpos (show r.lo - z ≤ 0 by omega)
    have h3 := Int.ofNat_natAbs_of_nonpos (show x - z ≤ 0 by omega)
    omega
  · by_cases hhigh : r.hi < x
    · have hp : r.project x = r.hi := by unfold Request.project; omega
      rw [hp]
      have h1 := Int.ofNat_natAbs_of_nonpos (show r.hi - x ≤ 0 by omega)
      have h2 := Int.natAbs_of_nonneg (show 0 ≤ r.hi - z by omega)
      have h3 := Int.natAbs_of_nonneg (show 0 ≤ x - z by omega)
      omega
    · have hp : r.project x = x := by unfold Request.project; omega
      simp [hp]

def greedy (req : Nat → Request) : Nat → Int
  | 0 => 0
  | t + 1 => (req t).project (greedy req t)

theorem greedy_valid (n : Nat) : Valid greedy n := by
  intro req _
  exact ⟨rfl, fun t _ => (req t).project_allows (greedy req t)⟩

theorem greedy_preview (h n : Nat) : Preview greedy h n := by
  intro t ht req req' _ he
  induction t with
  | zero => simpa [greedy] using congrArg (fun r : Request => r.project 0) (he 0 ht (by omega))
  | succ t ih =>
    have hprev := ih (by omega) (fun k hk hkt => he k hk (by omega))
    have hnow := he (t + 1) ht (by omega)
    change (req (t + 1)).project (greedy req (t + 1)) =
      (req' (t + 1)).project (greedy req' (t + 1))
    rw [hprev, hnow]

private def envelope (u : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, t => if t ≤ n then max (u n) (envelope u n t) else 0

private theorem envelope_self (u : Nat → Nat) (n t : Nat) (ht : t < n) :
    u t ≤ envelope u n t := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : t ≤ n := by omega
    simp only [envelope, h, ite_true]
    by_cases he : t = n
    · subst t; omega
    · have := ih (by omega); omega

private theorem envelope_falls (u : Nat → Nat) (n t : Nat) :
    envelope u n (t + 1) ≤ envelope u n t := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold envelope
    split <;> split <;> omega

private theorem envelope_le (u : Nat → Nat) (n t b : Nat)
    (hb : ∀ i, t ≤ i → i < n → u i ≤ b) : envelope u n t ≤ b := by
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    unfold envelope
    split
    · rename_i ht
      have hn := hb n ht (by omega)
      have hp := ih (fun i hti hin => hb i hti (by omega))
      omega
    · omega

private theorem cost_mono (u v : Nat → Nat) (x : Nat → Int) (n : Nat)
    (h : ∀ t < n, u t ≤ v t) : cost u x n ≤ cost v x n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [cost]
    exact Nat.add_le_add (ih (fun t ht => h t (by omega))) (Nat.mul_le_mul_right _ (h n (by omega)))

private theorem cost_scale (r : Nat) (u : Nat → Nat) (x : Nat → Int) (n : Nat) :
    cost (fun t => r * u t) x n = r * cost u x n := by
  induction n with
  | zero => simp [cost]
  | succ n ih => simp [cost, ih, Nat.mul_add, Nat.mul_assoc]

private theorem greedy_potential (u : Nat → Nat) (req : Nat → Request) (x : Nat → Int) (n : Nat)
    (hu : ∀ t < n, u (t + 1) ≤ u t) (hx : Fits req x n) :
    cost u (greedy req) n + u n * (greedy req n - x n).natAbs ≤ cost u x n := by
  induction n with
  | zero => simp [cost, greedy, hx.1]
  | succ n ih =>
    have hprev := ih (fun t ht => hu t (by omega)) ⟨hx.1, fun t ht => hx.2 t (by omega)⟩
    have hsplit := projection_split (req n) (greedy req n) (x (n + 1)) (hx.2 n (by omega))
    change (greedy req (n + 1) - greedy req n).natAbs + (greedy req (n + 1) - x (n + 1)).natAbs =
      (greedy req n - x (n + 1)).natAbs at hsplit
    have htri := Int.natAbs_sub_le (greedy req n - x n) (x (n + 1) - x n)
    have hid : greedy req n - x n - (x (n + 1) - x n) = greedy req n - x (n + 1) := by omega
    rw [hid, ← hsplit] at htri
    have hs := Nat.mul_le_mul_left (u n) htri
    rw [Nat.mul_add, Nat.mul_add] at hs
    have hnext := Nat.mul_le_mul_right (greedy req (n + 1) - x (n + 1)).natAbs (hu n (by omega))
    simp only [cost]
    omega

/-- Exact decision criterion without future requests, for any fixed finite price schedule. -/
theorem zero_preview_exact (w : Nat → Nat) (p q n : Nat)
    (hq : 0 < q) (hw : ∀ t < n, 0 < w t) :
    (∃ A, Valid A n ∧ Preview A 0 n ∧ Competitive A w p q n) ↔ WindowBound w 0 p q n := by
  constructor
  · rintro ⟨A, hv, ha, hc⟩
    exact window_bound_necessary A w 0 p q n hq hw hv ha hc
  · intro hb
    refine ⟨greedy, greedy_valid n, greedy_preview 0 n, ?_⟩
    intro req _ x hx
    let u := envelope (fun t => q * w t) n
    have hu₁ : ∀ t < n, q * w t ≤ u t := fun t ht => envelope_self (fun k => q * w k) n t ht
    have hu₂ : ∀ t < n, u t ≤ p * w t := by
      intro t ht
      apply envelope_le
      intro i hti hin
      obtain ⟨k, hki, hik, hk⟩ := hb t i hti hin
      have he : k = i := by omega
      simpa [he] using hk
    have hfirst := cost_mono _ _ (greedy req) n hu₁
    have hmid := greedy_potential u req x n (fun t _ => envelope_falls _ _ t) hx
    have hlast := cost_mono _ _ x n hu₂
    rw [cost_scale] at hfirst hlast
    omega

end LeanProofs.AdjacentTransfer
