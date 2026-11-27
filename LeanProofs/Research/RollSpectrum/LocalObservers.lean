import LeanProofs.Research.RollSpectrum.Substitution

namespace RollSpectrum.LocalObservers

open Substitution (substitute siteSum pairSum PairCountsEq)

abbrev cyclicWindow := @Substitution.cyclicWindow

/-- A window starting in one macro may finish in the common prefix of the next. -/
def guardedWindow (d k : Nat) (P : Bool → Nat → α) (b : Bool) (r : Nat) : List α :=
  Substitution.profileWindow d k r P b false

private theorem add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => exact (Nat.succ_sub_succ_eq_sub (a + b) b).trans ih

/-- The window stream on one physical period is itself a fixed-width substitution. -/
theorem cyclicWindow_substitute {n d k : Nat} {w : Nat → Bool} (hd : 0 < d)
    (hk : k ≤ d) (P : Bool → Nat → α) (hprefix : ∀ j < k, P false j = P true j)
    {i : Nat} (hi : i < n * d) :
    cyclicWindow (n * d) (substitute d P w) k i =
      substitute d (guardedWindow d k P) w i := by
  have hr := Nat.mod_lt i hd
  have hq := Substitution.div_lt_of_lt_mul i d n hd hi
  have hwindow := Substitution.cyclicWindow_at_cell hd hk hq hr P w
  rw [Substitution.div_mod_decompose i d hd] at hwindow
  unfold cyclicWindow
  rw [hwindow]
  unfold substitute guardedWindow Substitution.profileWindow
  apply Substitution.map_range_congr
  intro j _ hj
  rw [Nat.zero_add] at hj
  by_cases h : i % d + j < d
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    have hle := Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.le_of_lt hr) j) d
    rw [Nat.add_comm d j, add_sub_cancel] at hle
    have hguard := hprefix _ (Nat.lt_of_le_of_lt hle hj)
    cases w ((i / d + 1) % n) with
    | false => rfl
    | true => exact hguard.symm

/-- Sum any weight of two cyclic windows whose starts are separated by `lag`. -/
def windowPairSum [Add γ] [Zero γ] (n : Nat) (u : Nat → α) (k₁ k₂ lag : Nat)
    (weight : List α → List α → γ) : γ :=
  siteSum n fun i => weight (cyclicWindow n u k₁ i)
    (cyclicWindow n u k₂ ((i + lag) % n))

theorem windowPairSum_congr [Add γ] [Zero γ] {n k₁ k₂ lag : Nat} {u v : Nat → α}
    (h : ∀ i < n, u i = v i) (weight : List α → List α → γ) :
    windowPairSum n u k₁ k₂ lag weight = windowPairSum n v k₁ k₂ lag weight := by
  have window (hn : 0 < n) (k i : Nat) : cyclicWindow n u k i = cyclicWindow n v k i := by
    unfold cyclicWindow Substitution.cyclicWindow
    exact Substitution.map_range_congr 0 k fun j _ _ => h _ (Nat.mod_lt (i + j) hn)
  unfold windowPairSum
  apply Substitution.siteSum_congr
  intro i hi
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  rw [window hn k₁ i, window hn k₂ ((i + lag) % n)]

section Sums

variable {γ : Type _} [Add γ] [Zero γ]
  [Std.Associative (α := γ) (· + ·)]
  [Std.LawfulIdentity (α := γ) (· + ·) 0]
  [Std.Commutative (α := γ) (· + ·)]

/-- A common prefix preserves the joint distribution of windows at every cyclic lag. -/
theorem substitute_windowPairSum_eq {n d k k₁ k₂ : Nat} {w v : Nat → Bool}
    (hd : 0 < d) (hk : k ≤ d) (h₁ : k₁ ≤ k) (h₂ : k₂ ≤ k)
    (h : PairCountsEq n w v) (P : Bool → Nat → α)
    (hprefix : ∀ j < k, P false j = P true j)
    (lag : Nat) (weight : List α → List α → γ) :
    windowPairSum (n * d) (substitute d P w) k₁ k₂ lag weight =
      windowPairSum (n * d) (substitute d P v) k₁ k₂ lag weight := by
  let profile (b : Bool) (r : Nat) := (guardedWindow d k₁ P b r, guardedWindow d k₂ P b r)
  let pairWeight (x y : List α × List α) := weight x.1 y.2
  have factor (u : Nat → Bool) :
      windowPairSum (n * d) (substitute d P u) k₁ k₂ lag weight =
        pairSum (n * d) (substitute d profile u) lag pairWeight := by
    unfold windowPairSum pairSum
    apply Substitution.siteSum_congr
    intro i hi
    have hn := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    rw [cyclicWindow_substitute hd (Nat.le_trans h₁ hk) P
        (fun j hj => hprefix j (Nat.lt_of_lt_of_le hj h₁)) hi,
      cyclicWindow_substitute hd (Nat.le_trans h₂ hk) P
        (fun j hj => hprefix j (Nat.lt_of_lt_of_le hj h₂)) (Nat.mod_lt _ hn)]
    rfl
  rw [factor w, factor v]
  exact Substitution.substitute_pairSum_eq hd h profile lag pairWeight

end Sums

def windowPairCount (n : Nat) (u : Nat → α) (k₁ k₂ lag : Nat)
    (p : List α → List α → Bool) : Nat :=
  windowPairSum n u k₁ k₂ lag fun a b => bif p a b then 1 else 0

theorem substitute_windowPairCount_eq {n d k k₁ k₂ : Nat} {w v : Nat → Bool}
    (hd : 0 < d) (hk : k ≤ d) (h₁ : k₁ ≤ k) (h₂ : k₂ ≤ k)
    (h : PairCountsEq n w v) (P : Bool → Nat → α)
    (hprefix : ∀ j < k, P false j = P true j)
    (lag : Nat) (p : List α → List α → Bool) :
    windowPairCount (n * d) (substitute d P w) k₁ k₂ lag p =
      windowPairCount (n * d) (substitute d P v) k₁ k₂ lag p :=
  substitute_windowPairSum_eq hd hk h₁ h₂ h P hprefix lag
    (fun a b => bif p a b then 1 else 0)

def observerStream (n : Nat) (u : Nat → α) (k : Nat) (f : List α → β) (i : Nat) : β :=
  f (cyclicWindow n u k i)

/-- Count any event on the outputs of two independent finite-memory observers. -/
def observerPairCount (n : Nat) (u : Nat → α) (k₁ k₂ lag : Nat)
    (f : List α → β) (g : List α → δ) (p : β → δ → Bool) : Nat :=
  windowPairCount n u k₁ k₂ lag fun a b => p (f a) (g b)

theorem observerPairCount_congr {n k₁ k₂ lag : Nat} {u v : Nat → α}
    (h : ∀ i < n, u i = v i) (f : List α → β) (g : List α → δ)
    (p : β → δ → Bool) :
    observerPairCount n u k₁ k₂ lag f g p = observerPairCount n v k₁ k₂ lag f g p :=
  windowPairSum_congr h (fun a b => bif p (f a) (g b) then 1 else 0)

theorem substitute_observerPairCount_eq {n d k k₁ k₂ : Nat} {w v : Nat → Bool}
    (hd : 0 < d) (hk : k ≤ d) (h₁ : k₁ ≤ k) (h₂ : k₂ ≤ k)
    (h : PairCountsEq n w v) (P : Bool → Nat → α)
    (hprefix : ∀ j < k, P false j = P true j)
    (lag : Nat) (f : List α → β) (g : List α → δ) (p : β → δ → Bool) :
    observerPairCount (n * d) (substitute d P w) k₁ k₂ lag f g p =
      observerPairCount (n * d) (substitute d P v) k₁ k₂ lag f g p :=
  substitute_windowPairCount_eq hd hk h₁ h₂ h P hprefix lag (fun a b => p (f a) (g b))

/-- The preprocessed streams have equal output pair counts at every lag. -/
theorem substitute_observer_pairCountsEq [BEq β] {n d k j : Nat} {w v : Nat → Bool}
    (hd : 0 < d) (hk : k ≤ d) (hj : j ≤ k)
    (h : PairCountsEq n w v) (P : Bool → Nat → α)
    (hprefix : ∀ r < k, P false r = P true r) (f : List α → β) :
    PairCountsEq (n * d) (observerStream (n * d) (substitute d P w) j f)
      (observerStream (n * d) (substitute d P v) j f) := by
  intro lag a b
  exact substitute_observerPairCount_eq hd hk hj hj h P hprefix lag f f
    (fun x y => (x == a) && (y == b))

/-- Transform the cyclic cross-correlation using the supplied frequency kernel.
Use products with conjugation for complex signals. Use the same observer twice for
the power spectrum. The kernel can include any common normalization. -/
def observerSpectralBin [Add γ] [Zero γ] [Add η] [Zero η]
    (n : Nat) (u : Nat → α) (k₁ k₂ : Nat) (f : List α → β) (g : List α → δ)
    (product : β → δ → γ) (kernel : Nat → γ → η) : η :=
  siteSum n fun lag =>
    kernel lag (windowPairSum n u k₁ k₂ lag fun a b => product (f a) (g b))

/-- Every spectral bin is preserved, with the kernel for that bin as a parameter. -/
theorem substitute_observerSpectralBin_eq {γ : Type _} {η : Type _}
    [Add γ] [Zero γ] [Std.Associative (α := γ) (· + ·)]
    [Std.LawfulIdentity (α := γ) (· + ·) 0] [Std.Commutative (α := γ) (· + ·)]
    [Add η] [Zero η] {n d k k₁ k₂ : Nat} {w v : Nat → Bool}
    (hd : 0 < d) (hk : k ≤ d) (h₁ : k₁ ≤ k) (h₂ : k₂ ≤ k)
    (h : PairCountsEq n w v) (P : Bool → Nat → α)
    (hprefix : ∀ j < k, P false j = P true j)
    (f : List α → β) (g : List α → δ) (product : β → δ → γ)
    (kernel : Nat → γ → η) :
    observerSpectralBin (n * d) (substitute d P w) k₁ k₂ f g product kernel =
      observerSpectralBin (n * d) (substitute d P v) k₁ k₂ f g product kernel := by
  unfold observerSpectralBin
  apply Substitution.siteSum_congr
  intro lag _
  exact congrArg (kernel lag)
    (substitute_windowPairSum_eq hd hk h₁ h₂ h P hprefix lag
      (fun a b => product (f a) (g b)))

end RollSpectrum.LocalObservers
