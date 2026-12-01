import LeanProofs.Research.NetworkLeastAction.Proof

namespace LeanProofs.Results.TokenBins.Ring

open LeanProofs.Research.NetworkLeastAction

variable {V : Type} [DecidableEq V]

def Path (next : V → V) (a : V) (xs : List V) (z : V) : Prop :=
  match xs with
  | [] => next a = z
  | b :: bs => next a = b ∧ Path next b bs z

structure Cycle (V : Type) where
  root : V
  next : V → V
  vertices : List V
  tail : V → List V
  distinct : vertices.Nodup
  complete : ∀ v, v ∈ vertices
  noLoop : ∀ v, next v ≠ v
  tour : ∀ v, Path next v (tail v) v
  enumerate : ∀ v, (v :: tail v).Perm vertices
  p : V → Nat
  q : V → Nat
  p_pos : ∀ v, 0 < p v
  q_pos : ∀ v, 0 < q v

namespace Cycle

variable (r : Cycle V)

def pulse (a : V) (k : Int) : Stock V := fun v => if v = a then k else 0

def add (s t : Stock V) : Stock V := fun v => s v + t v

def Nonnegative (s : Stock V) : Prop := ∀ v, 0 ≤ s v

def effect (a : V) : Stock V := add (pulse a (- (r.p a : Int))) (pulse (r.next a) (r.q a))

def active (a : V) (x : Int) : Prop := r.p a ≤ x

abbrev LegalWord := Legal r.effect r.active
abbrev End := run r.effect
abbrev StableStock := Stable r.active

def product (f : V → Nat) (vs : List V) : Nat := (vs.map f).prod

def P : Nat := product r.p r.vertices

def Q : Nat := product r.q r.vertices

def D : Int := (r.P : Int) - r.Q

def sweep (a : V) (xs : List V) (k : Nat) : List V :=
  let block := List.replicate (k * product r.p xs) a
  match xs with
  | [] => block
  | b :: bs => block ++ sweep b bs (k * r.q a)

def script (a : V) (k : Nat) : List V := r.sweep a (r.tail a) k

def weight (a : V) : Nat := (r.script a 1).length

private theorem effect_off (a b : V) (h : a ≠ b) : 0 ≤ r.effect a b := by
  simp only [effect, add, pulse, ite_eq_right (Ne.symm h), Int.zero_add]
  split <;> omega

private theorem at_firer (a : V) : r.effect a a = -(r.p a : Int) := by
  simp [effect, add, pulse, Ne.symm (r.noLoop a)]

omit [DecidableEq V] in
private theorem product_cons (f : V → Nat) (a : V) (xs : List V) :
    product f (a :: xs) = f a * product f xs := rfl

omit [DecidableEq V] in
private theorem product_tour (f : V → Nat) (a : V) :
    f a * product f (r.tail a) = product f r.vertices :=
  ((r.enumerate a).map f).prod_nat

private theorem end_append (s : Stock V) (w u : List V) :
    r.End s (w ++ u) = r.End (r.End s w) u := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

private theorem legal_append (s : Stock V) (w u : List V) :
    r.LegalWord s (w ++ u) ↔ r.LegalWord s w ∧ r.LegalWord (r.End s w) u := by
  induction w generalizing s with
  | nil => simp [Legal, run]
  | cons a w ih => simp only [List.cons_append, Legal, run, ih, and_assoc]

private theorem block_end (s : Stock V) (a : V) (k : Nat) :
    r.End s (List.replicate k a) =
      add (add s (pulse a (- ((k : Int) * r.p a)))) (pulse (r.next a) ((k : Int) * r.q a)) := by
  induction k generalizing s with
  | zero => funext v; simp [run, add, pulse]
  | succ k ih =>
    rw [List.replicate_succ]
    change r.End (fire r.effect s a) (List.replicate k a) = _
    rw [ih]
    funext v
    simp only [fire, effect, add, pulse, Int.natCast_succ, Int.add_mul]
    split <;> split <;> omega

private theorem block_legal (s : Stock V) (a : V) (k : Nat)
    (h : (k : Int) * r.p a ≤ s a) : r.LegalWord s (List.replicate k a) := by
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    have hn := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg (r.p a))
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul] at h
    refine ⟨?_, ih _ ?_⟩
    · unfold active; omega
    · simp only [fire, r.at_firer]; omega

private theorem block_transfer (s : Stock V) (a : V) (k : Nat) :
    r.End (add s (pulse a ((k : Int) * r.p a))) (List.replicate k a) =
      add s (pulse (r.next a) ((k : Int) * r.q a)) := by
  rw [r.block_end]
  funext v
  simp only [add, pulse]
  split <;> omega

private theorem sweep_transfer (a : V) (xs : List V) (z : V) (hpath : Path r.next a xs z)
    (k : Nat) (s : Stock V) :
    r.End (add s (pulse a ((k * product r.p (a :: xs) : Nat) : Int))) (r.sweep a xs k) =
      add s (pulse z ((k * product r.q (a :: xs) : Nat) : Int)) ∧
    (Nonnegative s →
      r.LegalWord (add s (pulse a ((k * product r.p (a :: xs) : Nat) : Int))) (r.sweep a xs k)) := by
  induction xs generalizing a k with
  | nil =>
    change r.next a = z at hpath
    simp only [sweep, product, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, Nat.mul_one, Int.natCast_mul]
    rw [← hpath]
    exact ⟨r.block_transfer s a k, fun hn => r.block_legal _ _ _ (by
      simp [add, pulse]; have := hn a; omega)⟩
  | cons b bs ih =>
    change r.next a = b ∧ Path r.next b bs z at hpath
    rcases hpath with ⟨hab, htail⟩
    have hp : (k * product r.p (a :: b :: bs) : Nat) = (k * product r.p (b :: bs)) * r.p a := by
      rw [product_cons, Nat.mul_comm (r.p a), Nat.mul_assoc]
    have hq : k * product r.q (a :: b :: bs) = (k * r.q a) * product r.q (b :: bs) := by
      rw [product_cons, Nat.mul_assoc]
    have hb : r.End (add s (pulse a ((k * product r.p (a :: b :: bs) : Nat) : Int)))
        (List.replicate (k * product r.p (b :: bs)) a) =
        add s (pulse b ((k * r.q a * product r.p (b :: bs) : Nat) : Int)) := by
      rw [hp, Int.natCast_mul, r.block_transfer, hab]
      simp only [Int.natCast_mul]
      rw [Int.mul_right_comm]
    obtain ⟨hend, hlegal⟩ := ih b htail (k * r.q a)
    simp only [sweep, r.end_append, r.legal_append, hb, hq]
    exact ⟨hend, fun hn => ⟨r.block_legal _ _ _ (by
      rw [hp, Int.natCast_mul]; simp [add, pulse]; have := hn a; omega), hlegal hn⟩⟩

private theorem end_add (s t : Stock V) (w : List V) :
    r.End (add s t) w = add (r.End s w) t := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have h : fire r.effect (add s t) a = add (fire r.effect s a) t := by
      funext v; simp only [fire, add]; omega
    change r.End (fire r.effect (add s t) a) w = add (r.End (fire r.effect s a) w) t
    rw [h, ih]

/-- The script has this signed effect even when executed without checking legality. -/
theorem script_end (a : V) (k : Nat) (s : Stock V) :
    r.End s (r.script a k) = add s (pulse a (- ((k : Int) * r.D))) := by
  have h := (r.sweep_transfer a (r.tail a) a (r.tour a) k s).1
  simp only [product_cons, r.product_tour, Int.natCast_mul, r.end_add] at h
  change add (r.End s (r.script a k)) (pulse a ((k : Int) * r.P)) =
    add s (pulse a ((k : Int) * r.Q)) at h
  funext v
  have hv := congrFun h v
  simp only [add, pulse, D, Int.mul_sub] at hv ⊢
  split <;> simp_all
  omega

/-- A bin holding the full consumption product can start the circuit. -/
theorem script_legal (a : V) (k : Nat) (s : Stock V) (hn : Nonnegative s)
    (ha : (k : Int) * r.P ≤ s a) : r.LegalWord s (r.script a k) := by
  let t : Stock V := add s (pulse a (- ((k : Int) * r.P)))
  have ht : Nonnegative t := by
    intro v; simp only [t, add, pulse]; split <;> rename_i hv
    · subst v; omega
    · have := hn v; omega
  have h := (r.sweep_transfer a (r.tail a) a (r.tour a) k t).2 ht
  simp only [product_cons, r.product_tour, Int.natCast_mul] at h
  have he : add t (pulse a ((k : Int) * r.P)) = s := by
    funext v; simp only [t, add, pulse]; split <;> omega
  change r.LegalWord (add t (pulse a ((k : Int) * r.P))) (r.script a k) at h
  exact he ▸ h

omit [DecidableEq V] in
private theorem sweep_length (a : V) (xs : List V) (k : Nat) :
    (r.sweep a xs k).length = k * (r.sweep a xs 1).length := by
  induction xs generalizing a k with
  | nil => simp [sweep]
  | cons b bs ih =>
    simp only [sweep, List.length_append, List.length_replicate, ih b (k * r.q a),
      Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    rw [ih b (r.q a)]

omit [DecidableEq V] in
@[simp] theorem script_length (a : V) (k : Nat) :
    (r.script a k).length = k * r.weight a := r.sweep_length a _ k

omit [DecidableEq V] in
private theorem product_pos (f : V → Nat) (hf : ∀ v, 0 < f v) (xs : List V) :
    0 < product f xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons a xs ih => exact Nat.mul_pos (hf a) ih

omit [DecidableEq V] in
theorem weight_pos (a : V) : 0 < r.weight a := by
  have h := product_pos r.p r.p_pos (r.tail a)
  unfold weight script
  generalize r.tail a = xs at *
  cases xs <;> simp [sweep] <;> omega

def size (s : Stock V) : Int := (r.vertices.map s).sum

private theorem sum_pulse (vs : List V) (h : vs.Nodup) (s : Stock V) (a : V) (k : Int) :
    (vs.map (add s (pulse a k))).sum = (vs.map s).sum + (if a ∈ vs then k else 0) := by
  induction vs with
  | nil => simp
  | cons b bs ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, add, pulse, List.mem_cons]
    by_cases hb : b = a
    · subst b; simp [h.1, Int.add_comm, Int.add_assoc]
    · simp [hb, Ne.symm hb, Int.add_assoc]

theorem size_pulse (s : Stock V) (a : V) (k : Int) :
    r.size (add s (pulse a k)) = r.size s + k := by
  unfold size
  rw [sum_pulse _ r.distinct, ite_eq_left (r.complete a)]

omit [DecidableEq V] in
private theorem stock_le_size (s : Stock V) (hn : Nonnegative s) (a : V) : s a ≤ r.size s := by
  have nonneg (vs : List V) : 0 ≤ (vs.map s).sum := by
    induction vs with
    | nil => simp
    | cons b bs ih =>
      rw [List.map_cons, List.sum_cons]
      have := hn b
      omega
  have go (vs : List V) : a ∈ vs → s a ≤ (vs.map s).sum := by
    induction vs with
    | nil => simp
    | cons b bs ih =>
      rw [List.mem_cons, List.map_cons, List.sum_cons]
      rintro (h | h)
      · subst b
        have := nonneg bs
        omega
      · have := ih h
        have := hn b
        omega
  exact go _ (r.complete a)

def capWord (k : Nat) (vs : List V) : List V :=
  match vs with
  | [] => []
  | a :: as => r.script a k ++ capWord k as

private theorem cap_end (s : Stock V) (k : Nat) (vs : List V) (h : vs.Nodup) (v : V) :
    r.End s (r.capWord k vs) v = s v + (if v ∈ vs then -((k : Int) * r.D) else 0) := by
  induction vs generalizing s with
  | nil => simp [capWord, run]
  | cons a as ih =>
    rw [List.nodup_cons] at h
    simp only [capWord, r.end_append, ih _ h.2, r.script_end, add, pulse, List.mem_cons]
    by_cases hv : v = a
    · subst v; simp [h.1]
    · simp [hv]

private theorem length_le (w u : List V) (h : ∀ v, w.count v ≤ u.count v) : w.length ≤ u.length := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    have ha : a ∈ u := by
      have := h a
      rw [List.count_cons_self] at this
      exact List.count_pos_iff.mp (by omega)
    have hp := List.perm_cons_erase ha
    have hb := ih (u.erase a) (by
      intro b
      have hh := h b
      have he := hp.count_eq b
      simp only [List.count_cons] at hh he
      omega)
    have he := hp.length_eq
    simp only [List.length_cons] at he ⊢
    omega

private theorem budget_bound (s : Stock V) (w u : List V) (hl : r.LegalWord s w)
    (hs : r.StableStock (r.End s u)) : w.length ≤ u.length :=
  length_le w u (least_action r.effect r.active r.effect_off
    (fun _ {_ _} h ha => Int.le_trans ha h) s w u hl hs)

private theorem cap_bound (hD : 0 < r.D) (s : Stock V) (k : Nat) (hk : ∀ v, s v ≤ k)
    (w : List V) (hl : r.LegalWord s w) : w.length ≤ (r.capWord k r.vertices).length := by
  apply r.budget_bound s w _ hl
  intro v ha
  have he := r.cap_end s k r.vertices r.distinct v
  simp only [ite_eq_left (r.complete v)] at he
  have hm : (k : Int) * 1 ≤ (k : Int) * r.D := by
    apply Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  have hp : 0 < (r.p v : Int) := by exact_mod_cast r.p_pos v
  have hv := hk v
  unfold active at ha
  rw [Int.mul_one] at hm
  omega

def CompleteWord (s : Stock V) (w : List V) : Prop :=
  r.LegalWord s w ∧ r.StableStock (r.End s w)

private theorem complete_of_fuel (s : Stock V) (n : Nat)
    (hb : ∀ w, r.LegalWord s w → w.length ≤ n) : ∃ w, r.CompleteWord s w := by
  classical
  induction n generalizing s with
  | zero =>
    refine ⟨[], trivial, fun v hv => ?_⟩
    have h := hb [v] ⟨hv, trivial⟩
    simp at h
  | succ n ih =>
    by_cases hs : r.StableStock s
    · exact ⟨[], trivial, hs⟩
    · obtain ⟨v, hv⟩ := Classical.not_forall.mp hs
      have he : r.active v (s v) := Classical.not_not.mp hv
      obtain ⟨u, hu, ht⟩ := ih (fire r.effect s v) (by
        intro w hw
        have h := hb (v :: w) ⟨he, hw⟩
        simp only [List.length_cons] at h
        omega)
      exact ⟨v :: u, ⟨he, hu⟩, ht⟩

theorem complete_exists (hD : 0 < r.D) (s : Stock V) (hn : Nonnegative s) :
    ∃ w, r.CompleteWord s w := by
  let k := (r.size s).toNat
  apply r.complete_of_fuel s (r.capWord k r.vertices).length
  exact r.cap_bound hD s k (fun v => by have := r.stock_le_size s hn v; omega)

theorem complete_perm {s : Stock V} {w u : List V} (hw : r.CompleteWord s w)
    (hu : r.CompleteWord s u) : w.Perm u :=
  terminal_perm r.effect r.active r.effect_off (fun _ {_ _} h ha => Int.le_trans ha h) s w u
    hw.1 hu.1 hw.2 hu.2

private theorem script_positive_legal (a : V) (k : Nat) (s : Stock V) (hn : Nonnegative s)
    (ha : r.P ≤ s a) (hD : r.D ≤ 0) (h : k > 0) :
    ∃ w, r.LegalWord s w ∧ w.length = k * r.weight a := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    have hl := r.script_legal a 1 s hn (by simpa using ha)
    by_cases hk : k = 0
    · subst k; exact ⟨r.script a 1, hl, r.script_length _ _⟩
    · have hn' : Nonnegative (r.End s (r.script a 1)) := by
        intro v; rw [r.script_end]; have := hn v
        simp only [Int.natCast_one, Int.one_mul, add, pulse]
        split <;> omega
      have ha' : (r.P : Int) ≤ r.End s (r.script a 1) a := by
        rw [r.script_end]; simp [add, pulse]; omega
      obtain ⟨w, hw, he⟩ := ih _ hn' ha' (by omega)
      refine ⟨r.script a 1 ++ w, (r.legal_append _ _ _).2 ⟨hl, hw⟩, ?_⟩
      simp [he, Nat.succ_mul, Nat.add_comm]

/-- Universal halting, expressed as a bound on the lengths of all legal words. -/
theorem halting_iff :
    (∀ s, Nonnegative s → ∃ n : Nat, ∀ w, r.LegalWord s w → w.length ≤ n) ↔ r.Q < r.P := by
  constructor
  · intro hh
    apply Classical.byContradiction
    intro h
    have hD : r.D ≤ 0 := by unfold D; omega
    let s := pulse r.root r.P
    obtain ⟨n, hn⟩ := hh s (by intro v; simp only [s, pulse]; split <;> omega)
    obtain ⟨w, hw, he⟩ := r.script_positive_legal r.root (n + 1) s
      (by intro v; simp only [s, pulse]; split <;> omega) (by simp [s, pulse]) hD (by omega)
    have hle := Nat.mul_le_mul_left (n + 1) (r.weight_pos r.root)
    have := hn w hw
    simp only [Nat.mul_one] at hle
    omega
  · intro h s hn
    obtain ⟨u, hu⟩ := r.complete_exists (by unfold D; omega) s hn
    exact ⟨u.length, fun w hw => r.budget_bound s w u hw hu.2⟩

/-- Add a product-gap batch to a bin holding at least the full return product. -/
theorem batch_prefix (a : V) (s : Stock V) (hn : Nonnegative s) (ha : r.Q ≤ s a)
    (w : List V) (hw : r.CompleteWord s w) :
    r.CompleteWord (add s (pulse a r.D)) (r.script a 1 ++ w) := by
  let t := add s (pulse a r.D)
  have he : r.End t (r.script a 1) = s := by
    rw [r.script_end]
    funext v; simp only [t, Int.natCast_one, Int.one_mul, add, pulse]; split <;> omega
  have hl : r.LegalWord t (r.script a 1) := by
    apply r.script_legal
    · intro v; have := hn v; simp only [t, add, pulse]; split <;> rename_i hv
      · subst v; have := Nat.zero_le r.P; unfold D; omega
      · omega
    · simp [t, add, pulse, D]; omega
  change r.CompleteWord t _
  refine ⟨(r.legal_append _ _ _).2 ⟨hl, ?_⟩, ?_⟩
  · rw [he]; exact hw.1
  · rw [r.end_append, he]; exact hw.2

theorem batch_length (a : V) {s : Stock V} (hn : Nonnegative s) (ha : r.Q ≤ s a)
    {w u : List V} (hw : r.CompleteWord s w)
    (hu : r.CompleteWord (add s (pulse a r.D)) u) : u.length = w.length + r.weight a := by
  have h := (r.complete_perm hu (r.batch_prefix a s hn ha w hw)).length_eq
  simpa [Nat.add_comm] using h

def boxBound : Nat := (r.capWord r.P r.vertices).length

private theorem peel (hD : 0 < r.D) (s : Stock V) (hn : Nonnegative s) (a : V)
    (ha : r.P ≤ s a) :
    ∃ t, Nonnegative t ∧ (∀ v, t v ≤ s v) ∧ (r.Q : Int) ≤ t a ∧
      r.size t = r.size s - r.D ∧ add t (pulse a r.D) = s := by
  let t := add s (pulse a (-r.D))
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; have := hn v; simp only [t, add, pulse]; split <;> rename_i hv
    · subst v; unfold D; omega
    · omega
  · intro v; simp only [t, add, pulse]; split <;> omega
  · simp [t, add, pulse, D]; omega
  · rw [r.size_pulse]; omega
  · funext v; simp only [t, add, pulse]; split <;> omega

/-- The bound uses only weights of bins that can pay for a full script. -/
theorem rate_bound (hD : 0 < r.D) (H : Nat) (s : Stock V) (hn : Nonnegative s)
    (hH : ∀ a, r.P ≤ s a → r.weight a ≤ H) (w : List V) (hw : r.CompleteWord s w) :
    r.D * w.length ≤ (H : Int) * r.size s + r.D * r.boxBound := by
  let n := (r.size s).toNat
  have he : (r.size s).toNat = n := rfl
  clear_value n
  induction n using Nat.strongRecOn generalizing s w with
  | ind n ih =>
    by_cases hb : ∃ a, r.P ≤ s a
    · obtain ⟨a, ha⟩ := hb
      obtain ⟨t, ht, hle, hq, hsize, hts⟩ := r.peel hD s hn a ha
      have ht0 := ht r.root
      have ht1 := r.stock_le_size t ht r.root
      obtain ⟨u, hu⟩ := r.complete_exists hD t ht
      have hlen := r.batch_length a ht hq hu (show r.CompleteWord (add t (pulse a r.D)) w from hts.symm ▸ hw)
      have hi := ih (r.size t).toNat (by omega) t ht
        (fun v hv => hH v (Int.le_trans hv (hle v))) u hu rfl
      have hmul : r.D * (r.weight a : Int) ≤ r.D * H :=
        Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hH a ha) (by omega)
      rw [hlen, Int.natCast_add, Int.mul_add]
      rw [hsize, Int.mul_sub] at hi
      rw [Int.mul_comm r.D (H : Int)] at hmul
      omega
    · have hl := r.cap_bound hD s r.P (fun v => by
        have hv : ¬ (r.P : Int) ≤ s v := fun h => hb ⟨v, h⟩
        omega) w hw.1
      have h1 : r.D * (w.length : Int) ≤ r.D * r.boxBound :=
        Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by omega)
      have hs : 0 ≤ r.size s := Int.le_trans (hn r.root) (r.stock_le_size s hn r.root)
      have h2 := Int.mul_nonneg (Int.natCast_nonneg H) hs
      omega

private theorem pulse_nonneg (a : V) (N : Int) (hn : 0 ≤ N) : Nonnegative (pulse a N) := by
  intro v; unfold pulse; split <;> omega

omit [DecidableEq V] in
private theorem size_zero : r.size (fun _ => 0) = 0 := by
  unfold size
  induction r.vertices with
  | nil => rfl
  | cons a as ih => simpa using ih

@[simp] theorem size_single (a : V) (N : Int) : r.size (pulse a N) = N := by
  have he : pulse a N = add (fun _ => 0) (pulse a N) := by
    funext v; simp [add]
  rw [he, r.size_pulse, r.size_zero, Int.zero_add]

/-- An input concentrated at the chosen bin attains its rate up to one product. -/
theorem concentrated_bound (hD : 0 < r.D) (a : V) (N : Int) (hn : 0 ≤ N)
    (w : List V) (hw : r.CompleteWord (pulse a N) w) :
    (r.weight a : Int) * (N - r.P) ≤ r.D * w.length := by
  let n := N.toNat
  have he : N.toNat = n := rfl
  clear_value n
  induction n using Nat.strongRecOn generalizing N w with
  | ind n ih =>
    by_cases hP : (r.P : Int) ≤ N
    · have h0 : 0 ≤ N - r.D := by unfold D; omega
      obtain ⟨u, hu⟩ := r.complete_exists hD (pulse a (N - r.D)) (pulse_nonneg a _ h0)
      have hq : (r.Q : Int) ≤ pulse a (N - r.D) a := by simp [pulse, D]; omega
      have hsplit : add (pulse a (N - r.D)) (pulse a r.D) = pulse a N := by
        funext v; simp only [add, pulse]; split <;> omega
      have hlen := r.batch_length a (pulse_nonneg a _ h0) hq hu
        (show r.CompleteWord (add (pulse a (N-r.D)) (pulse a r.D)) w from hsplit.symm ▸ hw)
      have hi := ih (N - r.D).toNat (by omega) _ h0 u hu rfl
      rw [hlen, Int.natCast_add, Int.mul_add]
      simp only [Int.mul_sub] at hi ⊢
      rw [Int.mul_comm r.D (r.weight a : Int)]
      omega
    · have hi := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (r.weight a))
        (show N - r.P ≤ 0 by omega)
      exact Int.le_trans hi (Int.mul_nonneg (by omega) (Int.natCast_nonneg w.length))

def Best (N : Int) (M : Nat) : Prop :=
  (∃ s w, Nonnegative s ∧ r.size s = N ∧ r.CompleteWord s w ∧ w.length = M) ∧
    ∀ s w, Nonnegative s → r.size s = N → r.CompleteWord s w → w.length ≤ M

private theorem greatest_of_bounded (p : Nat → Prop) (n : Nat) (hb : ∀ m, p m → m ≤ n)
    (he : ∃ m, p m) : ∃ m, p m ∧ ∀ k, p k → k ≤ m := by
  classical
  induction n with
  | zero => obtain ⟨m, hm⟩ := he; exact ⟨m, hm, fun k hk => by have := hb k hk; omega⟩
  | succ n ih =>
    by_cases h : p (n + 1)
    · exact ⟨n + 1, h, hb⟩
    · exact ih (fun k hk => by
        have hk' := hb k hk
        have hne : k ≠ n + 1 := fun hEq => h (hEq ▸ hk)
        omega)

theorem best_exists (hD : 0 < r.D) (N : Int) (hn : 0 ≤ N) : ∃ M, r.Best N M := by
  obtain ⟨u, hu⟩ := r.complete_exists hD (pulse r.root N) (pulse_nonneg _ _ hn)
  let p := fun m => ∃ s w, Nonnegative s ∧ r.size s = N ∧ r.CompleteWord s w ∧ w.length = m
  have hb (m : Nat) (hm : p m) : m ≤ (r.capWord N.toNat r.vertices).length := by
    obtain ⟨s, w, hs, hN, hw, hm⟩ := hm
    rw [← hm]
    exact r.cap_bound hD s N.toNat (fun v => by have := r.stock_le_size s hs v; omega) w hw.1
  obtain ⟨M, hM, hmax⟩ := greatest_of_bounded p _ hb
    ⟨u.length, pulse r.root N, u, pulse_nonneg _ _ hn, r.size_single _ _, hu, rfl⟩
  exact ⟨M, hM, fun s w hs hN hw => hmax _ ⟨s, w, hs, hN, hw, rfl⟩⟩

def BestSource (a : V) : Prop := ∀ v, r.weight v ≤ r.weight a

omit [DecidableEq V] in
private theorem max_on_list (f : V → Nat) (xs : List V) (x : V) :
    ∃ a, f x ≤ f a ∧ ∀ v ∈ xs, f v ≤ f a := by
  induction xs generalizing x with
  | nil => exact ⟨x, Nat.le_refl _, by simp⟩
  | cons y ys ih =>
    by_cases h : f x ≤ f y
    · obtain ⟨a, hya, hrest⟩ := ih y
      exact ⟨a, Nat.le_trans h hya, fun v hv => (List.mem_cons.mp hv).elim
        (fun e => e.symm ▸ hya) (hrest v)⟩
    · obtain ⟨a, hxa, hrest⟩ := ih x
      exact ⟨a, hxa, fun v hv => (List.mem_cons.mp hv).elim
        (fun e => e.symm ▸ (show f y ≤ f a by omega)) (hrest v)⟩

omit [DecidableEq V] in
theorem best_source_exists : ∃ a, r.BestSource a := by
  obtain ⟨a, _, ha⟩ := max_on_list r.weight r.vertices r.root
  exact ⟨a, fun v => ha v (r.complete v)⟩

theorem best_slope (hD : 0 < r.D) (a : V) (ha : r.BestSource a) {N : Int} (hn : 0 ≤ N)
    {M : Nat} (hM : r.Best N M) :
    (r.weight a : Int) * (N - r.P) ≤ r.D * M ∧
      r.D * M ≤ (r.weight a : Int) * N + r.D * r.boxBound := by
  obtain ⟨u, hu⟩ := r.complete_exists hD (pulse a N) (pulse_nonneg a _ hn)
  have hl := hM.2 _ _ (pulse_nonneg a _ hn) (r.size_single a N) hu
  obtain ⟨s, w, hs, hN, hw, he⟩ := hM.1
  constructor
  · exact Int.le_trans (r.concentrated_bound hD a N hn u hu)
      (Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by omega))
  · simpa only [he, hN] using r.rate_bound hD (r.weight a) s hs (fun v _ => ha v) w hw

def cutoff (a : V) : Int := r.D * r.boxBound + (r.weight a : Int) * r.P

/-- All maximizing inputs above the cutoff have a full batch at a best source. -/
theorem optimizer_has_best (hD : 0 < r.D) (a : V) (ha : r.BestSource a) {N : Int} {M : Nat}
    (hc : r.cutoff a < N) (hM : r.Best N M) (s : Stock V) (w : List V)
    (hs : Nonnegative s) (hN : r.size s = N) (hw : r.CompleteWord s w) (he : w.length = M) :
    ∃ v, r.BestSource v ∧ r.P ≤ s v := by
  classical
  apply Classical.byContradiction
  intro hn
  have hH (v : V) (hv : r.P ≤ s v) : r.weight v ≤ r.weight a - 1 := by
    have hh := ha v
    have hne : r.weight v ≠ r.weight a := fun e => hn ⟨v, fun b => e.symm ▸ ha b, hv⟩
    omega
  have hUpper := r.rate_bound hD (r.weight a - 1) s hs hH w hw
  have hpos := r.weight_pos a
  have hN0 : 0 ≤ N := by
    have := r.stock_le_size s hs r.root
    have := hs r.root
    omega
  have hLower := (r.best_slope hD a ha hN0 hM).1
  have cast : ((r.weight a - 1 : Nat) : Int) = (r.weight a : Int) - 1 := by omega
  rw [cast, Int.sub_mul, Int.one_mul, he, hN] at hUpper
  rw [Int.mul_sub] at hLower
  unfold cutoff at hc
  omega

/-- Above the explicit cutoff, a product-gap increase adds exactly the best batch length. -/
theorem best_batch (hD : 0 < r.D) (a : V) (ha : r.BestSource a) {N : Int} (hc : r.cutoff a < N)
    {M : Nat} (hM : r.Best N M) : r.Best (N + r.D) (M + r.weight a) := by
  obtain ⟨s, w, hs, hN, hw, he⟩ := hM.1
  obtain ⟨v, hv, hvP⟩ := r.optimizer_has_best hD a ha hc hM s w hs hN hw he
  have hvEq := Nat.le_antisymm (ha v) (hv a)
  have hvQ : (r.Q : Int) ≤ s v := by unfold D at hD; omega
  have ht : Nonnegative (add s (pulse v r.D)) := by
    intro b; have := hs b; simp only [add, pulse]; split <;> omega
  refine ⟨⟨_, r.script v 1 ++ w, ht, by rw [r.size_pulse, hN],
    r.batch_prefix v s hs hvQ w hw, by simp [he, hvEq, Nat.add_comm]⟩, ?_⟩
  intro t u ht huN hu
  have hN0 : 0 ≤ N + r.D := by
    have := r.stock_le_size t ht r.root
    have := ht r.root
    omega
  obtain ⟨M', hM'⟩ := r.best_exists hD _ hN0
  have hbound := hM'.2 t u ht huN hu
  obtain ⟨t', u', ht', hu'N, hu', heu'⟩ := hM'.1
  obtain ⟨b, hb, hbP⟩ := r.optimizer_has_best hD a ha (show r.cutoff a < N + r.D by omega)
    hM' t' u' ht' hu'N hu' heu'
  obtain ⟨z, hz, _, hq, hsize, heq⟩ := r.peel hD t' ht' b hbP
  obtain ⟨l, hl⟩ := r.complete_exists hD z hz
  have hlen := r.batch_length b hz hq hl
    (show r.CompleteWord (add z (pulse b r.D)) u' from heq.symm ▸ hu')
  have hzN : r.size z = N := by omega
  have hql := hM.2 z l hz hzN hl
  have hbEq := Nat.le_antisymm (ha b) (hb a)
  omega

/-- Move a whole batch between two ready bins. The count changes by their weight difference. -/
theorem exchange (hD : 0 < r.D) (a b : V) (hne : a ≠ b) (s : Stock V) (hs : Nonnegative s)
    (ha : r.P ≤ s a) (hb : r.Q ≤ s b) {w u : List V} (hw : r.CompleteWord s w)
    (hu : r.CompleteWord (add (add s (pulse a (-r.D))) (pulse b r.D)) u) :
    u.length + r.weight a = w.length + r.weight b := by
  obtain ⟨t, ht, _, hQ, _, he⟩ := r.peel hD s hs a ha
  have hbase : t = add s (pulse a (-r.D)) := by
    funext v
    have hv := congrFun he v
    by_cases ha' : v = a
    · simp [add, pulse, ha'] at hv ⊢; omega
    · simpa [add, pulse, ha'] using hv
  have hQb : (r.Q : Int) ≤ t b := by
    simpa [hbase, add, pulse, Ne.symm hne] using hb
  obtain ⟨l, hl⟩ := r.complete_exists hD t ht
  have hlenA := r.batch_length a ht hQ hl
    (show r.CompleteWord (add t (pulse a r.D)) w from he.symm ▸ hw)
  have hlenB := r.batch_length b ht hQb hl
    (show r.CompleteWord (add t (pulse b r.D)) u from hbase.symm ▸ hu)
  omega

/-- The upper bound for the augmented word is attained exactly for optimal inputs and best sources. -/
theorem batch_optimal_iff (a : V) (ha : r.BestSource a) {N : Int} {M : Nat} (hM : r.Best N M) (b : V) (s : Stock V) (hs : Nonnegative s)
    (hN : r.size s = N) (hQ : r.Q ≤ s b) {w u : List V}
    (hw : r.CompleteWord s w) (hu : r.CompleteWord (add s (pulse b r.D)) u) :
    u.length = M + r.weight a ↔ w.length = M ∧ r.BestSource b := by
  have hlen := r.batch_length b hs hQ hw hu
  have hle := hM.2 s w hs hN hw
  have hweight := ha b
  constructor
  · intro he
    have hEq : r.weight b = r.weight a := by omega
    exact ⟨by omega, fun v => hEq.symm ▸ ha v⟩
  · rintro ⟨he, hb⟩
    have hEq := Nat.le_antisymm hweight (hb a)
    omega

theorem optimizer_heavy_is_best (hD : 0 < r.D) (a : V) (ha : r.BestSource a)
    {N : Int} {M : Nat} (hc : r.cutoff a < N) (hM : r.Best N M) (s : Stock V) (w : List V)
    (hs : Nonnegative s) (hN : r.size s = N) (hw : r.CompleteWord s w) (he : w.length = M)
    (b : V) (hb : r.P ≤ s b) : r.BestSource b := by
  obtain ⟨v, hv, hvP⟩ := r.optimizer_has_best hD a ha hc hM s w hs hN hw he
  by_cases h : b = v
  · exact h.symm ▸ hv
  let t := add (add s (pulse b (-r.D))) (pulse v r.D)
  have ht : Nonnegative t := by
    intro j
    have := hs j
    simp only [t, add, pulse]
    split <;> split <;> subst_vars <;> try contradiction
    all_goals unfold D at *; omega
  have htN : r.size t = N := by
    simp only [t, r.size_pulse, hN]; omega
  obtain ⟨u, hu⟩ := r.complete_exists hD t ht
  have hvQ : (r.Q : Int) ≤ s v := by unfold D at hD; omega
  have hgain := r.exchange hD b v h s hs hb hvQ hw hu
  have hle := hM.2 t u ht htN hu
  have hvb : r.weight v ≤ r.weight b := by omega
  intro j
  exact Nat.le_trans (hv j) hvb

end Cycle

namespace Example

def cycle : Cycle (Fin 3) where
  root := 0
  next v := v + 1
  vertices := [0, 1, 2]
  tail v := [v + 1, v + 2]
  distinct := by decide
  complete := by decide
  noLoop := by decide
  tour := by
    change ∀ v : Fin 3, v + 1 = v + 1 ∧ (v + 1) + 1 = v + 2 ∧ (v + 2) + 1 = v
    decide
  enumerate := by decide
  p _ := 2
  q v := if v = 0 then 3 else 1
  p_pos := by decide
  q_pos := by decide

set_option maxRecDepth 4096 in
theorem parameters : cycle.D = 5 ∧ cycle.weight 0 = 13 ∧ cycle.weight 1 = 7 ∧
    cycle.weight 2 = 9 ∧ cycle.cutoff 0 = 1264 := by decide

theorem source : cycle.BestSource 0 := by
  unfold Cycle.BestSource
  decide

theorem recurrent {N : Int} {M : Nat} (hN : 1264 < N) (hM : cycle.Best N M) :
    cycle.Best (N + 5) (M + 13) := by
  simpa only [parameters.1, parameters.2.1] using
    cycle.best_batch (by decide) 0 source (by simpa only [parameters.2.2.2.2] using hN) hM

end Example
end LeanProofs.Results.TokenBins.Ring
