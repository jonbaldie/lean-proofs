import LeanProofs.Results.EraserFork.Proof

namespace LeanProofs.Results.EraserFork

def phase (i : Nat) : Letter :=
  if i % 3 = 0 then .a else if i % 3 = 1 then .b else .c

def run (s : Nat) : Nat → Word
  | 0 => []
  | n+1 => phase s :: run (s+1) n

theorem phase_eq_iff (i j : Nat) : phase i = phase j ↔ i % 3 = j % 3 := by
  unfold phase
  split <;> split <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem run_length (s n : Nat) : (run s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [run, ih]

theorem run_shift (s t n : Nat) (h : s % 3 = t % 3) : run s n = run t n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [run, List.cons.injEq]
    exact ⟨(phase_eq_iff _ _).2 h, ih _ _ (by omega)⟩

theorem run_append (s a b : Nat) : run s (a+b) = run s a ++ run (s+a) b := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [show a+1+b = a+b+1 by omega, run, run, List.cons_append, ih]
    rw [show s+1+a = s+(a+1) by omega]

theorem run_good (s n : Nat) : Good (run s n) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero => trivial
    | succ n =>
      have h₁ : phase s ≠ phase (s+1) := fun h => by have := (phase_eq_iff _ _).1 h; omega
      cases n with
      | zero => exact h₁
      | succ n =>
        have h₂ : phase s ≠ phase (s+1+1) := fun h => by have := (phase_eq_iff _ _).1 h; omega
        exact ⟨h₁, h₂, ih (s+1)⟩

theorem cycle_eq_run (n : Nat) : cycle n = run 0 (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cycle, ih, show 3*(n+1) = 3+3*n by omega, run_append, run_shift (0+3) 0 _ (by decide)]
    rfl

private theorem sandwich_tail (x y : Letter) (h : x ≠ y) : Steps [x,y,x] [] :=
  .tail (.sandwich [] [] x y h) (.refl [])

private theorem pair_tail (x : Letter) : Steps [x,x] [] :=
  .tail (.pair [] [] x) (.refl [])

private theorem erase_append {a b : Word} (ha : Steps a []) (hb : Steps b []) :
    Steps (a ++ b) [] :=
  (by simpa using Steps.context [] b ha : Steps (a ++ b) b).trans hb

private theorem sandwich_shift (s t : Nat) (h : s % 3 = t % 3) :
    Steps (run s 2 ++ run t 1) [] := by
  have he := (phase_eq_iff s t).2 h
  have hn : phase s ≠ phase (s+1) := fun e => by have := (phase_eq_iff _ _).1 e; omega
  simpa only [run, List.cons_append, List.nil_append, ← he] using sandwich_tail _ _ hn

private theorem erase_bridge (s t m : Nat) (h : t % 3 = (s+2*m+1) % 3) :
    Steps (run s (2*m) ++ run t m) [] := by
  induction m generalizing t with
  | zero => exact .refl []
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, run_append s (2*m) 2,
      show m+1 = 1+m by omega, run_append t 1 m]
    have mid := sandwich_shift (s+2*m) t (by omega)
    exact (by simpa [List.append_assoc] using Steps.context (run s (2*m)) (run (t+1) m) mid :
      Steps ((run s (2*m) ++ run (s+2*m) 2) ++ (run t 1 ++ run (t+1) m))
        (run s (2*m) ++ run (t+1) m)).trans (ih _ (by omega))

private theorem erase_left_fuel (s n : Nat) :
    Steps (run s (2*n) ++ run (s+2*n+1) n) [] := by
  induction n with
  | zero => exact .refl []
  | succ n ih =>
    have hl : run s (2*(n+1)) = run s (2*n) ++ run (s+2*n) 2 := by
      rw [show 2*(n+1) = 2*n+2 by omega, run_append s (2*n) 2]
    have hr (t : Nat) : run t (n+1) = run t 1 ++ run (t+1) n := by
      rw [show n+1 = 1+n by omega, run_append]
    rw [hl, hr]
    rw [run_shift (s+2*(n+1)+1+1) (s+2*n+1) n (by omega)]
    have mid := sandwich_shift (s+2*n) (s+2*(n+1)+1) (by omega)
    exact (by simpa [List.append_assoc] using Steps.context (run s (2*n)) (run (s+2*n+1) n) mid :
      Steps ((run s (2*n) ++ run (s+2*n) 2) ++ (run (s+2*(n+1)+1) 1 ++ run (s+2*n+1) n))
        (run s (2*n) ++ run (s+2*n+1) n)).trans ih

private theorem erase_right_fuel (s n : Nat) :
    Steps (run (s+2*n+2) n ++ run s (2*n)) [] := by
  induction n generalizing s with
  | zero => exact .refl []
  | succ n ih =>
    have hr : run s (2*(n+1)) = run s 2 ++ run (s+2) (2*n) := by
      rw [show 2*(n+1) = 2+2*n by omega, run_append s 2 (2*n)]
    rw [hr, run_append (s+2*(n+1)+2) n 1,
      show s+2*(n+1)+2 = s+2+2*n+2 by omega]
    have he : phase (s+2+2*n+2+n) = phase (s+1) := (phase_eq_iff _ _).2 (by omega)
    have hn : phase (s+1) ≠ phase s := fun e => by have := (phase_eq_iff _ _).1 e; omega
    have mid : Steps (run (s+2+2*n+2+n) 1 ++ run s 2) [] := by
      simpa only [run, List.cons_append, List.nil_append, he] using sandwich_tail _ _ hn
    exact (by simpa [List.append_assoc] using Steps.context (run (s+2+2*n+2) n) (run (s+2) (2*n)) mid :
      Steps ((run (s+2+2*n+2) n ++ run (s+2+2*n+2+n) 1) ++ (run s 2 ++ run (s+2) (2*n)))
        (run (s+2+2*n+2) n ++ run (s+2) (2*n))).trans (ih (s+2))

/-- A `6*m` target has a fork using just one erasable insertion of size `3*m`. -/
theorem one_gap_witness (s m : Nat) : ∃ l g r : Word,
    l ++ r = run s (6*m) ∧ Steps g [] ∧ Steps (l ++ g ++ r) [] ∧ g.length = 3*m := by
  let l := run s (2*(2*m))
  let r := run (s+2*(2*m)) (2*m)
  let u := run (s+2*(2*m)+1) (2*m)
  let v := run (s+2*(2*m)+2*m+2) m
  refine ⟨l, u ++ v, r, ?_, ?_, ?_, ?_⟩
  · unfold l r
    rw [show 6*m = 2*(2*m)+2*m by omega, run_append]
  · exact erase_bridge _ _ m (by omega)
  · simpa [List.append_assoc] using erase_append (erase_left_fuel s (2*m))
      (erase_right_fuel (s+2*(2*m)) m)
  · simp only [u, v, List.length_append, run_length]; omega

private theorem run_get (s n i : Nat) (h : i < n) : (run s n)[i]? = some (phase (s+i)) := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [run, List.getElem?_cons_succ, ih _ _ (by omega), show s+1+i = s+(i+1) by omega]

private theorem take_run (s n i : Nat) : (run s n).take i = run s (min i n) := by
  let k := min i n
  have he : run s n = run s k ++ run (s+k) (n-k) := by
    rw [← run_append, show k+(n-k) = n by dsimp [k]; omega]
  rw [he, List.take_append, run_length, List.take_of_length_le (by rw [run_length]; dsimp [k]; omega)]
  have hz : (run (s+k) (n-k)).take (i-k) = [] := by
    by_cases h : i ≤ n
    · have : i-k = 0 := by dsimp [k]; omega
      simp [this]
    · have : n-k = 0 := by dsimp [k]; omega
      simp [this, run]
  simp [hz, k]

private theorem drop_run (s n i : Nat) : (run s n).drop i = run (s+i) (n-i) := by
  by_cases h : i ≤ n
  · have he : run s n = run s i ++ run (s+i) (n-i) := by
      rw [← run_append, show i+(n-i) = n by omega]
    rw [he, List.drop_append, run_length, List.drop_eq_nil_of_le (by rw [run_length]; omega)]
    simp
  · rw [List.drop_eq_nil_of_le (by rw [run_length]; omega), show n-i = 0 by omega, run]

private theorem step_cut {u v : Word} (step : Step u v) : ∃ i d : Nat,
    (d = 2 ∨ d = 3) ∧ i+d ≤ u.length ∧ u[i]? = u[i+d-1]? ∧
    v = u.take i ++ u.drop (i+d) := by
  cases step with
  | pair p q x =>
    refine ⟨p.length, 2, Or.inl rfl, by simp, ?_, ?_⟩
    · simp [List.append_assoc]
    · simp [List.append_assoc, List.drop_append]
  | sandwich p q x y h =>
    refine ⟨p.length, 3, Or.inr rfl, by simp, ?_, ?_⟩
    · simp [List.append_assoc]
    · simp [List.append_assoc, List.drop_append]

private theorem gap_step (s a h b : Nat) (g v : Word)
    (step : Step (run s a ++ g ++ run (s+a+h) b) v) :
    ∃ a' h' b' : Nat, ∃ g' : Word,
      v = run s a' ++ g' ++ run (s+a'+h') b' ∧ a+h+b = a'+h'+b' ∧
      (a+b + 2*g'.length ≤ a'+b' + 2*g.length ∨
        (g = [] ∧ g' = [] ∧ h' % 3 = 1)) := by
  let l := run s a
  let r := run (s+a+h) b
  let k := g.length
  have hl : l.length = a := run_length ..
  have hr : r.length = b := run_length ..
  obtain ⟨i,d,hd,hbound,he,hv⟩ := step_cut (show Step (l ++ g ++ r) v from step)
  simp only [List.length_append, hl, hr, ← show k = g.length from rfl] at hbound
  have left_get (j : Nat) (hj : j < a) : (l ++ g ++ r)[j]? = some (phase (s+j)) := by
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
    exact run_get _ _ _ hj
  have right_get (j : Nat) (hj : a+k ≤ j) (hj' : j < a+k+b) :
      (l ++ g ++ r)[j]? = some (phase (s+a+h+(j-(a+k)))) := by
    rw [List.getElem?_append_right (by simp only [List.length_append, hl]; exact hj),
      List.length_append, hl]
    exact run_get _ _ _ (by omega)
  have hi : i < a+k := by
    by_cases hn : a+k ≤ i
    · rw [right_get i hn (by omega), right_get (i+d-1) (by omega) (by omega),
        Option.some.injEq, phase_eq_iff] at he
      omega
    · omega
  have hj : a < i+d := by
    by_cases hn : i+d ≤ a
    · rw [left_get i (by omega), left_get (i+d-1) (by omega),
        Option.some.injEq, phase_eq_iff] at he
      omega
    · omega
  let a' := min i a
  let e := i+d-(a+k)
  let b' := b-e
  let h' := h+(a-a')+e
  let g' := g.take (i-a) ++ g.drop (i+d-a)
  have hstart : s+a+h+e = s+a'+h' := by dsimp [a', h']; omega
  have hep : v = run s a' ++ g' ++ run (s+a'+h') b' := by
    have hp : (l ++ g ++ r).take i = run s a' ++ g.take (i-a) := by
      rw [List.append_assoc, List.take_append, hl, List.take_append, ← show k = g.length from rfl,
        show i-a-k = 0 by omega]
      simp [l, a', take_run]
    have hs : (l ++ g ++ r).drop (i+d) = g.drop (i+d-a) ++ run (s+a'+h') b' := by
      rw [List.append_assoc, List.drop_append, hl,
        List.drop_eq_nil_of_le (by omega : l.length ≤ i+d), List.nil_append,
        List.drop_append, ← show k = g.length from rfl,
        show i+d-a-k = e by dsimp [e]; omega]
      simp only [r, drop_run, hstart, b']
    rw [hv, hp, hs]
    simp [g', List.append_assoc]
  refine ⟨a', h', b', g', hep, by dsimp [h', a', b', e]; omega, ?_⟩
  by_cases hk : k = 0
  · have hg : g = [] := List.length_eq_zero_iff.mp hk
    have hphase : (s+i)%3 = (s+a+h+(i+d-1-(a+k)))%3 := by
      rwa [left_get i (by omega), right_get (i+d-1) (by omega) (by omega),
        Option.some.injEq, phase_eq_iff] at he
    exact Or.inr ⟨hg, by simp [g', hg], by dsimp [h', a', e]; omega⟩
  · left
    have hshort : g'.length < k := by
      simp only [g', List.length_append, List.length_take, List.length_drop,
        ← show k = g.length from rfl]
      omega
    have hlength := congrArg List.length hv
    rw [List.length_append, List.length_take, List.length_drop] at hlength
    have hlen : (l ++ g ++ r).length = a+k+b := by
      simp only [List.length_append, hl, hr, k]
    rw [hlen] at hlength
    have hlen' := congrArg List.length hep
    simp only [List.length_append, run_length] at hlen'
    omega

private theorem frontier_bound (s : Nat) {w : Word} (steps : Steps w []) :
    ∀ (a h b : Nat) (g : Word), w = run s a ++ g ++ run (s+a+h) b →
      a+b ≤ 2*g.length ∨ (a+h+b) % 3 = 1 := by
  generalize hn : ([] : Word) = out at steps
  induction steps with
  | refl w =>
    intro a h b g he
    have hl := congrArg List.length he
    subst w
    simp only [List.length_nil, List.length_append, run_length] at hl
    omega
  | tail step _ ih =>
    intro a h b g he
    rw [he] at step
    obtain ⟨a',h',b',g',hv,hn',hc⟩ := gap_step s a h b g _ step
    rcases ih hn a' h' b' g' hv with hb | hp
    · rcases hc with hc | ⟨_, hnil, hphase⟩
      · exact Or.inl (by omega)
      · simp [hnil] at hb
        exact Or.inr (by omega)
    · exact Or.inr (by omega)

/-- Apart from the locked residue class, a single inserted block can pay for
at most twice its length in periodic target letters. The block need not be erasable. -/
theorem one_gap_dichotomy {s n : Nat} {l g r : Word}
    (ht : l ++ r = run s n) (he : Steps (l ++ g ++ r) []) :
    n ≤ 2*g.length ∨ n % 3 = 1 := by
  have hlen : l.length+r.length = n := by simpa [run_length] using congrArg List.length ht
  have hl := congrArg (List.take l.length) ht
  have hr := congrArg (List.drop l.length) ht
  rw [List.take_append_length, take_run, Nat.min_eq_left (by omega)] at hl
  rw [List.drop_append_length, drop_run, show n-l.length = r.length by omega] at hr
  have hw : l ++ g ++ r = run s l.length ++ g ++ run (s+l.length+0) r.length := by
    rw [Nat.add_zero, ← hr, ← hl]
  simpa [Nat.add_zero, hlen] using frontier_bound s he l.length 0 r.length g hw

/-- A budget counts the letters added at one cut, including an end cut. -/
def OneGapFork (target : Word) (budget : Nat) : Prop :=
  ∃ l g r : Word, l ++ r = target ∧ Steps g [] ∧ Steps (l ++ g ++ r) [] ∧ g.length ≤ budget

/-- The exact one-gap budget for every forward periodic target of length `6*m`. -/
theorem one_gap_budget_iff (s m budget : Nat) :
    OneGapFork (run s (6*m)) budget ↔ 3*m ≤ budget := by
  constructor
  · rintro ⟨l,g,r,ht,_,he,hk⟩
    rcases one_gap_dichotomy ht he with h | h <;> omega
  · intro h
    obtain ⟨l,g,r,ht,hg,he,hk⟩ := one_gap_witness s m
    exact ⟨l,g,r,ht,hg,he,by omega⟩

private theorem one_pair_run (s q : Nat) : ∃ l g r : Word,
    l ++ r = run s (3*q+4) ∧ Steps g [] ∧ Steps (l ++ g ++ r) [] ∧ g.length = 2 := by
  induction q generalizing s with
  | zero =>
    refine ⟨run s 2, [phase s,phase s], run (s+2) 2, (run_append s 2 2).symm,
      pair_tail _, ?_, rfl⟩
    have h₁ : phase s ≠ phase (s+1) := fun e => by have := (phase_eq_iff _ _).1 e; omega
    have h₂ : phase s ≠ phase (s+2) := fun e => by have := (phase_eq_iff _ _).1 e; omega
    have h₃ : phase (s+2+1) = phase s := (phase_eq_iff _ _).2 (by omega)
    simpa only [run, List.cons_append, List.nil_append, h₃] using
      erase_append (sandwich_tail _ _ h₁) (sandwich_tail _ _ h₂)
  | succ q ih =>
    obtain ⟨l,g,r,ht,hg,he,hk⟩ := ih (s+2)
    let t := s+3*q+6
    refine ⟨run s 2 ++ l, g, r ++ run t 1, ?_, hg, ?_, hk⟩
    · have ht' : run s (3*(q+1)+4) = run s 2 ++ (run (s+2) (3*q+4) ++ run t 1) := by
        rw [show 3*(q+1)+4 = 2+((3*q+4)+1) by omega, run_append s 2 _, run_append (s+2) (3*q+4) 1,
          show s+2+(3*q+4) = t by dsimp [t]; omega]
      rw [← ht] at ht'
      simpa [List.append_assoc] using ht'.symm
    · have hc : Steps (run s 2 ++ run t 1) [] := sandwich_shift s t (by dsimp [t]; omega)
      apply Steps.trans _ hc
      simpa [List.append_assoc] using Steps.context (run s 2) (run t 1) he

private theorem eq_of_irreducible_steps {u v : Word} (h : Steps u v) (hg : Good u) : u = v := by
  cases h with
  | refl => rfl
  | tail hs _ => exact (good_no_step _ hg _ hs).elim

theorem phase_one_budget_iff (s q budget : Nat) :
    OneGapFork (run s (3*q+4)) budget ↔ 2 ≤ budget := by
  constructor
  · rintro ⟨l,g,r,ht,hg,he,hk⟩
    cases hg with
    | refl =>
      rw [List.append_nil, ht] at he
      have hl := congrArg List.length (eq_of_irreducible_steps he (run_good _ _))
      simp [run_length] at hl
    | tail hs _ =>
      obtain ⟨i,d,hd,hlen,_,_⟩ := step_cut hs
      omega
  · intro h
    obtain ⟨l,g,r,ht,hg,he,hk⟩ := one_pair_run s q
    exact ⟨l,g,r,ht,hg,he,by omega⟩

private theorem two_letter_fork (s : Nat) : ∃ l g r : Word,
    l ++ r = run s 2 ∧ Steps g [] ∧ Steps (l ++ g ++ r) [] ∧ g.length = 3 ∧ l.length = 1 := by
  have h : phase s ≠ phase (s+1) := fun e => by have := (phase_eq_iff _ _).1 e; omega
  refine ⟨[phase s], [phase s,phase (s+1),phase s], [phase (s+1)], rfl,
    sandwich_tail _ _ h, ?_, rfl, rfl⟩
  have he := erase_append (pair_tail (phase s)) (sandwich_tail _ _ (Ne.symm h))
  exact he

/-- Two erasable gaps of total length five suffice for every positive `6*m` target. -/
theorem two_gap_witness (s m : Nat) (hm : 0 < m) : ∃ l g c k r : Word,
    l ++ c ++ r = run s (6*m) ∧ Steps g [] ∧ Steps k [] ∧
    Steps (l ++ g ++ c ++ k ++ r) [] ∧ g.length = 2 ∧ k.length = 3 ∧ c ≠ [] := by
  let q := 2*m-2
  let t := s+(3*q+4)
  obtain ⟨l,g,u,ht,hg,he,hk⟩ := one_pair_run s q
  obtain ⟨v,j,r,ht',hj,he',hk',hv⟩ := two_letter_fork t
  refine ⟨l,g,u ++ v,j,r,?_,hg,hj,?_,hk,hk',?_⟩
  · have e : run s (6*m) = run s (3*q+4) ++ run t 2 := by
      rw [show 6*m = (3*q+4)+2 by dsimp [q]; omega, run_append]
    rw [e, ← ht, ← ht']
    simp [List.append_assoc]
  · simpa [List.append_assoc] using erase_append he he'
  · intro hn
    have hl := congrArg List.length hn
    simp only [List.length_append, List.length_nil, hv] at hl
    omega

theorem two_gap_keep {l g c k r : Word} (hg : Steps g []) (hk : Steps k []) :
    Steps (l ++ g ++ c ++ k ++ r) (l ++ c ++ r) := by
  have h₁ : Steps (l ++ g ++ c ++ k ++ r) (l ++ c ++ k ++ r) := by
    simpa [List.append_assoc] using Steps.context l (c ++ k ++ r) hg
  have h₂ : Steps (l ++ c ++ k ++ r) (l ++ c ++ r) := by
    simpa [List.append_assoc] using Steps.context (l ++ c) r hk
  exact h₁.trans h₂

end LeanProofs.Results.EraserFork
