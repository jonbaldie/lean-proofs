import LeanProofs.Results.MajorityMask.LeePacking

namespace LeanProofs.Results.MajorityMask

def IsCode (n d : Nat) (xs : List (List Bool)) : Prop :=
  xs.Nodup ∧ (∀ x ∈ xs, quiet x ∧ x.length = 3*n ∧ ones x = n) ∧
  xs.Pairwise (fun x y => 2*d ≤ hamming x y)

private theorem recover (n : Nat) (xs : List (List Bool))
    (h : ∀ x ∈ xs, quiet x ∧ x.length = 3*n ∧ ones x = n) :
    ∃ ps : List Point, (∀ p ∈ ps, inTriangle n p) ∧ xs = ps.map (word n) := by
  induction xs with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons x xs ih =>
    obtain ⟨hq,hl,hw⟩ := h x (by simp)
    obtain ⟨p,hp,rfl⟩ := saturated_word n x hq hl hw
    obtain ⟨ps,hps,rfl⟩ := ih (by intro y hy; exact h y (List.mem_cons_of_mem _ hy))
    exact ⟨p::ps, by simpa [List.forall_mem_cons] using And.intro hp hps, rfl⟩

theorem code_points (n d : Nat) (xs : List (List Bool)) (h : IsCode n d xs) :
    ∃ ps : List Point, (∀ p ∈ ps, inTriangle n p) ∧ xs = ps.map (word n) ∧
      ps.Pairwise (fun p q => d ≤ mismatch p q) := by
  obtain ⟨ps,hp,rfl⟩ := recover n xs h.2.1
  refine ⟨ps,hp,rfl,(List.pairwise_map.mp h.2.2).imp_of_mem ?_⟩
  intro p q hmp hmq hsep
  rw [hamming_word n p q (hp p hmp) (hp q hmq)] at hsep
  omega

theorem code_from_points (n d : Nat) (ps : List Point) (hd : 0 < d)
    (hm : ∀ p ∈ ps, inTriangle n p) (hs : ps.Pairwise (fun p q => d ≤ mismatch p q)) :
    IsCode n d (ps.map (word n)) := by
  refine ⟨List.pairwise_map.mpr (hs.imp_of_mem ?_), ?_, List.pairwise_map.mpr (hs.imp_of_mem ?_)⟩
  · intro p q hp hq hsep he
    have he' := word_injective_on (hm p hp) (hm q hq) he
    rw [he', mismatch_self] at hsep
    omega
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact word_saturated n p (hm p hp)
  · intro p q hp hq hsep
    rw [hamming_word n _ _ (hm p hp) (hm q hq)]
    omega

theorem packing_upper (n d : Nat) (xs : List (List Bool)) (h : IsCode n d xs) :
    cells d * xs.length ≤ (triangle (n+margin d)).length := by
  obtain ⟨ps,hp,rfl,hm⟩ := code_points n d xs h
  have hd : ps.Pairwise (fun p q => d ≤ lee p q) := by
    apply hm.imp
    intro p q hsep
    exact Nat.le_trans hsep (mismatch_le_lee p q)
  simpa using lee_upper n d ps hp hd

private theorem fiber_bound {α : Type} (col : α → Nat) (xs : List α) (k s : Nat)
    (hc : ∀ x ∈ xs, col x < k) (hs : ∀ j < k, (xs.filter fun x => col x == j).length ≤ s) :
    xs.length ≤ k*s := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => have := hc x (by simp); omega
  | succ k ih =>
    let same := fun x => col x == k
    let ys := xs.filter (fun x => !same x)
    have hb : ∀ x ∈ ys, col x < k := by
      intro x hx
      have he : x ∈ xs ∧ col x ≠ k := by simpa [ys,same] using hx
      have := hc x he.1
      omega
    have hy : ys.length ≤ k*s := by
      apply ih ys hb
      intro j hj
      have he : ys.filter (fun x => col x == j) = xs.filter (fun x => col x == j) := by
        simp only [ys, same, List.filter_filter]
        congr 1
        funext x
        cases h : col x == j
        · simp
        · have hx : col x = j := by simpa using h
          simp [hx, show j ≠ k by omega]
      rw [he]; exact hs j (by omega)
    have hl : xs.length = (xs.filter same).length + ys.length := by
      have he : (fun x => decide (¬same x = true)) = (fun x => !same x) := by
        funext x; cases same x <;> decide
      simpa only [ys, List.countP_eq_length_filter, he] using List.length_eq_countP_add_countP same (l := xs)
    have ht := hs k (by omega)
    change (xs.filter same).length ≤ s at ht
    rw [Nat.succ_mul]; omega

private theorem max_index (f : Nat → Nat) (k : Nat) : ∃ c ≤ k, ∀ j ≤ k, f j ≤ f c := by
  induction k with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_⟩
    intro j hj
    have e : j = 0 := by omega
    exact e ▸ Nat.le_refl _
  | succ k ih =>
    obtain ⟨c,hc,hmax⟩ := ih
    by_cases h : f c ≤ f (k+1)
    · refine ⟨k+1, by omega, ?_⟩
      intro j hj
      by_cases hj' : j = k+1
      · simp [hj']
      · exact Nat.le_trans (hmax j (by omega)) h
    · refine ⟨c, by omega, ?_⟩
      intro j hj
      by_cases hj' : j = k+1
      · rw [hj']; omega
      · exact hmax j (by omega)

private def interior (n d : Nat) : List Point :=
  (triangle (n-d/2)).map fun p => (p.1,p.2+d/2)

private theorem interior_data {n d : Nat} (hn : d/2 ≤ n) {p : Point} (hp : p ∈ interior n d) :
    inTriangle n p ∧ p.1 + d/2 ≤ p.2 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have h := (mem_triangle _ _).mp hq
  simp only [inTriangle] at *; omega

private theorem interior_nodup (n d : Nat) : (interior n d).Nodup := by
  apply (triangle_nodup _).map
  intro a b h e
  apply h
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  exact Prod.ext e₁ (by simpa using e₂)

def construction (n d c : Nat) : List (List Bool) :=
  ((interior n d).filter fun p => color d p == c).map (word n)

theorem construction_code (n d c : Nat) (hd : 0 < d) (hn : d/2 ≤ n) : IsCode n d (construction n d c) := by
  let ps := (interior n d).filter fun p => color d p == c
  have hm (p : Point) (hp : p ∈ ps) : inTriangle n p ∧ p.1 + d/2 ≤ p.2 ∧ color d p = c := by
    obtain ⟨hi,hc⟩ := List.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := interior_data hn hi
    exact ⟨h₁,h₂,by simpa using hc⟩
  have hnd := (interior_nodup n d).filter (fun p => color d p == c)
  apply code_from_points n d ps hd (fun p hp => (hm p hp).1)
  apply hnd.imp_of_mem
  intro p q hp hq hne
  obtain ⟨hp₁,hp₂,hp₃⟩ := hm p hp
  obtain ⟨hq₁,hq₂,hq₃⟩ := hm q hq
  have hl := color_separates hd hp₁.1 hq₁.1 (hp₃.trans hq₃.symm) hne
  exact mismatch_interior hp₂ hq₂ hl

theorem packing_lower (n d : Nat) (hd : 0 < d) (hn : d/2 ≤ n) :
    ∃ c < cells d, IsCode n d (construction n d c) ∧
      (triangle (n-d/2)).length ≤ cells d * (construction n d c).length := by
  let f := fun j => ((interior n d).filter fun p => color d p == j).length
  obtain ⟨c,hc,hm⟩ := max_index f (cells d - 1)
  have hk : 0 < cells d := by have := color_lt hd (0,0); omega
  refine ⟨c, by omega, construction_code n d c hd hn, ?_⟩
  have hh := fiber_bound (color d) (interior n d) (cells d) (f c) (by intro p _; exact color_lt hd p)
    (by intro j hj; exact hm j (by omega))
  simpa [construction, interior, f] using hh

private theorem attained_on_bounded {P : Nat → Prop} (k : Nat)
    (h₀ : P 0) (hb : ∀ j, P j → j ≤ k) : ∃ j, P j ∧ ∀ i, P i → i ≤ j := by
  classical
  induction k with
  | zero => exact ⟨0,h₀,hb⟩
  | succ k ih =>
    by_cases h : P (k+1)
    · exact ⟨k+1,h,hb⟩
    · apply ih
      intro j hj
      have hle := hb j hj
      have hne : j ≠ k+1 := fun e => h (e ▸ hj)
      omega

theorem maximum_packing (n d : Nat) (hd : 0 < d) (hn : d/2 ≤ n) :
    ∃ xs : List (List Bool), IsCode n d xs ∧ (∀ ys, IsCode n d ys → ys.length ≤ xs.length) ∧
      (n-d/2+1)*(n-d/2+2) ≤ 2*cells d*xs.length ∧
      2*cells d*xs.length ≤ (n+margin d+1)*(n+margin d+2) := by
  let P := fun j => ∃ xs, IsCode n d xs ∧ xs.length = j
  obtain ⟨j,⟨xs,hxs,rfl⟩,hmax⟩ := attained_on_bounded (triangle (n+margin d)).length
    (P := P) ⟨[], by simp [IsCode], rfl⟩ (by
      rintro j ⟨xs,hxs,rfl⟩
      have hk : 0 < cells d := by have := color_lt hd (0,0); omega
      exact Nat.le_trans (Nat.le_mul_of_pos_left xs.length hk) (packing_upper n d xs hxs))
  obtain ⟨c,_,hc,hlo⟩ := packing_lower n d hd hn
  have hbest := hmax _ ⟨construction n d c,hc,rfl⟩
  have hl := Nat.mul_le_mul_left (cells d) hbest
  have hu := packing_upper n d xs hxs
  refine ⟨xs,hxs,fun ys hys => hmax _ ⟨ys,hys,rfl⟩,?_ ,?_⟩
  · rw [← triangle_size, Nat.mul_assoc]; omega
  · rw [← triangle_size, Nat.mul_assoc]; omega

theorem unsafe_strip_iff (n d t : Nat) :
    (∃ p q, inTriangle n p ∧ inTriangle n q ∧ t ≤ width p ∧ t ≤ width q ∧
      d ≤ lee p q ∧ hamming (word n p) (word n q) < 2*d) ↔
    t < d/2 ∧ (d+1)/2 + t ≤ n := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,e⟩,hp,hq,htp,htq,hl,hh⟩
    rw [hamming_word n _ _ hp hq] at hh
    simp only [inTriangle, width, mismatch, lee, diff] at *
    by_cases h₁ : b < c <;> by_cases h₂ : e < a <;> omega
  · rintro ⟨ht,hn⟩
    let z := (d+1)/2
    let p : Point := (0,t)
    let q : Point := (z,z+t)
    have hp : inTriangle n p := by simp [p, inTriangle]; omega
    have hq : inTriangle n q := by simp [q, inTriangle, z]; omega
    refine ⟨p,q,hp,hq,by simp [p,width], by simp [q,width], ?_, ?_⟩
    · simp [p,q,lee,diff,z]; omega
    · rw [hamming_word n p q hp hq]
      simp [p,q,mismatch,lee,diff,z]; omega

example : mismatch (0,0) (1,2) = 2 ∧ lee (0,0) (1,2) = 3 ∧
    color 3 (0,0) = color 3 (1,2) := by decide

example : construction 7 3 0 =
    ([(1,2), (2,4), (0,5), (3,6), (1,7), (6,7)] : List Point).map (word 7) := by decide

end LeanProofs.Results.MajorityMask
