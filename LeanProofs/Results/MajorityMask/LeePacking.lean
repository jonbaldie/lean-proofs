import LeanProofs.Results.MajorityMask.Distances

namespace LeanProofs.Results.MajorityMask

def diagonal (p : Point) : Nat := p.1 + p.2

def width (p : Point) : Nat := p.2 - p.1

theorem lee_rotated {p q : Point} (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2) :
    lee p q = max (diff (diagonal p) (diagonal q)) (diff (width p) (width q)) := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,e⟩
  simp only [lee, diff, diagonal, width] at *
  by_cases h₁ : a ≤ c <;> by_cases h₂ : b ≤ e <;> omega

private theorem rotated_inj {p q : Point} (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2)
    (hu : diagonal p = diagonal q) (hv : width p = width q) : p = q := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,e⟩
  simp only [diagonal, width] at *
  apply Prod.ext <;> omega

private theorem same_parity (p : Point) (h : p.1 ≤ p.2) : diagonal p % 2 = width p % 2 := by
  simp only [diagonal, width]; omega

def cells (d : Nat) : Nat := ((d+1)/2)*((d+1)/2) + (d/2)*(d/2)

theorem cells_even (r : Nat) : cells (2*r) = (2*r)*r := by
  have h : (2*r+1)/2 = r := by omega
  unfold cells; rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [Nat.mul_assoc, Nat.two_mul]

theorem cells_odd (r : Nat) : 2*cells (2*r+1) = (2*r+1)*(2*r+1)+1 := by
  have h₁ : (2*r+1+1)/2 = r+1 := by omega
  have h₂ : (2*r+1)/2 = r := by omega
  unfold cells; rw [h₁,h₂]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one, Nat.one_mul]
  simp only [Nat.mul_left_comm r 2]
  omega

private def rowAt (b : Nat) : List Point := (List.range (b+1)).map (·,b)

def triangle : Nat → List Point
  | 0 => [(0,0)]
  | n+1 => triangle n ++ rowAt (n+1)

private theorem mem_rowAt (p : Point) (b : Nat) : p ∈ rowAt b ↔ p.1 ≤ b ∧ p.2 = b := by
  rcases p with ⟨a,c⟩
  simp [rowAt, List.mem_map, Prod.mk.injEq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx,rfl⟩; exact ⟨a,hx,rfl,rfl⟩

theorem mem_triangle (n : Nat) (p : Point) : p ∈ triangle n ↔ inTriangle n p := by
  induction n with
  | zero =>
    rcases p with ⟨a,b⟩; simp [triangle, inTriangle, Prod.mk.injEq]
    omega
  | succ n ih =>
    simp only [triangle, List.mem_append, ih, mem_rowAt, inTriangle]
    omega

theorem triangle_nodup (n : Nat) : (triangle n).Nodup := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [triangle, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · apply List.nodup_range.map
      intro a b h e
      exact h (congrArg Prod.fst e)
    · intro p hp q hq e
      subst q
      have h₁ := (mem_triangle _ _).mp hp
      have h₂ := (mem_rowAt _ _).mp hq
      unfold inTriangle at h₁
      omega

theorem triangle_size (n : Nat) : 2*(triangle n).length = (n+1)*(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [triangle, rowAt, List.length_append, List.length_map, List.length_range]
    simp only [Nat.mul_add, Nat.add_mul] at *
    omega

private def paritySquare (d e : Nat) : List Point :=
  (List.range d).flatMap fun u => (List.range d).map fun v => (2*u+e,2*v+e)

private theorem square_size (d e : Nat) : (paritySquare d e).length = d*d := by
  generalize hx : List.range d = xs
  have hl : xs.length = d := by rw [← hx]; simp
  have aux (xs : List Nat) :
      (xs.flatMap fun u => (List.range d).map fun v => (2*u+e,2*v+e)).length = xs.length*d := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      omega
  simpa [paritySquare, hx, hl] using aux xs

private theorem square_mem {d e : Nat} {p : Point} (hp : p ∈ paritySquare d e) :
    ∃ i < d, ∃ j < d, p = (2*i+e,2*j+e) := by
  simpa [paritySquare, List.mem_flatMap, List.mem_map, List.mem_range, eq_comm] using hp

private theorem square_nodup (d e : Nat) : (paritySquare d e).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro i _
    apply List.nodup_range.map
    intro a b h he
    have hh := congrArg Prod.snd he
    exact h (by simp at hh; omega)
  · exact List.nodup_range.imp (by
      intro a b h p hp q hq he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      have hh := congrArg Prod.fst he
      exact h (by simp at hh; omega))

private def tile (d : Nat) : List Point := paritySquare ((d+1)/2) 0 ++ paritySquare (d/2) 1

private theorem tile_mem {d : Nat} {p : Point} (h : p ∈ tile d) :
    p.1 < d ∧ p.2 < d ∧ p.1 % 2 = p.2 % 2 := by
  obtain hh | hh := List.mem_append.mp h
  · obtain ⟨i,hi,j,hj,rfl⟩ := square_mem hh
    simp; omega
  · obtain ⟨i,hi,j,hj,rfl⟩ := square_mem hh
    simp; omega

private theorem tile_nodup (d : Nat) : (tile d).Nodup := by
  rw [tile, List.nodup_append]
  refine ⟨square_nodup _ _, square_nodup _ _, ?_⟩
  intro p hp q hq he
  obtain ⟨i,_,j,_,rfl⟩ := square_mem hp
  obtain ⟨k,_,l,_,rfl⟩ := square_mem hq
  have hh := congrArg Prod.fst he
  omega

private def padded (d : Nat) (p : Point) : Point :=
  ((p.1 + 2*(d/2) - p.2)/2, (p.1 + 2*(d/2) + p.2)/2)

def margin (d : Nat) : Nat := d/2 + (d-1)

private theorem padded_data {d : Nat} {p : Point} (hp : p ∈ tile d) :
    inTriangle (margin d) (padded d p) ∧
    diagonal (padded d p) = p.1 + 2*(d/2) ∧ width (padded d p) = p.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := tile_mem hp
  simp only [inTriangle, margin, padded, diagonal, width]
  omega

private def translate (p q : Point) : Point := (p.1+q.1,p.2+q.2)

private theorem translate_bound {n m : Nat} {p q : Point} (hp : inTriangle n p)
    (hq : inTriangle m q) : inTriangle (n+m) (translate p q) := by
  simp only [inTriangle, translate] at *; omega

private theorem translate_collision {d : Nat} {p q x y : Point}
    (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2) (hx : x ∈ tile d) (hy : y ∈ tile d)
    (h : translate p (padded d x) = translate q (padded d y)) : lee p q < d := by
  have he₁ := congrArg diagonal h
  have he₂ := congrArg width h
  obtain ⟨hx₁,hx₂,_⟩ := tile_mem hx
  obtain ⟨hy₁,hy₂,_⟩ := tile_mem hy
  obtain ⟨hpx,hxU,hxV⟩ := padded_data hx
  obtain ⟨hpy,hyU,hyV⟩ := padded_data hy
  have hd (p q : Point) : diagonal (translate p q) = diagonal p + diagonal q := by
    simp [diagonal, translate]; omega
  have hv (p q : Point) (h₁ : p.1 ≤ p.2) (h₂ : q.1 ≤ q.2) :
      width (translate p q) = width p + width q := by
    simp [width, translate]; omega
  rw [hd, hd, hxU, hyU] at he₁
  rw [hv _ _ hp hpx.1, hv _ _ hq hpy.1, hxV, hyV] at he₂
  rw [lee_rotated hp hq]
  unfold diff
  omega

theorem lee_upper (n d : Nat) (xs : List Point) (hm : ∀ p ∈ xs, inTriangle n p)
    (hd : xs.Pairwise (fun p q => d ≤ lee p q)) :
    cells d * xs.length ≤ (triangle (n+margin d)).length := by
  let f := fun p => (tile d).map (fun q => translate p (padded d q))
  have hnd : (xs.flatMap f).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨?_, hd.imp_of_mem ?_⟩
    · intro p _
      apply List.pairwise_map.mpr
      apply (tile_nodup d).imp_of_mem
      intro x y hx hy hxy e
      have h₁ := congrArg Prod.fst e
      have h₂ := congrArg Prod.snd e
      simp only [translate, Nat.add_right_inj] at h₁ h₂
      have hh : padded d x = padded d y := Prod.ext h₁ h₂
      obtain ⟨_,hxU,hxV⟩ := padded_data hx
      obtain ⟨_,hyU,hyV⟩ := padded_data hy
      rw [hh, hyU] at hxU
      rw [hh, hyV] at hxV
      exact hxy (Prod.ext (by omega) hxV.symm)
    · intro p q hp hq hsep a ha b hb he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact Nat.not_lt_of_ge hsep (translate_collision (hm p hp).1 (hm q hq).1 hx hy he)
  have hsub : xs.flatMap f ⊆ triangle (n+margin d) := by
    intro a ha
    obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp ha
    obtain ⟨q,ht,rfl⟩ := List.mem_map.mp (show a ∈ (tile d).map _ from hq)
    exact (mem_triangle _ _).mpr (translate_bound (hm p hp) (padded_data ht).1)
  have hlen : (xs.flatMap f).length = cells d * xs.length := by
    have ht : (tile d).length = cells d := by simp [tile, square_size, cells]
    clear hnd hsub hm hd
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, f,
        List.length_map, ht, ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  simpa only [hlen] using hnd.length_le_of_subset hsub

private theorem close_mod {a b m : Nat} (h : diff a b < m) (he : a % m = b % m) : a = b := by
  obtain ⟨i,j,hij⟩ := Nat.mod_eq_mod_iff.mp he
  unfold diff at h
  by_cases h₁ : i < j
  · have h₂ := Nat.mul_le_mul_right m (show i+1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₂
    omega
  · by_cases h₂ : j < i
    · have h₃ := Nat.mul_le_mul_right m (show j+1 ≤ i by omega)
      rw [Nat.add_mul, Nat.one_mul] at h₃
      omega
    · have e : i = j := by omega
      subst j
      omega

private theorem radix_bound {r x y m : Nat} (hx : x < m) (hy : y < r) : x*r+y < m*r := by
  have h := Nat.mul_le_mul_right r (show x+1 ≤ m by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

private theorem radix_inj {r x y x' y' : Nat} (hy : y < r) (hy' : y' < r)
    (he : x*r+y = x'*r+y') : x = x' ∧ y = y' := by
  by_cases hx : x < x'
  · have h := radix_bound hx hy
    omega
  · by_cases hx' : x' < x
    · have h := radix_bound hx' hy'
      omega
    · have h : x = x' := by omega
      subst x'
      omega

def color (d : Nat) (p : Point) : Nat :=
  if d % 2 = 0 then (diagonal p % d)*(d/2) + (width p % d)/2
  else ((d*diagonal p + width p)/2) % cells d

theorem color_lt {d : Nat} (hd : 0 < d) (p : Point) : color d p < cells d := by
  unfold color
  split
  · rename_i h
    have e : d = 2*(d/2) := by omega
    generalize d/2 = r at e
    subst d
    rw [cells_even]
    have hu := Nat.mod_lt (diagonal p) hd
    have hv := Nat.mod_lt (width p) hd
    exact radix_bound hu (by omega)
  · exact Nat.mod_lt _ (by
      unfold cells
      have h : 0 < (d+1)/2 := by omega
      have h' := Nat.mul_pos h h
      omega)

private theorem close_score {d a b c e : Nat} (hd : 0 < d) (h₁ : diff a c < d) (h₂ : diff b e < d) :
    diff (d*a+b) (d*c+e) < d*d + 1 := by
  unfold diff at h₁ h₂ ⊢
  have h₁' : d*a ≤ d*(c+(d-1)) := Nat.mul_le_mul_left _ (by omega)
  have h₂' : d*c ≤ d*(a+(d-1)) := Nat.mul_le_mul_left _ (by omega)
  have hd' : d*(d-1)+d = d*d := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  rw [Nat.mul_add] at h₁' h₂'
  omega

theorem color_separates {d : Nat} (hd : 0 < d) {p q : Point} (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2)
    (hc : color d p = color d q) (hne : p ≠ q) : d ≤ lee p q := by
  apply Nat.le_of_not_gt
  intro hl
  rw [lee_rotated hp hq] at hl
  have hu : diff (diagonal p) (diagonal q) < d := by omega
  have hv : diff (width p) (width q) < d := by omega
  apply hne
  unfold color at hc
  split at hc
  · rename_i h
    have he : d = 2*(d/2) := by omega
    have hdiv : 2 ∣ d := ⟨d/2, he⟩
    have h₁ := Nat.mod_lt (width p) hd
    have h₂ := Nat.mod_lt (width q) hd
    obtain ⟨hU,hV⟩ := radix_inj (show (width p % d)/2 < d/2 by omega)
      (show (width q % d)/2 < d/2 by omega) hc
    have hVp : width p % d % 2 = width q % d % 2 := by
      rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv, ← same_parity p hp, ← same_parity q hq,
        ← Nat.mod_mod_of_dvd (diagonal p) hdiv, ← Nat.mod_mod_of_dvd (diagonal q) hdiv, hU]
    exact rotated_inj hp hq (close_mod hu hU) (close_mod hv (Nat.ext_div_mod hV hVp))
  · rename_i h
    have he : d = 2*(d/2)+1 := by omega
    have hk : 2*cells d = d*d+1 := by
      have h' := cells_odd (d/2)
      rwa [← he] at h'
    have hS := close_score hd hu hv
    have hP := same_parity p hp
    have hQ := same_parity q hq
    have hmod : d % 2 = 1 := by omega
    have h₁ : (d*diagonal p + width p)%2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hmod, Nat.one_mul]; omega
    have h₂ : (d*diagonal q + width q)%2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hmod, Nat.one_mul]; omega
    have hs := close_mod (show diff ((d*diagonal p+width p)/2) ((d*diagonal q+width q)/2) < cells d by
      unfold diff at *; omega) hc
    have hscore := Nat.ext_div_mod hs (h₁.trans h₂.symm)
    have hu' : diagonal p = diagonal q := by
      by_cases h₁ : diagonal p < diagonal q
      · have h₂ := Nat.mul_le_mul_left d (show diagonal p + 1 ≤ diagonal q by omega)
        rw [Nat.mul_add, Nat.mul_one] at h₂
        unfold diff at hv
        omega
      · by_cases h₂ : diagonal q < diagonal p
        · have h₃ := Nat.mul_le_mul_left d (show diagonal q + 1 ≤ diagonal p by omega)
          rw [Nat.mul_add, Nat.mul_one] at h₃
          unfold diff at hv
          omega
        · omega
    apply rotated_inj hp hq hu'
    rw [hu'] at hscore
    omega

end LeanProofs.Results.MajorityMask
