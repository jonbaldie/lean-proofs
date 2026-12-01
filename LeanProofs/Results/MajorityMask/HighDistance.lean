import LeanProofs.Results.MajorityMask.Packing

namespace LeanProofs.Results.MajorityMask

private def zone (n t : Nat) (p : Point) : Nat :=
  if t ≤ p.1 then 0 else if p.2 + t ≤ n then 2 else 1

private theorem zone_lt (n t : Nat) (p : Point) : zone n t p < 3 := by
  unfold zone
  split <;> first | decide | (split <;> decide)

private theorem zone_close {n t : Nat} {p q : Point} (ht : 3*t ≤ n+2)
    (hp : inTriangle n p) (hq : inTriangle n q) (h : zone n t p = zone n t q) :
    mismatch p q ≤ n-t := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,e⟩
  simp only [zone, inTriangle, mismatch, lee, diff] at *
  by_cases ha : t ≤ a <;> by_cases hc : t ≤ c <;>
    by_cases hb : b+t ≤ n <;> by_cases he : e+t ≤ n <;>
    simp [ha,hb,hc,he] at h <;> omega

private theorem mismatch_le_length {n : Nat} {p q : Point} (hp : inTriangle n p)
    (hq : inTriangle n q) : mismatch p q ≤ n := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,e⟩
  simp only [inTriangle, mismatch, lee, diff] at *
  omega

theorem beyond_length (n d : Nat) (hd : n < d) (xs : List (List Bool)) (h : IsCode n d xs) :
    xs.length ≤ 1 := by
  obtain ⟨ps,hm,rfl,hs⟩ := code_points n d xs h
  cases ps with
  | nil => simp
  | cons p ps =>
    cases ps with
    | nil => simp
    | cons q qs =>
      have h₁ := (List.pairwise_cons.mp hs).1 q (by simp)
      have h₂ := mismatch_le_length (hm p (by simp)) (hm q (by simp))
      omega

theorem above_two_thirds (n d : Nat) (hd : 2*n < 3*d) (xs : List (List Bool))
    (h : IsCode n d xs) : xs.length ≤ 3 := by
  by_cases hn : n < d
  · have := beyond_length n d hn xs h; omega
  obtain ⟨ps,hm,rfl,hs⟩ := code_points n d xs h
  let t := n-d+1
  have ht : 3*t ≤ n+2 := by omega
  have hnd : (ps.map (zone n t)).Nodup := by
    apply List.pairwise_map.mpr
    apply hs.imp_of_mem
    intro p q hp hq hsep he
    have hh := zone_close ht (hm p hp) (hm q hq) he
    omega
  have hsub : ps.map (zone n t) ⊆ List.range 3 := by
    intro c hc
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (zone_lt n t p)
  simpa using hnd.length_le_of_subset hsub

theorem three_at_distance (n d : Nat) (hd : 0 < d) (hn : d ≤ n) :
    ∃ xs, IsCode n d xs ∧ xs.length = 3 := by
  let ps : List Point := [(0,0),(0,n),(n,n)]
  refine ⟨ps.map (word n), code_from_points n d ps hd ?_ ?_, rfl⟩
  · simp [ps, inTriangle]
  · simp [ps, mismatch, lee, diff, List.pairwise_cons, hn]

theorem four_iff (n d : Nat) (hd : 0 < d) :
    (∃ xs, IsCode n d xs ∧ 4 ≤ xs.length) ↔ 3*d ≤ 2*n := by
  constructor
  · rintro ⟨xs,hx,hl⟩
    by_cases h : 2*n < 3*d
    · have := above_two_thirds n d h xs hx; omega
    · omega
  · intro h
    let a := 2*d-n
    let ps : List Point := [(0,0),(0,d),(d,d),(a,n)]
    refine ⟨ps.map (word n), code_from_points n d ps hd ?_ ?_, by simp [ps]⟩
    · simp [ps, inTriangle]; omega
    · simp [ps, mismatch, lee, diff, List.pairwise_cons]
      omega

theorem exact_one (n d : Nat) (hd : n < d) :
    (∃ xs, IsCode n d xs ∧ xs.length = 1) ∧ (∀ xs, IsCode n d xs → xs.length ≤ 1) := by
  refine ⟨⟨[word n (0,0)], ?_, rfl⟩, beyond_length n d hd⟩
  simpa using code_from_points n d [(0,0)] (by omega) (by simp [inTriangle]) (by simp)

theorem exact_three (n d : Nat) (hd : 2*n < 3*d) (hn : d ≤ n) :
    (∃ xs, IsCode n d xs ∧ xs.length = 3) ∧ (∀ xs, IsCode n d xs → xs.length ≤ 3) :=
  ⟨three_at_distance n d (by omega) hn, above_two_thirds n d hd⟩

end LeanProofs.Results.MajorityMask
