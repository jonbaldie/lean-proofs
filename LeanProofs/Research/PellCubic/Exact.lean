import LeanProofs.Research.PellCubic.Bands
import LeanProofs.Research.PellCubic.Loss

namespace PellCubic.Bands
open Edit

private theorem sizes (z : Edit) :
    0 ≤ z.p ∧ 0 ≤ z.n ∧ 0 ≤ z.l ∧ 0 ≤ z.v ∧ 0 ≤ z.outward := by
  rcases z with ⟨s, k, t⟩
  cases s <;> cases k <;> simp [p, n, l, v, outward, Edit.t, Int.sq_nonneg]

private theorem zero_band (xs : List Edit) (f : Edit → Int)
    (nonneg : ∀ z, 0 ≤ f z) (hz : sum xs f = 0) :
    ∀ z ∈ xs, f z = 0 := by
  intro z h
  have := member_le xs f (fun z _ => nonneg z) z h
  have := nonneg z
  omega

private theorem zero_sum (xs : List Edit) (f : Edit → Int) (hz : ∀ z ∈ xs, f z = 0) :
    sum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum_cons, hz x (by simp), ih (fun z h => hz z (by simp [h]))]
    rfl

private theorem square_balance (xs : List Edit)
    (hl : ∀ z ∈ xs, z.l = 0) (hv : ∀ z ∈ xs, z.v = 0) :
    sum xs (fun z => z.b^2*z.e) =
      sum xs (fun z => z.p^2) - sum xs (fun z => z.n^2) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    have hl' := hl z (by simp)
    have hv' := hv z (by simp)
    have hs := ih (fun t ht => hl t (by simp [ht])) (fun t ht => hv t (by simp [ht]))
    have h : z.b^2*z.e = z.p^2-z.n^2 := by
      rcases z with ⟨s, k, t⟩
      cases s <;> cases k <;> simp [p,n,l,v,b,e,Edit.t] at * <;> grind
    simp only [sum_cons]
    omega

private theorem map_nonneg (xs : List Edit) (f : Edit → Int) (hf : ∀ z, 0 ≤ f z) :
    ∀ t ∈ xs.map f, 0 ≤ t := by
  intro t ht
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
  exact hf z

theorem exactCenter (xs : List Edit) (r h : Int) (hh : 0 < h) (hr : h < r)
    (away : sum xs l + sum xs v = 0)
    (first : sum xs (fun z => z.b*z.e) = 2*h)
    (square : sum xs (fun z => z.b^2*z.e) = 0) :
    2*h*(r^2-h^2) ≤ sum xs (cost r) ∧
    (sum xs (cost r) = 2*h*(r^2-h^2) →
      ∀ z ∈ xs, z.t = 0 ∨ (z.t = h ∧ z.region = .center)) := by
  obtain ⟨_,_,hl,hv,ho⟩ := size_bounds xs r
  have zl := zero_band xs l (fun z => (sizes z).2.2.1) (by omega)
  have zv := zero_band xs v (fun z => (sizes z).2.2.2.1) (by omega)
  have hs := square_balance xs zl zv
  have ⟨hb,_,_,costEq⟩ := sums xs r
  have budget : sum xs p + sum xs n = 2*h := by omega
  have squares : sum xs (fun z => z.p^2) = sum xs (fun z => z.n^2) := by omega
  have hc := Loss.center (xs.map p) (xs.map n) h hh
      (map_nonneg xs p fun z => (sizes z).1) (map_nonneg xs n fun z => (sizes z).2.1)
      budget
  simp only [List.map_map, Function.comp_def] at hc
  obtain ⟨hcb, hce⟩ := hc squares
  change sum xs (fun z => z.p^3) + sum xs (fun z => z.n^3) ≤ 2*h^3 at hcb
  have osl := zero_sum xs (fun z => 3*r*z.l^2-z.l^3) (by intro z hz; simp [zl z hz])
  have osv := zero_sum xs (fun z => 3*r*z.v^2-z.v^3) (by intro z hz; simp [zv z hz])
  rw [budget, away, osl, osv] at costEq
  have outPos := Int.mul_nonneg (show 0 ≤ 6*r by omega) ho
  have halg : 2*h*(r^2-h^2) = r^2*(2*h)-2*h^3 := by grind
  simp only [Int.mul_zero, Int.add_zero] at costEq
  constructor
  · omega
  · intro heq z hz
    have eq : sum xs (fun z => z.p^3) + sum xs (fun z => z.n^3) = 2*h^3 := by omega
    have ep := hce eq (p z) (List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
    have en := hce eq (n z) (List.mem_append_right _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
    have el := zl z hz
    have ev := zv z hz
    rcases z with ⟨s, k, t⟩
    cases s <;> cases k <;> simp [p,n,l,v,Edit.t] at ep en el ev ⊢ <;> omega

theorem exactOuter (xs : List Edit) (r h : Int) (hh : 0 < h) (hr : h < r)
    (away : sum xs p + sum xs n = 0)
    (first : sum xs (fun z => z.b*z.e) = -2*h)
    (mixed : sum xs (fun z => z.a*z.b*z.e) = 0) :
    2*h*(r-h)*(2*r-h) ≤ sum xs (cost r) ∧
    (sum xs (cost r) = 2*h*(r-h)*(2*r-h) →
      ∀ z ∈ xs, z.t = 0 ∨ (z.t = h ∧
        ((z.region = .left ∧ z.positive = false) ∨
         (z.region = .right ∧ z.positive = true)))) := by
  obtain ⟨hp,hn,_,_,ho⟩ := size_bounds xs r
  have zp := zero_band xs p (fun z => (sizes z).1) (by omega)
  have zn := zero_band xs n (fun z => (sizes z).2.1) (by omega)
  have ⟨hb,hm,_,costEq⟩ := sums xs r
  have ls : sum xs l = h := by omega
  have vs : sum xs v = h := by omega
  have ol := Loss.outer (xs.map l) h r hh hr (map_nonneg xs l fun z => (sizes z).2.2.1) ls
  have ov := Loss.outer (xs.map v) h r hh hr (map_nonneg xs v fun z => (sizes z).2.2.2.1) vs
  simp only [List.map_map, Function.comp_def] at ol ov
  obtain ⟨olb,ole⟩ := ol
  obtain ⟨ovb,ove⟩ := ov
  change sum xs (fun z => 3*r*z.l^2-z.l^3) ≤ _ at olb
  change sum xs (fun z => 3*r*z.v^2-z.v^3) ≤ _ at ovb
  have cp := zero_sum xs (fun z => z.p^3) (by intro z hz; simp [zp z hz])
  have cn := zero_sum xs (fun z => z.n^3) (by intro z hz; simp [zn z hz])
  rw [away, ls, vs, cp, cn] at costEq
  simp only [Int.zero_add] at costEq
  have outPos := Int.mul_nonneg (show 0 ≤ 6*r by omega) ho
  have halg : 2*h*(r-h)*(2*r-h) = r^2*(2*(h+h))-2*(3*r*h^2-h^3) := by grind
  constructor
  · omega
  · intro eq z hz
    have leq : sum xs (fun z => 3*r*z.l^2-z.l^3) = 3*r*h^2-h^3 := by omega
    have veq : sum xs (fun z => 3*r*z.v^2-z.v^3) = 3*r*h^2-h^3 := by omega
    have ep := zp z hz
    have en := zn z hz
    have el := ole leq (l z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    have ev := ove veq (v z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    have outZero : sum xs outward = 0 := by
      by_cases heq : sum xs outward = 0
      · exact heq
      · have := Int.mul_pos (show 0 < 6*r by omega) (show 0 < sum xs outward by omega)
        omega
    have eo := zero_band xs outward (fun z => (sizes z).2.2.2.2) outZero z hz
    rcases z with ⟨s,k,t⟩
    cases s <;> cases k <;> simp [p,n,l,v,outward,Edit.t, Int.pow_succ, Int.mul_eq_zero] at ep en el ev eo ⊢ <;> omega

end PellCubic.Bands
