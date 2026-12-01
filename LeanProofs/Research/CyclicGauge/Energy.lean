import Std

namespace LeanProofs.CyclicGauge

def compliance {α : Type u} (cells : List α) (weight intact degrade loss : α → Rat) : Rat :=
  (cells.map (fun i => weight i / (intact i - degrade i * loss i))).sum

theorem reciprocal_convex (a b U V W : Rat) (ha : 0 < a) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (h : (a+b)*W = b*U+a*V) :
    (a+b) / W ≤ b / U + a / V := by
  have hab : 0 < a+b := by grind
  have hs : 0 ≤ (U-V)*(U-V) := by
    by_cases hUV : 0 ≤ U-V
    · exact Rat.mul_nonneg hUV hUV
    · have hn : 0 ≤ -(U-V) := by grind
      have := Rat.mul_nonneg hn hn
      grind
  have hn : 0 ≤ (a*b)*((U-V)*(U-V)) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)) hs
  have hh := congrArg (fun t : Rat => t * (b*V+a*U)) h
  have hpoly : (a+b) * ((a+b)*U*V) ≤ (a+b) * ((b*V+a*U)*W) := by grind
  have hpoly' : (a+b)*U*V ≤ (b*V+a*U)*W :=
    Rat.le_of_mul_le_mul_left hpoly hab
  apply Rat.le_of_mul_le_mul_right (c := W*U*V) _ (Rat.mul_pos (Rat.mul_pos hW hU) hV)
  have hUi := Rat.mul_inv_cancel U (Rat.ne_of_gt hU)
  have hVi := Rat.mul_inv_cancel V (Rat.ne_of_gt hV)
  have hWi := Rat.mul_inv_cancel W (Rat.ne_of_gt hW)
  grind [Rat.div_def]

theorem compliance_weighted {α : Type u} (cells : List α)
    (weight intact degrade x y z : α → Rat) (a b : Rat)
    (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i ∈ cells, 0 ≤ weight i)
    (hy : ∀ i ∈ cells, 0 < intact i - degrade i * y i)
    (hz : ∀ i ∈ cells, 0 < intact i - degrade i * z i)
    (hm : ∀ i ∈ cells, (a+b)*x i = b*y i+a*z i) :
    (a+b) * compliance cells weight intact degrade x ≤
      b * compliance cells weight intact degrade y + a * compliance cells weight intact degrade z := by
  induction cells with
  | nil => simp [compliance, Rat.mul_zero, Rat.add_zero]
  | cons i is ih =>
    have hi : i ∈ i :: is := by simp
    have hmem : ∀ j ∈ is, j ∈ i :: is := by intro j hj; simp [hj]
    have hU := hy i hi
    have hV := hz i hi
    have hR : (a+b)*(intact i - degrade i*x i) =
        b*(intact i-degrade i*y i) + a*(intact i-degrade i*z i) := by
      have h := hm i hi
      grind
    have hW : 0 < intact i-degrade i*x i := by
      have hp1 := Rat.mul_pos hb hU
      have hp2 := Rat.mul_pos ha hV
      have hs : 0 < a+b := by grind
      apply (Rat.mul_pos_iff_of_pos_left hs).mp
      grind
    have hr := reciprocal_convex a b _ _ _ ha hb hU hV hW hR
    have ht := Rat.mul_le_mul_of_nonneg_left hr (hw i hi)
    have ht' : (a+b)*(weight i/(intact i-degrade i*x i)) ≤
        b*(weight i/(intact i-degrade i*y i)) + a*(weight i/(intact i-degrade i*z i)) := by
      grind [Rat.div_def]
    have htail := ih (fun j hj => hw j (hmem j hj))
      (fun j hj => hy j (hmem j hj)) (fun j hj => hz j (hmem j hj))
      (fun j hj => hm j (hmem j hj))
    simp only [compliance, List.map_cons, List.sum_cons] at *
    grind

theorem compliance_no_peak {α : Type u} (cells : List α)
    (weight intact degrade x y z : α → Rat) (a b : Rat)
    (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i ∈ cells, 0 ≤ weight i)
    (hy : ∀ i ∈ cells, 0 < intact i - degrade i * y i)
    (hz : ∀ i ∈ cells, 0 < intact i - degrade i * z i)
    (hm : ∀ i ∈ cells, (a+b)*x i = b*y i+a*z i) :
    compliance cells weight intact degrade x ≤ compliance cells weight intact degrade y ∨
    compliance cells weight intact degrade x ≤ compliance cells weight intact degrade z := by
  have hs := compliance_weighted cells weight intact degrade x y z a b ha hb hw hy hz hm
  by_cases hy' : compliance cells weight intact degrade x ≤ compliance cells weight intact degrade y
  · exact Or.inl hy'
  · by_cases hz' : compliance cells weight intact degrade x ≤ compliance cells weight intact degrade z
    · exact Or.inr hz'
    · have h1 := Rat.mul_lt_mul_of_pos_left (show compliance cells weight intact degrade y < compliance cells weight intact degrade x by grind) hb
      have h2 := Rat.mul_lt_mul_of_pos_left (show compliance cells weight intact degrade z < compliance cells weight intact degrade x by grind) ha
      grind

end LeanProofs.CyclicGauge
