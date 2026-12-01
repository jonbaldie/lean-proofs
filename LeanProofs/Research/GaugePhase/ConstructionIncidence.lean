import LeanProofs.Research.GaugePhase.ConstructionCoordinates

namespace LeanProofs.GaugePhase.Construction

variable {n : Nat}

private def hit (j i : Fin n) : Rat := if j = i then 1 else 0

def metric (A : Fin n → Rat) (B : Fin n → Fin n → Rat) : Displ (dim n) := pack A B

/-- A mode uses its private channel and the channel at each incident endpoint. -/
def mode (i : Fin n) : Displ (dim n) :=
  pack (fun j => hit j i) (fun j k => hit j i + hit k i)

theorem dot_coords (A : Fin n → Rat) (B : Fin n → Fin n → Rat) (u v : Displ (dim n)) :
    dot (metric A B) u v =
      total (fun i => A i * u (privateIdx i) * v (privateIdx i)) +
      total (fun i => total (fun j => B i j * u (edgeIdx i j) * v (edgeIdx i j))) := by
  unfold dot
  rw [total_coords]
  simp [metric]

theorem norm_coords (A : Fin n → Rat) (B : Fin n → Fin n → Rat) (q : Displ (dim n)) :
    normSq (metric A B) q =
      total (fun i => A i * q (privateIdx i) * q (privateIdx i)) +
      total (fun i => total (fun j => B i j * q (edgeIdx i j) * q (edgeIdx i j))) :=
  dot_coords A B q q

theorem norm_pack (A : Fin n → Rat) (B : Fin n → Fin n → Rat)
    (y : Fin n → Rat) (z : Fin n → Fin n → Rat) :
    normSq (metric A B) (pack y z) =
      total (fun i => A i * y i * y i) +
      total (fun i => total (fun j => B i j * z i j * z i j)) := by
  simp [norm_coords]

private theorem total_hit (f : Fin n → Rat) (i : Fin n) :
    total (fun j => f j * hit j i) = f i := by
  calc
    _ = total (fun j => if j = i then f j else 0) := by
      apply congrArg total
      funext j
      by_cases h : j = i <;> simp [hit, h]
    _ = _ := total_single i f

private theorem total_incident (f : Fin n → Rat) (c : Rat) (i : Fin n) :
    total (fun j => f j * (c + hit j i)) = c * total f + f i := by
  calc
    _ = total (fun j => c * f j + f j * hit j i) := by
      apply congrArg total
      funext j
      grind
    _ = _ := by rw [total_add, total_mul, total_hit]

theorem dot_mode (A : Fin n → Rat) (B : Fin n → Fin n → Rat)
    (i : Fin n) (q : Displ (dim n)) :
    dot (metric A B) (mode i) q =
      A i * q (privateIdx i) + total (fun j => B i j * q (edgeIdx i j)) +
      total (fun j => B j i * q (edgeIdx j i)) := by
  let P := fun j => A j * q (privateIdx j)
  let W := fun j k => B j k * q (edgeIdx j k)
  rw [dot_coords]
  simp only [mode, pack_private, pack_edge]
  have hp (j) : A j * hit j i * q (privateIdx j) = P j * hit j i := by dsimp [P]; grind
  have he (j k) : B j k * (hit j i + hit k i) * q (edgeIdx j k) =
      W j k * (hit j i + hit k i) := by dsimp [W]; grind
  simp only [hp, he, total_hit, total_incident, total_add]
  have hrow : total (fun j => hit j i * total (W j)) = total (W i) := by
    simpa only [Rat.mul_comm] using (total_hit (fun j => total (W j)) i)
  rw [hrow]
  dsimp [P, W]
  grind

private theorem gram (A : Fin n → Rat) (B : Fin n → Fin n → Rat) (i j : Fin n) :
    dot (metric A B) (mode i) (mode j) =
      A i * hit i j + (hit i j * total (B i) + B i j) +
      (hit i j * total (fun k => B k i) + B j i) := by
  rw [dot_mode]
  simp only [mode, pack_private, pack_edge]
  have hrev (k : Fin n) : hit k j + hit i j = hit i j + hit k j := Rat.add_comm ..
  conv => lhs; arg 2; congr; ext k; rw [hrev]
  rw [total_incident, total_incident]

theorem norm_mode (A : Fin n → Rat) (B : Fin n → Fin n → Rat)
    (hs : ∀ i j, B i j = B j i) (hd : ∀ i, B i i = 0) (i : Fin n) :
    normSq (metric A B) (mode i) = A i + 2 * total (B i) := by
  rw [normSq, gram]
  have hcol : (fun k => B k i) = B i := funext (fun k => hs k i)
  simp [hit, hd, hcol]
  grind

theorem orthogonal_mode (A : Fin n → Rat) (B : Fin n → Fin n → Rat) (i j : Fin n)
    (hij : i ≠ j) (hz : B i j = 0) (hz' : B j i = 0) :
    dot (metric A B) (mode i) (mode j) = 0 := by
  simp [gram, hit, hij, hz, hz', Rat.add_zero]

end LeanProofs.GaugePhase.Construction
