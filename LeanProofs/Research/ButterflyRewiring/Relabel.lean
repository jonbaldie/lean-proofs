import LeanProofs.Research.ButterflyRewiring.Fiber
import LeanProofs.Research.ButterflyRewiring.Labels
import LeanProofs.Research.ButterflyRewiring.Transport

namespace ButterflyRewiring

private theorem liftLabelPath {d b q r : Nat} {x y : List Kind}
    (p : Path (LabelStep r) x y) (hx : Fiber d b x) (hr : r ≤ q) :
    Path (fun w z => Fiber d b z ∧ removed w z ≤ q) x y := by
  suffices H : Fiber d b y ∧ Path (fun w z => Fiber d b z ∧ removed w z ≤ q) x y from H.2
  induction p with
  | refl => exact ⟨hx, .refl _⟩
  | tail p step ih =>
      obtain ⟨hf,hp⟩ := ih
      have hf' := fiber_perm hf step.1
      exact ⟨hf',hp.tail ⟨hf', Nat.le_trans step.2 hr⟩⟩

private def Axis (d : Nat) (t : Triple) :=
  t = ⟨d,0,0⟩ ∨ t = ⟨0,d,0⟩ ∨ t = ⟨0,0,d⟩

private theorem axis_or_mixed {d b : Nat} {t : Triple} {w : List Kind}
    (hs : Spectral d (b+d) t) (hw : Realizes w t) : Axis d t ∨ HasPivots w := by
  obtain ⟨a,b',c⟩ := t
  have sum := hs.1
  change a + b' + c = d at sum
  have ha : a > 0 → Kind.ab ∈ w := fun h =>
    List.count_pos_iff.mp ((hw .ab).symm ▸ h)
  have hb : b' > 0 → Kind.ac ∈ w := fun h =>
    List.count_pos_iff.mp ((hw .ac).symm ▸ h)
  have hc : c > 0 → Kind.ad ∈ w := fun h =>
    List.count_pos_iff.mp ((hw .ad).symm ▸ h)
  by_cases ea : a = 0 <;> by_cases eb : b' = 0 <;> by_cases ec : c = 0
  all_goals first
    | exact .inr (hasPivots_of_mixed (ha (by omega)) (hb (by omega)) (by decide) (by decide))
    | exact .inr (hasPivots_of_mixed (ha (by omega)) (hc (by omega)) (by decide) (by decide))
    | exact .inr (hasPivots_of_mixed (hb (by omega)) (hc (by omega)) (by decide) (by decide))
    | left; simp_all [Axis]

private theorem axis_of_max_energy {d : Nat} {t : Triple} (h : Spectral d (d*d) t) :
    Axis d t := by
  obtain ⟨a,b,c⟩ := t
  rcases h with ⟨ht,he⟩
  change a+b+c = d at ht
  subst d
  change a*a+b*b+c*c = (a+b+c)*(a+b+c) at he
  simp only [Nat.add_mul, Nat.mul_add] at he
  have hab := Nat.mul_eq_zero.mp (show a*b = 0 by omega)
  have hbc := Nat.mul_eq_zero.mp (show b*c = 0 by omega)
  have hac := Nat.mul_eq_zero.mp (show a*c = 0 by omega)
  rcases hab with rfl | rfl <;> simp_all [Axis] <;> omega

private theorem isolatedAxis {d q} (hd : 2 ≤ d) (hq : q < 4) :
    ¬ QuotConnected d (d*d) q := by
  intro h
  let s : Triple := ⟨d,0,0⟩
  let t : Triple := ⟨0,d,0⟩
  have hs : Spectral d (d*d) s := by simp [Spectral,s,Triple.total, Triple.energy]
  have ht : Spectral d (d*d) t := by simp [Spectral,t,Triple.total, Triple.energy]
  have rigid {x y : Triple} (p : Path (fun x y => Spectral d (d*d) y ∧ x.dist y ≤ q) x y)
      (hx : x = s) : y = s := by
    induction p with
    | refl => exact hx
    | tail _ step ih =>
        have hy := ih
        rcases step with ⟨hz,dist⟩
        rw [hy] at dist
        rcases axis_of_max_energy hz with rfl | rfl | rfl
        · rfl
        all_goals simp [s, Triple.dist] at dist; omega
  have eq := congrArg Triple.a (rigid (h s t hs ht) rfl)
  change 0 = d at eq
  omega

private theorem complementary {w : List Kind} (hl : w.length = 2) (hr : Regular 1 w) :
    ∃ e, w = [e,e.opposite] := by
  cases w with
  | nil => simp at hl
  | cons e w =>
      cases w with
      | nil => simp at hl
      | cons f w =>
          have hw : w = [] := by simpa using hl
          subst w
          refine ⟨e, ?_⟩
          unfold Regular at hr
          cases e <;> cases f <;> first | rfl | (revert hr; decide)

private def bridge : Kind → Kind
  | .ab | .cd => .ac
  | _ => .ab

private theorem complementary_fiber (e : Kind) : Fiber 1 0 [e,e.opposite] := by
  cases e <;> unfold Fiber Regular <;> decide

private theorem connect_complementary {q : Nat} (hq : 2 ≤ q) (e f : Kind) :
    Path (fun w z => Fiber 1 0 z ∧ removed w z ≤ q) [e,e.opposite] [f,f.opposite] := by
  by_cases h : f = e.opposite
  · subst f
    refine ((Path.refl _).tail (z := [bridge e,(bridge e).opposite])
      ⟨complementary_fiber _, Nat.le_trans ?_ hq⟩).tail
      ⟨complementary_fiber _, Nat.le_trans ?_ hq⟩
    all_goals cases e <;> decide
  · refine (Path.refl _).tail ⟨complementary_fiber _, Nat.le_trans ?_ hq⟩
    cases e <;> cases f <;> first | decide | exact (h rfl).elim

theorem relabel_nonaxial {d b q} (hq : 2 ≤ q) (interior : b+d < d*d)
    {t : Triple} {u v : List Kind} (hs : Spectral d (b+d) t)
    (hu : Realizes u t) (hv : Realizes v t) :
    Path (fun w z => Fiber d b z ∧ removed w z ≤ q) u v := by
  rcases axis_or_mixed hs hu with axis | mixed
  · have energy : b+d = d*d := by
      rcases axis with rfl | rfl | rfl <;> simpa [Triple.energy] using hs.2.symm
    omega
  · have perm := (perm_blocks hu).trans (perm_blocks hv).symm
    exact liftLabelPath (perm_two perm mixed) (fiber_of_realizes hu hs) hq

theorem relabel_in_fiber {d b q} (hq : 2 ≤ q) (hc : QuotConnected d (b+d) q)
    {t : Triple} {u v : List Kind} (hs : Spectral d (b+d) t)
    (hu : Realizes u t) (hv : Realizes v t) :
    Path (fun w z => Fiber d b z ∧ removed w z ≤ q) u v := by
  have hp := (perm_blocks hu).trans (perm_blocks hv).symm
  have hf := fiber_of_realizes hu hs
  by_cases h4 : 4 ≤ q
  · exact liftLabelPath (perm_four hp) hf h4
  rcases axis_or_mixed hs hu with axis | mixed
  case inr => exact liftLabelPath (perm_two hp mixed) hf hq
  have energy : b+d = d*d := by
    rcases axis with rfl | rfl | rfl <;> simpa [Triple.energy] using hs.2.symm
  have hd : d < 2 := by
    by_cases small : d < 2
    · exact small
    · exact (isolatedAxis (by omega) (by omega) (energy ▸ hc)).elim
  have huLen := (perm_blocks hu).length_eq.trans (blocks_length t)
  change u.length = 2*t.total at huLen
  rw [hs.1] at huLen
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · have hu0 : u = [] := by simpa using huLen
    have hv0 : v = [] := by simpa using hp.length_eq.symm.trans huLen
    rw [hu0,hv0]
    exact .refl _
  · have hb : b = 0 := by omega
    subst b
    obtain ⟨e,rfl⟩ := complementary (by omega) hf.1
    obtain ⟨f,rfl⟩ := complementary (by simp [← hp.length_eq]) (fiber_of_realizes hv hs).1
    exact connect_complementary hq e f

end ButterflyRewiring
