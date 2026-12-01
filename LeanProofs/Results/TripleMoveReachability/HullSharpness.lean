import LeanProofs.Results.TripleMoveReachability.ListUnitPath

namespace LeanProofs.TripleMoves

private theorem locked_center {allowed : (Nat → Int) → Prop} {j : Nat}
    (lock : ∀ q, allowed q → curvature q j = 0)
    (path : CoeffPath allowed n k p r) : p (j+1) = r (j+1) := by
  induction path with
  | refl => rfl
  | @step p site s q k r hp _ _ unit update tail ih =>
    have hq : allowed q := by cases tail with
      | refl h => exact h
      | step h => exact h
    have hn : site ≠ j+1 := by
      intro h
      subst site
      have hz₁ := lock p hp
      have hz₂ := lock q hq
      rw [show q = fun i => p i + impulse (j+1) s i from funext update, curvature_add] at hz₂
      have he : curvature (impulse (j+1) s) j = -2*s := by
        simp [curvature, impulse]
        omega
      rw [he, hz₁] at hz₂
      rcases unit with h | h <;> omega
    have hu := update (j+1)
    rw [impulse, ite_eq_right hn.symm, Int.add_zero] at hu
    exact hu.symm.trans ih

private theorem observe_displace (xs : List Int) (q : Nat → Int) {j : Nat} (h : j < xs.length) :
    (displace xs q)[j]?.getD 0 = xs[j]?.getD 0 + curvature q j := by
  have h' : j < (displace xs q).length := by simpa using h
  simp [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h']

/-- Lock any interior entry of a row of length at least four. Some compatible
endpoint agrees at that entry but cannot be reached without moving it, even with detours. -/
theorem locked_interior_obstruction (xs : List Int) {j : Nat}
    (hlen : 4 ≤ xs.length) (hl : 0 < j) (hr : j+1 < xs.length) :
    ∃ ys : List Int, xs.length = ys.length ∧ xs.sum = ys.sum ∧ moment xs = moment ys ∧
      ys[j]?.getD 0 = xs[j]?.getD 0 ∧
      ∀ k, ¬ ListUnitPath (fun zs => zs[j]?.getD 0 = xs[j]?.getD 0) k xs ys := by
  let n := xs.length
  have hl' : 2 ≤ j+1 := by omega
  obtain ⟨v, hv, hv', hvdir⟩ : ∃ v : Nat, 2 ≤ v ∧ v < n ∧ (v = j ∨ v = j+2) := by
    by_cases h : j+2 < n
    · exact ⟨j+2, by omega, h, .inr rfl⟩
    · change 4 ≤ n at hlen
      change j+1 < n at hr
      exact ⟨j, by omega, by omega, .inl rfl⟩
  let p := impulse (j+1) 1
  let q := fun i => p i + impulse v 1 i
  let c := fun i => q i + impulse v 1 i
  let ys := displace xs c
  have hc : Padded n c := padded_add (padded_add (padded_impulse _ hl' hr) (padded_impulse _ hv hv'))
    (padded_impulse _ hv hv')
  have hflat : curvature c j = 0 := by
    rcases hvdir with h | h <;> simp [c, q, p, curvature, impulse, h]
  have hnonzero : c (j+1) = 1 := by
    have hne : j+1 ≠ v := by rcases hvdir with h | h <;> omega
    simp [c, q, p, impulse, hne]
  have hp : CoeffPath (fun _ => True) n 3 (fun _ => 0) c :=
    .step trivial hl' hr (.inl rfl) (by simp [p])
      (.step trivial hv hv' (.inl rfl) (fun _ => rfl)
        (.step trivial hv hv' (.inl rfl) (fun _ => rfl) (.refl trivial)))
  have hreach : Reachable xs ys := (hp.toListUnitPath_of_zero xs ys rfl
    (allowedList := fun _ => True) (fun _ _ => trivial)).toReachable
  obtain ⟨he, hs, hm⟩ := (reachable_iff xs ys).mp hreach
  refine ⟨ys, he, hs, hm, ?_, ?_⟩
  · have h := observe_displace xs c (by omega : j < xs.length)
    simpa [ys, hflat] using h
  · intro k path
    obtain ⟨d, hd, hd', hh⟩ := path.toCoeffPath
    have hdc : d = c := padded_displace_unique hd hc (hd'.symm.trans (show ys = displace xs c from rfl))
    subst d
    have hh' := locked_center (j := j) (fun d hd => by
      have hE := observe_displace xs d (by omega : j < xs.length)
      change (displace xs d)[j]?.getD 0 = xs[j]?.getD 0 at hd
      omega) hh
    change 0 = c (j+1) at hh'
    omega

end LeanProofs.TripleMoves
