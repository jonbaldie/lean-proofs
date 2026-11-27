import LeanProofs.Research.PellCubic.Encoding

namespace PellCubic

private theorem band_site (r h d : Int) (z : Bands.Edit)
    (hs : z.t = 0 ∨ (z.t = h ∧ (if d < 0 then z.region = .center else
      ((z.region = .left ∧ z.positive = false) ∨ (z.region = .right ∧ z.positive = true))))) :
    let k := if d < 0 then h else r-h
    let x := z.a*r + z.b
    x = 0 ∨ x = r ∨ x = -r ∨ x = k ∨ x = -k := by
  rcases z with ⟨s, e, n⟩
  cases s <;> cases e <;> by_cases hd : d < 0 <;>
    simp [Bands.Edit.a, Bands.Edit.b, Bands.Edit.e, Bands.Edit.t, hd] at hs ⊢ <;> omega

theorem site_support (m r : Nat) (h d : Int) (u : Int → Int) (hr : 0 < (r : Int))
    (hu : Feasible m u)
    (hs : ∀ z ∈ (edits m r u).map (band r), z.t = 0 ∨
      (z.t = h ∧ (if d < 0 then z.region = .center else
        ((z.region = .left ∧ z.positive = false) ∨ (z.region = .right ∧ z.positive = true))))) :
    let k := if d < 0 then h else (r : Int)-h
    ∀ x ∈ grid m, x ≠ 0 → x ≠ (r : Int) → x ≠ -(r : Int) → x ≠ k → x ≠ -k →
      u x = profile r x := by
  intro k x hx hx₀ hx₁ hx₂ hx₃ hx₄
  by_cases heq : u x = profile r x
  · exact heq
  let t := (x, (u x - profile r x).sign)
  have ht : t ∈ edits m r u := edits_present m r u x hx heq
  have he := edits_unit m r u hu t ht
  have ⟨ha, _, hb, _⟩ := band_spec r t hr he.1 he.2
  have H := band_site (r : Int) h d (band r t) (hs _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
  have hpos : (band r t).a*(r : Int) + (band r t).b = x := by
    rw [ha, hb, offset]
    change rootIndex r x*r + (x - rootIndex r x*r) = x
    omega
  dsimp only at H
  rw [hpos] at H
  rcases H with h' | h' | h' | h' | h' <;> contradiction

end PellCubic
