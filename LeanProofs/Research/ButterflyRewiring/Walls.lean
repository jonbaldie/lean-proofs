import LeanProofs.Research.ButterflyRewiring.Orders

namespace ButterflyRewiring

private theorem wallWitness {d e q : Nat} (hc : QuotConnected d e q)
    (nonempty : ∃ t, Spectral d e t) (gap : Triple → Nat) (side : Triple → Prop)
    (start finish : Order6)
    (separates : ∀ s, Sorted s → q < 2 * gap s → side (start.act s) ∧ ¬ side (finish.act s))
    (preserves : ∀ s t, Sorted s → Sorted t → q < 2 * gap s → q < 2 * gap t →
      ∀ p r : Order6, (p.act s).dist (r.act t) ≤ q → side (p.act s) → side (r.act t)) :
    ∃ t, Spectral d e t ∧ Sorted t ∧ 2 * gap t ≤ q := by
  apply Classical.byContradiction
  intro none
  have strict {t} (h : Spectral d e t) (hs : Sorted t) : q < 2 * gap t :=
    Nat.lt_of_not_ge fun hgap => none ⟨t,h,hs,hgap⟩
  obtain ⟨t,ht⟩ := nonempty
  obtain ⟨s,hs,p,rfl⟩ := sorted_rep t
  have hspec := (p.spectral_iff s).mp ht
  obtain ⟨hin,hout⟩ := separates s hs (strict hspec hs)
  have step {u v} (hu : Spectral d e u) (hv : Spectral d e v) (hc : u.dist v ≤ q) :
      side u → side v := by
    obtain ⟨x,hx,p,rfl⟩ := sorted_rep u
    obtain ⟨y,hy,r,rfl⟩ := sorted_rep v
    exact preserves x y hx hy (strict ((p.spectral_iff x).mp hu) hx)
      (strict ((r.spectral_iff y).mp hv) hy) p r hc
  have startSpec := (start.spectral_iff s).mpr hspec
  have finishSpec := (finish.spectral_iff s).mpr hspec
  have invariant {v} (path : Path (fun x y => Spectral d e y ∧ x.dist y ≤ q) (start.act s) v) :
      Spectral d e v ∧ side v := by
    induction path with
    | refl => exact ⟨startSpec,hin⟩
    | tail _ h ih => exact ⟨h.1,step ih.1 h.1 h.2 ih.2⟩
  exact hout (invariant (hc _ _ startSpec finishSpec)).2

theorem smallest_invariant {q : Nat} {s t : Triple} (hs : Sorted s) (ht : Sorted t)
    (hx : q < 2*(s.b-s.a)) (hy : q < 2*(t.b-t.a)) (p r : Order6)
    (dist : (p.act s).dist (r.act t) ≤ q)
    (before : (p.act s).a ≤ (p.act s).b ∧ (p.act s).a ≤ (p.act s).c) :
    (r.act t).a ≤ (r.act t).b ∧ (r.act t).a ≤ (r.act t).c := by
  obtain ⟨_,_⟩ := hs
  obtain ⟨_,_⟩ := ht
  cases p <;> cases r <;> simp only [Order6.act, Triple.dist] at * <;> omega

theorem largest_invariant {q : Nat} {s t : Triple} (hs : Sorted s) (ht : Sorted t)
    (hx : q < 2*(s.c-s.b)) (hy : q < 2*(t.c-t.b)) (p r : Order6)
    (dist : (p.act s).dist (r.act t) ≤ q)
    (before : (p.act s).b ≤ (p.act s).a ∧ (p.act s).c ≤ (p.act s).a) :
    (r.act t).b ≤ (r.act t).a ∧ (r.act t).c ≤ (r.act t).a := by
  obtain ⟨_,_⟩ := hs
  obtain ⟨_,_⟩ := ht
  cases p <;> cases r <;> simp only [Order6.act, Triple.dist] at * <;> omega

/-- A path changing which coordinate is smallest must reach the lower wall
within half its move budget. -/
theorem lower_wall {d e q : Nat} (hc : QuotConnected d e q) (nonempty : ∃ t, Spectral d e t) :
    ∃ t, Spectral d e t ∧ Sorted t ∧ 2*(t.b-t.a) ≤ q := by
  apply wallWitness hc nonempty (fun t => t.b-t.a) (fun t => t.a ≤ t.b ∧ t.a ≤ t.c)
    .abc .cba
  · intro s hs h
    obtain ⟨_,_⟩ := hs
    simp only [Order6.act]
    omega
  · intro s t
    exact smallest_invariant

/-- The analogous crossing for the largest coordinate. -/
theorem upper_wall {d e q : Nat} (hc : QuotConnected d e q) (nonempty : ∃ t, Spectral d e t) :
    ∃ t, Spectral d e t ∧ Sorted t ∧ 2*(t.c-t.b) ≤ q := by
  apply wallWitness hc nonempty (fun t => t.c-t.b) (fun t => t.b ≤ t.a ∧ t.c ≤ t.a)
    .cba .abc
  · intro s hs h
    obtain ⟨_,_⟩ := hs
    simp only [Order6.act]
    omega
  · intro s t
    exact largest_invariant

end ButterflyRewiring
