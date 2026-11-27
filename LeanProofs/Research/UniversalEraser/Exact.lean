import LeanProofs.Research.UniversalEraser.EvenTemplates
import LeanProofs.Research.UniversalEraser.OddTemplates
import LeanProofs.Research.UniversalEraser.RigidityTemplates
import LeanProofs.Research.UniversalEraser.Relabel
import LeanProofs.Research.UniversalEraser.Sharp

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

/-- The last extra letter at even orders is necessary even for exact-length targets. -/
theorem even_lower_bound {s : Word} {n : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hn : 4 ≤ n) (even : n%2 = 0) : 5*n+5 ≤ s.length := by
  by_cases four : n = 4
  · subst n
    exact four_lower_bound ha hc
  have six : 6 ≤ n := by omega
  have lower := sharp_odd_lower_bound ha hc hn
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨a,b,f,inj,rfl⟩ := templates_necessary ha hc (by omega) (by omega)
  have injective : Function.Injective f := fun {_ _} => inj _ _
  have top := (topCovers_map_iff f injective (letter_surjective_of_injective injective)).mp hc
  exact even_template_misses a b n six even (top (Even.evenMissing a b n) (by simp [Even.evenMissing]))

theorem top_length_lower_bound {s : Word} {n : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hn : 2 ≤ n) : periodicLength n ≤ s.length := by
  by_cases two : n = 2
  · subst n
    exact pair_lower_bound ha hc
  by_cases three : n = 3
  · subst n
    exact three_lower_bound ha hc
  have hn' : 4 ≤ n := by omega
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with even | odd
  · simpa [periodicLength, show n ≠ 0 by omega, two, even] using even_lower_bound ha hc hn' even
  · have h := sharp_odd_lower_bound ha hc hn'
    simp only [periodicLength, ite_eq_right (show n ≠ 0 by omega), ite_eq_right two, odd]
    omega

/-- The periodic prefix attains the minimum among all protected hosts. -/
theorem host_length_lower_bound {s : Word} {n : Nat} (hs : Host s n) : periodicLength n ≤ s.length := by
  by_cases hn : 2 ≤ n
  · exact top_length_lower_bound hs.1 (fun t ht => hs.2 t (Nat.le_of_eq ht)) hn
  · exact sharp_lower_odd_or_small hs (Or.inl (by omega))

theorem exact_budget_iff (n budget : Nat) :
    (∃ s : Word, Host s n ∧ s.length ≤ budget) ↔ periodicLength n ≤ budget := by
  refine ⟨fun ⟨_,host,len⟩ => Nat.le_trans (host_length_lower_bound host) len, ?_⟩
  intro within
  exact ⟨_, periodic_host n, by rwa [periodic_host_length]⟩

theorem even_minimum {n : Nat} (hn : 4 ≤ n) (even : n%2 = 0) (budget : Nat) :
    (∃ s : Word, Host s n ∧ s.length ≤ budget) ↔ 5*n+5 ≤ budget := by
  simpa [periodicLength, show n ≠ 0 by omega, show n ≠ 2 by omega, even] using
    exact_budget_iff n budget

theorem exact_length_budget_iff {n : Nat} (hn : 2 ≤ n) (budget : Nat) :
    (∃ s : Word, AdjFrom none s ∧ TopCovers s n ∧ s.length ≤ budget) ↔
      periodicLength n ≤ budget := by
  refine ⟨fun ⟨_,adj,top,len⟩ => Nat.le_trans (top_length_lower_bound adj top hn) len, ?_⟩
  intro within
  obtain ⟨s,⟨adj,all⟩,len⟩ := (exact_budget_iff n budget).mpr within
  exact ⟨s,adj,fun t ht => all t (Nat.le_of_eq ht),len⟩

/-- For every odd n from five on, the two choices at each end give all optimal hosts. -/
theorem odd_minimizers_iff {s : Word} {n : Nat} (hn : 5 ≤ n) (odd : n%2 = 1) :
    (Host s n ∧ s.length = periodicLength n) ↔
      ∃ (a b : Bool) (f : Letter → Letter), Function.Injective f ∧ s = (template a b n).map f := by
  have len : periodicLength n = 5*n+4 := by
    simp only [periodicLength, ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n ≠ 2 by omega), odd]
    omega
  constructor
  · rintro ⟨host,optimal⟩
    obtain ⟨a,b,f,inj,eq⟩ := templates_necessary host.1 (fun t ht => host.2 t (Nat.le_of_eq ht)) hn
      (optimal.trans len)
    exact ⟨a,b,f,fun {_ _} => inj _ _,eq⟩
  · rintro ⟨a,b,f,inj,rfl⟩
    exact ⟨(host_map_iff f inj (letter_surjective_of_injective inj)).mpr (odd_template_host a b hn odd),
      by simp [len]⟩

/-- The source itself is a descendant. Hence a positive-order host always has a
descendant longer than its target budget. -/
theorem host_has_longer_descendant {s : Word} {n : Nat} (hs : Host s n) (hn : 0 < n) :
    ∃ t : Word, Steps s t ∧ n < t.length := by
  have h := protected_covers_lower_bound hs.1 hs.2 hn
  exact ⟨s, .refl _, by omega⟩

end LeanProofs.Research.UniversalEraser
