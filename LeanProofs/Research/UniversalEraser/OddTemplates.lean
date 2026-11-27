import LeanProofs.Research.UniversalEraser.OddTransfer
import LeanProofs.Research.UniversalEraser.OddTable
import LeanProofs.Research.UniversalEraser.OddSlices

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

/-- Both choices of endpoints give a protected universal source at every odd order from five. -/
theorem odd_template_host (alt variant : Bool) {n : Nat} (size : 5 ≤ n) (odd : n%2=1) :
    Host (template alt variant n) n := by
  refine ⟨Odd.template_adj alt variant size odd, ?_⟩
  by_cases five : n = 5
  · subst n
    intro t ht
    apply reach_from_top_two (n := 5) (w := t) (d := 5-t.length) ?_ (by omega)
    intro w low near
    have mem := Odd.target_mem w
    have m : w ∈ Odd.targets 4 ++ Odd.targets 5 := by
      rcases (by omega : w.length = 4 ∨ w.length = 5) with h | h <;> rw [h] at mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ mem
    exact Odd.keep_sound (List.all_eq_true.mp (Odd.five_checked alt variant) w m)
  have hn : 7 ≤ n := by omega
  apply Odd.cover_from_rows hn odd
  · rw [Odd.template_init alt variant hn]
    exact Odd.initial_checked alt
  · intro k hk high
    rw [Odd.template_mid alt variant hk high]
    have check := Odd.transfer_checked alt ⟨k%3,by omega⟩ ⟨k%2,by omega⟩
    simpa only [Odd.transferOK, Odd.rows, Nat.mod_mod,
      show (k%2+1)%2 = (k+1)%2 by omega] using check
  · rw [Odd.template_end alt variant hn]
    exact Odd.finish_checked alt variant ⟨n%3,by omega⟩

end LeanProofs.Research.UniversalEraser
