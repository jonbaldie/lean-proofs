import LeanProofs.Research.ExtremalConnectivity.Interval
import LeanProofs.Research.ExtremalConnectivity.Join

namespace ExtremalConnectivity

def construction {k a : Nat} (hi : a ≤ k+1) : Graph (Fin a ⊕ Fin (k+1)) :=
  joinGraph (sumGraph (k+1) a) (sumOmit hi)

theorem construction_spec {k a : Nat} (hk : 3 ≤ k) (lo : 2 ≤ a) (hi : a ≤ k+1) :
    let G := construction hi
    let vs := joinVertices a (k+1)
    G.KConnected (k+a+1) k ∧ G.IndependenceNumber a ∧
      (∀ x, k ≤ G.degree vs x) ∧ G.edgeCount vs = (k*(k+a+1)+1)/2 := by
  apply join_extremal (sumGraph (k+1) a) (sumOmit hi) (fun _ _ => sumOmit_injective hi) lo
  · rintro rfl s t ne
    exact sumOmit_adj_two (by omega) hi ne
  · exact Cyclic.remainder_connected (by omega) hi
  · exact fun _ => Cyclic.independent_bound lo hi
  · exact sumGraph_profile hi (by omega)

theorem construction_degree {k a : Nat} (lo : 2 ≤ a) (hi : a ≤ k+1)
    (v : Fin a ⊕ Fin (k+1)) :
    (construction hi).degree (joinVertices a (k+1)) v =
      match v with
      | .inl _ => k
      | .inr r =>
        if k % 2 = 1 ∧ a % 2 = 1 ∧ r.val = (k+2)/2 + a/2 then k+1 else k := by
  cases v with
  | inl s => simp [construction, join_degree_left]
  | inr r =>
    dsimp only
    rw [construction, join_degree_right _ (sumOmit hi) (fun _ _ => sumOmit_injective hi), sumGraph_degree_exact hi (by omega)]
    split <;> split <;> omega

theorem construction_survives {k a : Nat} (hk : 3 ≤ k) (lo : 2 ≤ a) (hi : a ≤ k+1)
    (deleted : List (Fin a ⊕ Fin (k+1))) (few : deleted.length < k)
    {x y} (hx : x ∉ deleted) (hy : y ∉ deleted) :
    (construction hi).Reach (· ∉ deleted) x y := by
  apply (construction hi).reach_after_deleting mem_joinVertices (joinVertices_nodup a (k+1)) _ few hx hy
  simpa only [joinVertices_length, show a+(k+1) = k+a+1 by omega] using (construction_spec hk lo hi).1

theorem construction_connectivity_exact {k a : Nat} (hk : 3 ≤ k) (lo : 2 ≤ a) (hi : a ≤ k+1) :
    (construction hi).KConnected (k+a+1) k ∧ ¬ (construction hi).KConnected (k+a+1) (k+1) := by
  refine ⟨(construction_spec hk lo hi).1, fun more => ?_⟩
  let v : Fin a ⊕ Fin (k+1) := Sum.inl ⟨0,by omega⟩
  have conn : (construction hi).KConnected (joinVertices a (k+1)).length (k+1) := by
    simpa only [joinVertices_length, show a+(k+1) = k+a+1 by omega] using more
  have d := (construction hi).degree_of_connected (joinVertices_nodup a (k+1)) conn (mem_joinVertices v)
  rw [construction_degree lo hi v] at d
  exact Nat.not_succ_le_self k d

/-- Edge counts attained by finite simple graphs of order n, independence number a
and vertex connectivity at least k. The list enumerates the whole vertex type once. -/
def Attainable (n a k edges : Nat) : Prop :=
  ∃ (V : Type) (G : Graph V) (vs : List V), vs.Nodup ∧ (∀ x, x ∈ vs) ∧
    vs.length = n ∧ G.KConnected n k ∧ G.IndependenceNumber a ∧ G.edgeCount vs = edges

theorem minimum_edges {k a : Nat} (hk : 3 ≤ k) (lo : 2 ≤ a) (hi : a ≤ k+1) :
    let n := k+a+1
    let m := (k*n+1)/2
    Attainable n a k m ∧ ∀ e, Attainable n a k e → m ≤ e := by
  obtain ⟨conn, ind, _, count⟩ := construction_spec hk lo hi
  refine ⟨⟨_, construction hi, joinVertices a (k+1), joinVertices_nodup ..,
    mem_joinVertices, by simp; omega, conn, ind, count⟩, ?_⟩
  rintro e ⟨V, G, vs, distinct, _, order, connected, _, rfl⟩
  rw [← order] at connected ⊢
  exact G.edge_lower_bound distinct connected

theorem one_above_counterfamily {k : Nat} (hk : 4 ≤ k) :
    Attainable (2*k) (k-1) k (k*k) ∧ ∀ e, Attainable (2*k) (k-1) k e → k*k ≤ e := by
  have h := minimum_edges (a := k-1) (by omega : 3 ≤ k) (by omega) (by omega)
  have order : k+(k-1)+1 = 2*k := by omega
  have edges : (k*(2*k)+1)/2 = k*k := by rw [Nat.mul_left_comm k 2 k]; omega
  simpa only [order, edges] using h

end ExtremalConnectivity
