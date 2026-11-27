import Std

namespace LeanProofs.Research.PrimitiveCRT

def next {k : Nat} (h : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ h⟩

structure SiteCycle (p q n k : Nat) where
  pos : 0 < k
  A : Fin k → Nat
  B : Fin k → Nat
  boundA : ∀ i, A i < n
  boundB : ∀ i, B i < n
  colMatch : ∀ i, A i % q = B i % q
  rowNext : ∀ i, B i % p = A (next pos i) % p
  rowInj : ∀ i j, A i % p = A j % p → i = j
  colInj : ∀ i j, A i % q = A j % q → i = j

end LeanProofs.Research.PrimitiveCRT
