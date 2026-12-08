import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace SparseGridCertificate

/-- Finite independent sums of additive coordinate operators distribute
over their ordered composition. No commutation of operators is required. -/
theorem sum_fin_foldr_addHom {V : Type*} [AddCommMonoid V] {n : ℕ} {I : Fin n → Type*}
    (s : (i : Fin n) → Finset (I i)) (A : (i : Fin n) → I i → V →+ V) (x : V) :
    ∑ k ∈ Fintype.piFinset s, Fin.foldr n (fun i z => A i (k i) z) x =
      Fin.foldr n (fun i z => ∑ a ∈ s i, A i a z) x := by
  classical
  induction n with
  | zero =>
    rw [show Fintype.piFinset s = {default} from by simp]
    rw [Finset.sum_singleton]
    rfl
  | succ n ih =>
    have he := Finset.filter_piFinset_eq_map_consEquiv s (fun _ => True)
    simp only [Finset.filter_true] at he
    rw [he, Finset.sum_map, Finset.sum_product]
    simp only [Fin.foldr_succ]
    change (∑ a ∈ s 0, ∑ k ∈ Fintype.piFinset (Fin.tail s),
      A 0 a (Fin.foldr n (fun i z => A i.succ (k i) z) x)) = _
    apply Finset.sum_congr rfl
    intro a _
    rw [← map_sum]
    rw [ih (Fin.tail s) (fun i b => A i.succ b)]
    rfl

end SparseGridCertificate
