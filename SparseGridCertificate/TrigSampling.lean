import SparseGridCertificate.TrigRecovery
import SparseGridCertificate.Sampling

namespace SparseGridCertificate

/-- The trigonometric and piecewise-constant constructions use the same nodes. -/
theorem trigNode_eq_dyadicNode (j : ℕ) (k : Fin (2 ^ j)) :
    trigNode j k = dyadicNode j k := rfl

/-- The trigonometric sparse-grid operator depends only on the common finite
sparse-node set from the sampling construction. -/
theorem trigSparseGrid_congr_sparseGridNodes2 (N : ℕ)
    (f g : UnitAddTorus (Fin 2) → ℂ)
    (h : ∀ x ∈ sparseGridNodes2 N, f x = g x) :
    trigSparseGrid N f = trigSparseGrid N g := by
  classical
  apply trigSparseGrid_congr_samples N f g
  intro x hx
  obtain ⟨v, hv, hxv⟩ := hx
  have hsum : v 0 + v 1 ≤ N := by simpa [Fin.sum_univ_two] using (mem_trigIndexSet v).1 hv
  let indices : (i : Fin 2) → Fin (2 ^ v i) := fun i => Classical.choose (hxv i)
  have heq : x = tensorDyadicNode v indices := by
    funext i
    exact (Classical.choose_spec (hxv i)).symm
  apply h x
  rw [heq]
  have hmem (levels : Fin 2 → ℕ)
      (ks : (i : Fin 2) → Fin (2 ^ levels i)) (hh : levels 0 + levels 1 ≤ N) :
      tensorDyadicNode levels ks ∈ sparseGridNodes2 N := by
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, levels = ![a, b] := by
      refine ⟨levels 0, levels 1, ?_⟩
      funext i
      fin_cases i <;> rfl
    apply tensorDyadicNode_mem_sparseGridNodes2 N a b
    simpa using hh
  exact hmem v indices hsum

end SparseGridCertificate
