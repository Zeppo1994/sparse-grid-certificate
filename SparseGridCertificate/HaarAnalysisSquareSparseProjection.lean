import SparseGridCertificate.HaarAnalysisTailWeights
import SparseGridCertificate.HaarAnalysisTensorCompatibility

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The sparse hyperbolic Haar projection on the measure-preserving square. -/
def squareHyperbolicHaarProjection {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (N : ℕ)
    (f : Lp ℂ p ((volume : Measure I).prod (volume : Measure I))) : Lp ℂ p ((volume : Measure I).prod (volume : Measure I)) :=
  ∑ j ∈ tensorSparseLevels 2 N, tensorHaarBlock hp (j 0) (j 1) f

/-- The sparse projection retains exactly the Haar levels in the cross. -/
theorem tensorHaarBlock_squareHyperbolicHaarProjection {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) (j : Fin 2 → ℕ)
    (f : Lp ℂ p ((volume : Measure I).prod (volume : Measure I))) :
    tensorHaarBlock hp (j 0) (j 1) (squareHyperbolicHaarProjection hp N f) =
      if j ∈ tensorSparseLevels 2 N then tensorHaarBlock hp (j 0) (j 1) f else 0 := by
  change (tensorHaarBlockL (𝕜 := ℂ) hp (j 0) (j 1)) (∑ k ∈ tensorSparseLevels 2 N,
    tensorHaarBlock hp (k 0) (k 1) f) = _
  rw [map_sum]
  simp only [tensorHaarBlockL_apply, tensorHaarBlock_comp]
  have he (k : Fin 2 → ℕ) : (j 0 = k 0 ∧ j 1 = k 1) ↔ j = k := by
    constructor
    · intro h
      funext i
      fin_cases i
      · simpa using h.1
      · simpa using h.2
    · rintro rfl; exact ⟨rfl,rfl⟩
  simp only [he]
  simp

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
noncomputable section

/-- Outside the sparse cross, each Haar component of the residual is
bounded by the weighted original component times the recovery decay. -/
theorem squareHyperbolicResidual_block_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {r : ℝ} (hr : 0 ≤ r) (N : ℕ)
    (f : Lp ℂ p ((volume : Measure I).prod (volume : Measure I))) :
    ∀ᵐ x ∂((volume : Measure I).prod (volume : Measure I)), ∀ j : Fin 2 → ℕ,
      ‖tensorHaarBlock hp (j 0) (j 1) (f - squareHyperbolicHaarProjection hp N f) x‖ₑ ≤
        recoveryDecay r N * (Rd.mixedWeight r j * ‖tensorHaarBlock hp (j 0) (j 1) f x‖ₑ) := by
  let P := squareHyperbolicHaarProjection hp N f
  have hblock (j : Fin 2 → ℕ) :
      tensorHaarBlock hp (j 0) (j 1) (f - P) =
        tensorHaarBlock hp (j 0) (j 1) f - tensorHaarBlock hp (j 0) (j 1) P := by
    change (tensorHaarBlockL (𝕜 := ℂ) hp (j 0) (j 1)) (f - P) = _
    exact map_sub _ _ _
  have he : ∀ᵐ x ∂((volume : Measure I).prod (volume : Measure I)), ∀ j : Fin 2 → ℕ,
      tensorHaarBlock hp (j 0) (j 1) (f - P) x =
        tensorHaarBlock hp (j 0) (j 1) f x - tensorHaarBlock hp (j 0) (j 1) P x := by
    apply ae_all_iff.2
    intro j
    rw [hblock]
    exact Lp.coeFn_sub _ _
  have hz : ∀ᵐ x ∂((volume : Measure I).prod (volume : Measure I)), (0 : Lp ℂ p ((volume : Measure I).prod (volume : Measure I))) x = 0 := Lp.coeFn_zero _ _ _
  filter_upwards [he, hz] with x hx hz j
  rw [hx j, tensorHaarBlock_squareHyperbolicHaarProjection]
  split_ifs with hj
  · simp
  · rw [hz, sub_zero]
    have hj' : N ≤ ∑ i, j i := by
      have hnot : ¬ (∑ i, j i) ≤ N := fun h => hj ((mem_tensorSparseLevels_iff_sum_le j).mpr h)
      omega
    calc
      _ = 1 * ‖tensorHaarBlock hp (j 0) (j 1) f x‖ₑ := by simp
      _ ≤ (recoveryDecay r N * Rd.mixedWeight r j) * ‖tensorHaarBlock hp (j 0) (j 1) f x‖ₑ :=
        mul_le_mul_left (one_le_recoveryDecay_mul_mixedWeight hr j hj') _
      _ = _ := by ring

end
end SparseGridCertificate
