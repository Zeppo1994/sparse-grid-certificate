import SparseGridCertificate.HaarAnalysisProjectionBridge
import SparseGridCertificate.HaarAnalysisSquareTail
import SparseGridCertificate.TensorHaarSparseProjection

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The torus and square hyperbolic Haar projections are the same under
the canonical measure-preserving pullback. -/
theorem torusToSquareLp_hyperbolicHaarProjection {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin 2)))) :
    torusToSquareLp (torusHyperbolicHaarProjection hp N f) =
      squareHyperbolicHaarProjection hp N (torusToSquareLp f) := by
  rw [torusHyperbolicHaarProjection_apply]
  change Lp.compMeasurePreserving squareToTorus measurePreserving_squareToTorus _ = _
  rw [map_sum]
  unfold squareHyperbolicHaarProjection
  apply Finset.sum_congr rfl
  intro j hj
  exact torusToSquareLp_tensorHaarProjection hp j f

/-- The sparse torus Haar projection has the positive-smoothness tail
bound throughout the planar manuscript range. -/
theorem torusHyperbolicHaarProjection_tail {p q r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [(ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q)]
    (hp : 1 < p) (hq : 1 < q) (hr : 0 < r)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin 2))))
    (hf : mixedSobolevNorm p r f ≠ ∞) (N M : ℕ) (hM : 1 < M) :
    ‖f - torusHyperbolicHaarProjection ENNReal.ofReal_ne_top N f‖ₑ ≤
      ((1 + 9 * ENNReal.ofReal ((2 * (max q (q / (q - 1)) - 1)) ^ 2)) *
       ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2 *
        (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2)) *
        recoveryDecay r N * mixedSobolevNorm p r f := by
  have h := squareHyperbolicHaarProjection_tail hp hq hr f hf N M hM
  rw [← torusToSquareLp_hyperbolicHaarProjection ENNReal.ofReal_ne_top N f] at h
  have he (g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin 2)))) :
      ‖torusToSquareLp g‖ₑ = ‖g‖ₑ := by
    rw [← ofReal_norm, torusToSquareLp, Lp.norm_compMeasurePreserving, ofReal_norm]
  have hs : torusToSquareLp (f - torusHyperbolicHaarProjection ENNReal.ofReal_ne_top N f) =
      torusToSquareLp f - torusToSquareLp (torusHyperbolicHaarProjection ENNReal.ofReal_ne_top N f) := by
    exact map_sub (Lp.compMeasurePreserving squareToTorus measurePreserving_squareToTorus) _ _
  rw [← hs, he] at h
  exact h

end
end SparseGridCertificate
