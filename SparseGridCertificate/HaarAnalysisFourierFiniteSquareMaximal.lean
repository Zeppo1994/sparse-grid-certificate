import SparseGridCertificate.HaarAnalysisFourierFiniteMaximal
import SparseGridCertificate.ProductPeetreVector

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

private abbrev PairTorus := CircleTorus × CircleTorus

/-- The actual tensor Haar square of a finite Fourier-block sum is bounded
pointwise by the vector of product maximal functions. -/
theorem tensorHaarBlock_finite_fourierBlocks_weighted_maximal_pointwise
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {r : ℝ} (hr : 0 ≤ r) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin 2) → ℂ) (K : Finset (Fin 2 → ℕ))
    (F : (Fin 2 → ℕ) → Lp ℂ p (volume : Measure (UnitAddTorus (Fin 2))))
    (hF : ∀ k ∈ K, F k =ᵐ[(volume : Measure (UnitAddTorus (Fin 2)))] fourierBlock k f) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ => Rd.mixedWeight r j *
        ‖tensorHaarBlock hp (j 0) (j 1) (∑ k ∈ K, torusToSquareLp (F k)) (x, y)‖ₑ) ≤
        (haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2 *
        ENNReal.lqNorm 2 (fun k : Fin 2 → ℕ =>
          torusCoordinateMax (torusSecondCoordinateMax (fun t : PairTorus => Rd.mixedWeight r k *
            ‖fourierBlock k f (planarTorusCoordinates.symm t)‖ₑ))
            (fun _ => intervalToCircle x, fun _ => intervalToCircle y)) := by
  let C := haarCellMaximalConstant M
  have hh (j : Fin 2 → ℕ) := tensorHaarBlock_finite_fourierBlocks_ae_ae_le_maximalKernel
    hp j M hM f K F hF
  have hall : ∀ᵐ y ∂(volume : Measure I), ∀ j : Fin 2 → ℕ,
      ∀ᵐ x ∂(volume : Measure I),
        ‖tensorHaarBlock hp (j 0) (j 1) (∑ k ∈ K, torusToSquareLp (F k)) (x, y)‖ₑ ≤
          C ^ 2 * ∑ k ∈ K, (∏ i, haarBandFactor (j i) (k i)) *
            torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ))
              (fun _ => intervalToCircle x, fun _ => intervalToCircle y) := ae_all_iff.2 hh
  filter_upwards [hall] with y hy
  have hxy : ∀ᵐ x ∂(volume : Measure I), ∀ j : Fin 2 → ℕ,
      ‖tensorHaarBlock hp (j 0) (j 1) (∑ k ∈ K, torusToSquareLp (F k)) (x, y)‖ₑ ≤
        C ^ 2 * ∑ k ∈ K, (∏ i, haarBandFactor (j i) (k i)) *
          torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ))
            (fun _ => intervalToCircle x, fun _ => intervalToCircle y) := ae_all_iff.2 hy
  filter_upwards [hxy] with x hx
  let t : PairTorus := (fun _ => intervalToCircle x, fun _ => intervalToCircle y)
  let V (k : Fin 2 → ℕ) := torusCoordinateMax
    (torusSecondCoordinateMax (fun z : PairTorus => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ)) t
  have hu (j : Fin 2 → ℕ) :
      ‖tensorHaarBlock hp (j 0) (j 1) (∑ k ∈ K, torusToSquareLp (F k)) (x, y)‖ₑ ≤ C ^ 2 * ∑' k,
        (∏ i, haarBandFactor (j i) (k i)) * V k := by
    exact (hx j).trans (mul_le_mul_right (ENNReal.sum_le_tsum K) _)
  refine (haar_weighted_lqNorm_le hr hu).trans_eq ?_
  congr 1
  apply congrArg (ENNReal.lqNorm 2)
  funext k
  rw [torusSecondCoordinateMax_const_mul (Rd.mixedWeight_ne_top _ _),
    torusCoordinateMax_const_mul (Rd.mixedWeight_ne_top _ _)]

end
end SparseGridCertificate
