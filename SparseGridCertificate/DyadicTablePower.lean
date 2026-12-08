import SparseGridCertificate.SamplingQuadratureMajorant
import SparseGridCertificate.HaarTableBox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- The normalized power mean of a step table equals the corresponding
finite cell average, with the reciprocal power taken after averaging. -/
theorem dyadicCellPowerMean_dyadicTableFunction {d : ℕ} {fine : Fin d → ℕ} (coarse : Fin d → ℕ)
    (hle : ∀ i, coarse i ≤ fine i) (a : DyadicTable fine) {σ : ℝ} (hσ : 0 ≤ σ)
    (x : UnitAddTorus (Fin d)) :
    dyadicCellPowerMean coarse (dyadicTableFunction a) σ x =
      (averageDyadicTable coarse (fun k => Complex.ofReal (Real.rpow ‖a k‖ σ)) x).re ^ σ⁻¹ := by
  let X := UnitAddTorus (Fin d)
  let A := Set.pi Set.univ (fun i => torusDyadicCell (coarse i) (dyadicCellIndex (coarse i) (x i)))
  let T : DyadicTable fine := fun k => Complex.ofReal (Real.rpow ‖a k‖ σ)
  let U := dyadicTableFunction T
  let g (y : X) := ‖dyadicTableFunction a y‖ ^ σ
  have hre (y : X) : (U y).re = g y := by simp [U, T, g, dyadicTableFunction]
  have hU : IntegrableOn U A volume := (memLp_one_iff_integrable.mp (memLp_dyadicTableFunction T 1)).integrableOn
  have hg : IntegrableOn g A volume := by
    have he := Complex.reCLM.integrable_comp (φ := U) (μ := volume.restrict A) hU
    change Integrable (fun y => (U y).re) (volume.restrict A) at he
    change Integrable g (volume.restrict A)
    simpa only [hre] using he
  have hnon (y : X) : 0 ≤ g y := Real.rpow_nonneg (norm_nonneg _) _
  have hlin : (∫⁻ y in A, ‖dyadicTableFunction a y‖ₑ ^ σ) = ENNReal.ofReal (∫ y in A, g y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hnon)]
    apply lintegral_congr
    intro y
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hσ]
  have hvol : volume.real A = (((2 : ℝ≥0∞) ^ (∑ i, coarse i))⁻¹).toReal := by
    rw [measureReal_def, volume_tensorDyadicCell]
  have hAvg : (averageDyadicTable coarse T x).re = (volume.real A)⁻¹ * ∫ y in A, g y := by
    rw [averageDyadicTable_eq_setAverage coarse hle, setAverage_eq]
    change ((volume.real A)⁻¹ • (∫ y in A, U y)).re = _
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have he := Complex.reCLM.integral_comp_comm hU
    simpa only [Complex.reCLM_apply, hre] using he.symm
  unfold dyadicCellPowerMean
  change ((2 : ℝ≥0∞) ^ (∑ i, coarse i) * ∫⁻ y in A, ‖dyadicTableFunction a y‖ₑ ^ σ).toReal ^ σ⁻¹ =
    (averageDyadicTable coarse T x).re ^ σ⁻¹
  rw [hAvg, hlin, hvol, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_inv,
    ENNReal.toReal_ofReal (integral_nonneg hnon)]

end SparseGridCertificate
