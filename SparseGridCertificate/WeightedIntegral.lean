import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

open MeasureTheory
open scoped ENNReal

namespace SparseGridCertificate

/-- Hölder in the measure with density given by the norm of the kernel,
written with respect to the original measure. -/
theorem eNorm_integral_mul_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {σ : ℝ} (hσ : 1 < σ) {K g : X → ℂ}
    (hK : AEMeasurable K μ) (hg : AEMeasurable g μ) :
    ‖∫ y, K y * g y ∂μ‖ₑ ^ σ ≤
      (∫⁻ y, ‖K y‖ₑ ∂μ) ^ (σ - 1) * ∫⁻ y, ‖K y‖ₑ * ‖g y‖ₑ ^ σ ∂μ := by
  let ν := μ.withDensity (fun y => ‖K y‖ₑ)
  let u := fun y => ‖g y‖ₑ
  let q := Real.conjExponent σ
  have hσq : σ.HolderConjugate q := Real.HolderConjugate.conjExponent hσ
  have hu : AEMeasurable u ν := hg.enorm.mono_ac (withDensity_absolutelyContinuous _ _)
  have he (f : X → ℝ≥0∞) (hf : AEMeasurable f μ) :
      ∫⁻ y, f y ∂ν = ∫⁻ y, ‖K y‖ₑ * f y ∂μ := by
    exact lintegral_withDensity_eq_lintegral_mul₀ hK.enorm hf
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hσq hu
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow] at h
  rw [he _ (hg.enorm.pow_const _), he _ aemeasurable_const] at h
  simp only [mul_one] at h
  have hnorm : ‖∫ y, K y * g y ∂μ‖ₑ ≤ ∫⁻ y, u y ∂ν := by
    rw [he _ hg.enorm]
    simpa only [eNorm_mul] using eNorm_integral_le_lintegral_eNorm (μ := μ) (fun y => K y * g y)
  have hqσ : (1 / q) * σ = σ - 1 := by
    have hh := hσq.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at hh
    calc
      _ = (1 - 1 / σ) * σ := by rw [show 1 / q = 1 - 1 / σ by linarith]
      _ = _ := by field_simp
  have hle := ENNReal.rpow_le_rpow (hnorm.trans h) hσq.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hσq.nonneg, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hσq.pos.ne', hqσ, ENNReal.rpow_one, mul_comm] at hle
  exact hle

end SparseGridCertificate
