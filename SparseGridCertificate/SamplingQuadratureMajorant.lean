import SparseGridCertificate.SamplingStrongMaximal
import SparseGridCertificate.BlockResolution

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)

/-- The normalized mean of the power of a function on its containing dyadic
cell, followed by the reciprocal power. -/
noncomputable def dyadicCellPowerMean {d : ℕ} (shape : Fin d → ℕ)
    (g : UnitAddTorus (Fin d) → ℂ) (σ : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ((2 : ℝ≥0∞) ^ (∑ i, shape i) *
    ∫⁻ y in Set.pi Set.univ (fun i => torusDyadicCell (shape i) (dyadicCellIndex (shape i) (x i))),
      ‖g y‖ₑ ^ σ).toReal ^ σ⁻¹

/-- Real-valued form of the weighted strong maximal estimate for a single
sampling piece and its cell mean. -/
theorem weighted_dyadicCellPowerMean_le (r σ : ℝ) (hσ : 0 < σ)
    (shape v : Fin 2 → ℕ) (f : X → ℂ) (x : X) :
    (2 : ℝ) ^ (r * (∑ i, v i : ℕ)) *
      dyadicCellPowerMean shape (tensorSamplingPiece2 (v 0) (v 1) f) σ x ≤
      (samplingStrongMajorant r σ f v x).toReal := by
  have h := ENNReal.toReal_mono (samplingStrongMajorant_ne_top r σ hσ f v x)
    (samplingPiece_cell_power_le_majorant r σ hσ shape v f x)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, trig_mixedWeight_eq_ofReal,
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- Convert the individual fine-cell quadrature estimate into the
weighted form used by the shell argument. -/
theorem samplingPiece_quadrature_error_le_majorant {N : ℕ} (b : WhitneyBlock 2) (v : Fin 2 → ℕ)
    {r σ : ℝ} (hσ : 0 < σ) (hv : b.exactnessLevel N ≤ ∑ i, v i)
    (f : X → ℂ) (x : X) (e : ℂ)
    (he : ‖e‖ ≤ 2 * ((2 : ℝ) ^ ((∑ i, v i) - b.exactnessLevel N)) ^ σ⁻¹ *
      dyadicCellPowerMean (b.shape N) (tensorSamplingPiece2 (v 0) (v 1) f) σ x) :
    ‖e‖ ≤ 2 * (2 : ℝ) ^ (-r * b.exactnessLevel N) *
      ((2 : ℝ) ^ (-(r - σ⁻¹))) ^ ((∑ i, v i) - b.exactnessLevel N) *
        (samplingStrongMajorant r σ f v x).toReal := by
  let j := ∑ i, v i
  let L := b.exactnessLevel N
  let k := j - L
  let M := dyadicCellPowerMean (b.shape N) (tensorSamplingPiece2 (v 0) (v 1) f) σ x
  let R := (samplingStrongMajorant r σ f v x).toReal
  let weight := (2 : ℝ) ^ (r * j)
  have hw : 0 < weight := by dsimp [weight]; positivity
  have hb : weight * M ≤ R := weighted_dyadicCellPowerMean_le r σ hσ (b.shape N) v f x
  have hM : M ≤ R / weight := (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hb)
  have h₀ : (0 : ℝ) < 2 := by norm_num
  calc
    _ ≤ 2 * ((2 : ℝ) ^ k) ^ σ⁻¹ * M := he
    _ ≤ 2 * ((2 : ℝ) ^ k) ^ σ⁻¹ * (R / weight) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = 2 * ((2 : ℝ) ^ (σ⁻¹ * k) / weight) * R := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul h₀.le, mul_comm (k : ℝ)]
      ring
    _ = _ := by
      unfold weight
      rw [← Real.rpow_sub h₀]
      have hj : (j : ℝ) = (L : ℝ) + (k : ℝ) := by exact_mod_cast (show j = L + k by omega)
      have h : σ⁻¹ * (k : ℝ) - r * j = -r * L + -(r - σ⁻¹) * k := by rw [hj]; ring
      have hk : (2 : ℝ) ^ (-(r - σ⁻¹) * (k : ℝ)) = ((2 : ℝ) ^ (-(r - σ⁻¹))) ^ k := by
        rw [Real.rpow_mul h₀.le, Real.rpow_natCast]
      rw [h, Real.rpow_add h₀, hk]
      ring

end SparseGridCertificate
