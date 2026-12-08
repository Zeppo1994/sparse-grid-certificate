import SparseGridCertificate.PeetreMaximal
import SparseGridCertificate.PeriodicBandKernel

open MeasureTheory Metric
open scoped ENNReal

namespace SparseGridCertificate

variable {d : Type*} [Fintype d]

private theorem dyadicPeetreWeight (j : ℕ) (x : EuclideanSpace ℝ d) :
    peetreWeight ((2 : ℝ) ^ j)⁻¹ x = 1 + 2 ^ j * ‖x‖ₑ := by
  rw [peetreWeight, div_inv_eq_mul, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, ofReal_norm, mul_comm ‖x‖ₑ]

private theorem dyadicVolume_normalize (j : ℕ) :
    (2 : ℝ≥0∞) ^ (j * Fintype.card d) *
      volume (ball (0 : EuclideanSpace ℝ d) ((2 : ℝ) ^ j)⁻¹) =
        volume (ball (0 : EuclideanSpace ℝ d) 1) := by
  have hj : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  rw [Measure.addHaar_ball_of_pos volume 0 hj, finrank_euclideanSpace,
    ENNReal.ofReal_pow hj.le, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ← ENNReal.inv_pow, ← pow_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]

private theorem lintegral_dilatedBandKernel_eNorm (j : ℕ) :
    (∫⁻ y : EuclideanSpace ℝ d, ‖Rd.dilatedBandKernel j y‖ₑ) =
      eLpNorm (Rd.bandKernel (V := EuclideanSpace ℝ d)) 1 volume := by
  rw [← eLpNorm_one_eq_lintegral_eNorm (Rd.integrable_dilatedBandKernel j).aestronglyMeasurable,
    Rd.eLpNorm_dilatedBandKernel_one]

/-- The constant in the periodic Peetre estimate with a band kernel of
fixed decay order `M`. -/
noncomputable def periodicPeetreConst (d : Type*) [Fintype d] (M : ℕ) (s σ : ℝ) : ℝ≥0∞ :=
  eLpNorm (Rd.bandKernel (V := EuclideanSpace ℝ d)) 1 volume ^ (σ - 1) *
    (Rd.schwartzDecayConst (Rd.bandKernelS (V := EuclideanSpace ℝ d)) 0 M *
      volume (ball (0 : EuclideanSpace ℝ d) 1) * 2 ^ Fintype.card d *
        (1 - (2 : ℝ≥0∞) ^ (Fintype.card d - s))⁻¹)

theorem periodicPeetreConst_ne_top (M : ℕ) {s σ : ℝ}
    (hs : (Fintype.card d : ℝ) < s) (hσ : 1 < σ) :
    periodicPeetreConst d M s σ ≠ ∞ := by
  have hs' : (Module.finrank ℝ (EuclideanSpace ℝ d) : ℝ) < s := by
    rwa [finrank_euclideanSpace]
  have h := real_decay_maximal_const_ne_top (V := EuclideanSpace ℝ d)
    (ρ := 1) hs' (Rd.schwartzDecayConst_ne_top (Rd.bandKernelS (V := EuclideanSpace ℝ d)) 0 M)
  rw [finrank_euclideanSpace] at h
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hσ.le)
    Rd.eLpNorm_bandKernel_ne_top) h

/-- Peetre's pointwise estimate for a finite polynomial and the periodic
lift, with a constant uniform in the dyadic bandwidth. -/
theorem periodicPolynomial_peetre_le (j M : ℕ) {s σ : ℝ}
    (hs : (Fintype.card d : ℝ) < s) (hσ : 1 < σ) (hM : s ≤ M)
    (S : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (hS : ∀ m ∈ S, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (j + 1))
    (x y : EuclideanSpace ℝ d) :
    let g (z : EuclideanSpace ℝ d) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
    ‖g y‖ₑ ^ σ * ((1 + 2 ^ j * ‖x - y‖ₑ : ℝ≥0∞) ^ s)⁻¹ ≤
      periodicPeetreConst d M s σ * Rd.maximalFunction (fun z => ‖g z‖ₑ ^ σ) x := by
  let g (z : EuclideanSpace ℝ d) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
  let K := Rd.dilatedBandKernel (V := EuclideanSpace ℝ d) j
  let ρ := ((2 : ℝ) ^ j)⁻¹
  let B := Rd.schwartzDecayConst (Rd.bandKernelS (V := EuclideanSpace ℝ d)) 0 M
  have hs' : (Module.finrank ℝ (EuclideanSpace ℝ d) : ℝ) < s := by
    rwa [finrank_euclideanSpace]
  have hg : Continuous g := continuous_finsetSum _ (fun m _ =>
    continuous_const.mul ((UnitAddTorus.mFourier m).continuous.comp Torus.continuous_quotientProj))
  have hrep (z : EuclideanSpace ℝ d) : g z = ∫ t, K t * g (z - t) := by
    have hr := (periodicBandKernel_reproduces j S c hS (Torus.quotientProj z)).symm
    simpa only [g, K, Torus.periodicEconv, map_sub] using hr
  have hA : B * (2 : ℝ≥0∞) ^ (j * Fintype.card d) ≠ ∞ :=
    ENNReal.mul_ne_top (Rd.schwartzDecayConst_ne_top _ _ _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hdecay (t : EuclideanSpace ℝ d) :
      ‖K t‖ₑ ≤ B * (2 : ℝ≥0∞) ^ (j * Fintype.card d) * (peetreWeight ρ t ^ s)⁻¹ := by
    have hk := Rd.enorm_dilate_schwartz_le (Rd.bandKernelS (V := EuclideanSpace ℝ d)) M j t
    change ‖K t‖ₑ ≤ B * _ * _
    rw [finrank_euclideanSpace] at hk
    refine hk.trans ?_
    rw [dyadicPeetreWeight]
    apply mul_le_mul_right
    apply ENNReal.inv_le_inv.mpr
    have h := ENNReal.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (1 + 2 ^ j * ‖t‖ₑ : ℝ≥0∞) from le_self_add) hM
    simpa only [ENNReal.rpow_natCast] using h
  have h := reproducing_peetre_le_maximal (show 0 < ρ by dsimp [ρ]; positivity) hs' hσ
    K g (Rd.continuous_dilatedBandKernel j).measurable hg.measurable hA hdecay hrep x y
  rw [dyadicPeetreWeight, finrank_euclideanSpace, lintegral_dilatedBandKernel_eNorm,
    mul_assoc B, dyadicVolume_normalize] at h
  exact h

end SparseGridCertificate
