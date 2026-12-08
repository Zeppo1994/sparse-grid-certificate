import SparseGridCertificate.FourierApproximation
import FunctionSpaces.Torus.LpFourierCoefficients
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

/-- Taking a normalized Fourier coefficient is Lipschitz in the sup norm. -/
theorem lipschitz_mFourierCoeff_continuousMap {d : ℕ} (n : Fin d → ℤ) :
    LipschitzWith 1 (fun f : C(UnitAddTorus (Fin d), ℂ) => mFourierCoeff f n) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← mFourierCoeff_continuous_sub, NNReal.coe_one, one_mul]
  unfold mFourierCoeff
  have h (x : UnitAddTorus (Fin d)) : ‖mFourier (-n) x • (⇑f - ⇑g) x‖ ≤ ‖f - g‖ := by
    rw [norm_smul]
    calc
      _ ≤ 1 * ‖(⇑f - ⇑g) x‖ := mul_le_mul_of_nonneg_right (Torus.norm_mFourier_apply_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact (f - g).norm_coe_le_norm x
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := volume) (Eventually.of_forall h))

private theorem continuous_fourierBlock_eval {d : ℕ} (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    Continuous (fun f : C(UnitAddTorus (Fin d), ℂ) => fourierBlock k f x) := by
  unfold fourierBlock
  exact continuous_finsetSum _ (fun n _ => (lipschitz_mFourierCoeff_continuousMap n).continuous.mul continuous_const)

/-- Lower semicontinuity of the exact mixed Sobolev norm in the uniform
norm. This supplies a common passage from polynomial recovery bounds to
continuous representatives, at any positive integrability exponent. -/
theorem mixedSobolevNorm_le_of_tendsto_continuousMap {I : Type*} {n : ℕ} {l : Filter I}
    [l.NeBot] [l.IsCountablyGenerated] (p r : ℝ) (hp : 0 < p)
    (F : I → C(UnitAddTorus (Fin n), ℂ)) (f : C(UnitAddTorus (Fin n), ℂ))
    (hlim : Tendsto F l (𝓝 f)) (B : ℝ≥0∞) (hbound : ∀ᶠ i in l, mixedSobolevNorm p r (F i) ≤ B) :
    mixedSobolevNorm p r f ≤ B := by
  let X := UnitAddTorus (Fin n)
  let W (k : Fin n → ℕ) (g : C(X, ℂ)) (x : X) :=
    ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ i, k i : ℕ)) * ‖fourierBlock k g x‖ ^ 2)
  let A (g : C(X, ℂ)) (x : X) := (∑' k : Fin n → ℕ, W k g x) ^ (p / 2)
  have hmeas (g : C(X, ℂ)) : Measurable (A g) := by
    apply Measurable.pow_const
    apply Measurable.tsum
    intro k
    have hc : Continuous (fourierBlock k g) := by unfold fourierBlock; fun_prop
    exact (continuous_const.mul (hc.norm.pow 2)).measurable.ennreal_ofReal
  have hpoint (x : X) : A f x ≤ liminf (fun i => A (F i) x) l := by
    have hcont (k : Fin n → ℕ) : Continuous (fun g : C(X, ℂ) => W k g x) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_fourierBlock_eval k x).norm.pow 2))
    have he (g : C(X, ℂ)) : A g x = ⨆ s : Finset (Fin n → ℕ), (∑ k ∈ s, W k g x) ^ (p / 2) := by
      unfold A
      rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos (by positivity)]
    have hA : LowerSemicontinuous (fun g : C(X, ℂ) => A g x) := by
      simp_rw [he]
      apply lowerSemicontinuous_iSup
      intro s
      exact (ENNReal.continuous_rpow_const.comp (continuous_finsetSum _ (fun k _ => hcont k))).lowerSemicontinuous
    exact (hA.le_liminf f).trans hlim.liminf_le_liminf_comp
  have hbound' : ∀ᶠ i in l, (∫⁻ x, A (F i) x) ≤ B ^ p := by
    filter_upwards [hbound] with i hi
    have h := ENNReal.rpow_le_rpow hi hp.le
    change ((∫⁻ x, A (F i) x) ^ p⁻¹) ^ p ≤ B ^ p at h
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at h
  have hI : (∫⁻ x, A f x) ≤ B ^ p := (lintegral_mono hpoint).trans
    ((lintegral_liminf_le fun i => hmeas (F i)).trans (liminf_le_of_frequently_le' hbound'.frequently))
  have h := ENNReal.rpow_le_rpow hI (inv_nonneg.mpr hp.le)
  change mixedSobolevNorm p r f ≤ _ at h
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at h

end SparseGridCertificate
