import SparseGridCertificate.HaarAnalysisSquareSparseProjection
import SparseGridCertificate.HaarAnalysisPropositionFive

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

private theorem squareHaar_lqNorm_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p ((volume : Measure I).prod (volume : Measure I))) (x : I × I) :
    ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ => ‖tensorHaarBlock hp (j 0) (j 1) f x‖ₑ) =
      (∑' u : ℕ × ℕ, ‖tensorHaarBlock hp u.2 u.1 f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  let e : (ℕ × ℕ) ≃ (Fin 2 → ℕ) := (Equiv.prodComm ℕ ℕ).trans (finTwoArrowEquiv ℕ).symm
  have h := ENNReal.lqNorm_comp_equiv (q := 2) e
    (fun j : Fin 2 → ℕ => ‖tensorHaarBlock hp (j 0) (j 1) f x‖ₑ)
  rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)] at h
  simpa [e, Equiv.trans_apply, finTwoArrowEquiv_symm_apply, Function.comp_def,
    ENNReal.rpow_two, one_div] using h.symm

/-- Sparse hyperbolic Haar projection tail for the full planar positive
smoothness range, in the canonical square model. -/
theorem squareHyperbolicHaarProjection_tail {p q r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    [(ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q)]
    (hp : 1 < p) (hq : 1 < q) (hr : 0 < r)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin 2))))
    (hf : mixedSobolevNorm p r f ≠ ∞) (N M : ℕ) (hM : 1 < M) :
    ‖torusToSquareLp f - squareHyperbolicHaarProjection ENNReal.ofReal_ne_top N (torusToSquareLp f)‖ₑ ≤
      ((1 + 9 * ENNReal.ofReal ((2 * (max q (q / (q - 1)) - 1)) ^ 2)) *
       ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2 *
        (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2)) *
        recoveryDecay r N * mixedSobolevNorm p r f := by
  let μ := (volume : Measure I).prod (volume : Measure I)
  let U := torusToSquareLp f
  let R := U - squareHyperbolicHaarProjection ENNReal.ofReal_ne_top N U
  let C := (1 + 9 * ENNReal.ofReal ((2 * (max q (q / (q - 1)) - 1)) ^ 2))
  let D := ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2 *
        (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2)
  let W (x : I × I) := ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ => Rd.mixedWeight r j *
    ‖tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) U x‖ₑ)
  let S (x : I × I) := ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ =>
    ‖tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) R x‖ₑ)
  have hS : AEMeasurable S μ := aemeasurable_lqNorm_comp
    (fun j : Fin 2 → ℕ => (Lp.aestronglyMeasurable (tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) R)).eNorm) 2
  have hW : AEMeasurable W μ := aemeasurable_lqNorm_comp
    (fun j : Fin 2 → ℕ => ((Lp.aestronglyMeasurable (tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) U)).eNorm).const_mul _) 2
  have hpoint : ∀ᵐ x ∂μ, S x ≤ recoveryDecay r N * W x := by
    filter_upwards [squareHyperbolicResidual_block_le ENNReal.ofReal_ne_top hr.le N U] with x hx
    refine (ENNReal.lqNorm_mono (hx)).trans_eq ?_
    exact ENNReal.lqNorm_const_mul _ _
  have hSbound := eLpNorm_mono_eNorm_ae (p := ENNReal.ofReal p)
    (g := fun x => recoveryDecay r N * W x) hS.aestronglyMeasurable
    (hpoint.mono fun x hx => by simpa only [eNorm_eq_self] using hx)
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp))] at hSbound
  have hWbound := tensorHaarSquare_le_mixedSobolevNorm hp hr f hf M hM
  change eLpNorm W _ μ ≤ D * mixedSobolevNorm p r f at hWbound
  have hreverse := eLpNorm_le_tensorHaarSquare (𝕜 := ℂ)
    (ofReal_one_lt hp) ENNReal.ofReal_ne_top (ofReal_one_lt hq) ENNReal.ofReal_ne_top R
  rw [← funext (squareHaar_lqNorm_eq ENNReal.ofReal_ne_top R)] at hreverse
  rw [ENNReal.toReal_ofReal (zero_lt_one.trans hq).le] at hreverse
  change eLpNorm R _ μ ≤ C * eLpNorm S _ μ at hreverse
  rw [← Lp.eNorm_def] at hreverse
  change ‖R‖ₑ ≤ _
  exact hreverse.trans ((mul_le_mul_right (hSbound.trans (mul_le_mul_right hWbound _)) C).trans_eq (by ring))

end
end SparseGridCertificate
