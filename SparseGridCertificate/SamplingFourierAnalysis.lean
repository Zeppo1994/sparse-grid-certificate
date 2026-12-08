import SparseGridCertificate.ProductPeetreVector
import SparseGridCertificate.FourierApproximation

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private abbrev PairTorus := CircleTorus × CircleTorus

private theorem continuous_coordinateSamplingPiece_eval (i : Fin 2) (j : ℕ)
    {G : Type*} [TopologicalSpace G] (f : G → X → ℂ) (hf : ∀ x, Continuous (fun g => f g x)) (x : X) :
    Continuous (fun g => coordinateSamplingPiece i j (f g) x) := by
  cases j with
  | zero => exact hf _
  | succ j =>
    have h₁ := hf (Function.update x i (dyadicLeftEndpoint (j + 1) (x i)))
    have h₀ := hf (Function.update x i (dyadicLeftEndpoint j (x i)))
    exact h₁.sub h₀

private theorem continuous_tensorSamplingPiece2_eval (j : Fin 2 → ℕ) (x : X) :
    Continuous (fun f : C(X, ℂ) => tensorSamplingPiece2 (j 0) (j 1) f x) :=
  continuous_coordinateSamplingPiece_eval 0 (j 0) (fun f : C(X, ℂ) => coordinateSamplingPiece 1 (j 1) f)
    (fun z => continuous_coordinateSamplingPiece_eval 1 (j 1) (fun f : C(X, ℂ) => ⇑f)
      (fun y => continuous_eval_const y) z) x

private theorem coordinateSamplingPiece_finsetSum {I : Type*} (t : Finset I) (i : Fin 2) (j : ℕ)
    (f : I → X → ℂ) : coordinateSamplingPiece i j (∑ k ∈ t, f k) =
      ∑ k ∈ t, coordinateSamplingPiece i j (f k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext x
    cases j <;> simp [coordinateSamplingPiece, coordinateInterpolant]
  | insert x t hx ih => simp only [Finset.sum_insert hx, coordinateSamplingPiece_add, ih]

private theorem tensorSamplingPiece2_finsetSum {I : Type*} (t : Finset I) (j : Fin 2 → ℕ) (f : I → X → ℂ) :
    tensorSamplingPiece2 (j 0) (j 1) (∑ k ∈ t, f k) =
      ∑ k ∈ t, tensorSamplingPiece2 (j 0) (j 1) (f k) := by
  simp only [tensorSamplingPiece2, coordinateSamplingPiece_finsetSum]

theorem coe_fourierLevelPolynomial_eq_sum {d : ℕ} (K : Finset (Fin d → ℕ))
    (f : C(UnitAddTorus (Fin d), ℂ)) : (fourierLevelPolynomial K f : UnitAddTorus (Fin d) → ℂ) =
      ∑ k ∈ K, fourierBlock k f := by
  unfold fourierLevelPolynomial
  rw [trigBandPolynomial_eq_sum_fourierBlocks]
  apply Finset.sum_congr rfl
  intro k hk
  funext x
  exact fourierBlock_fourierLevelPolynomial K f k x |>.trans (ite_eq_left hk)

/-- The pointwise almost-diagonal bound sums over the sharp frequency
blocks of an arbitrary input, using uniform Fourier convergence. -/
theorem tensorSamplingPiece2_le_tsum_productPeetre (p r : ℝ) (hp : 0 < p)
    (hr : max p⁻¹ (1 / 2) < r) (f : C(X, ℂ)) (hf : InMixedSobolev p r f)
    (j : Fin 2 → ℕ) (M : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (t : PairTorus) :
    ‖tensorSamplingPiece2 (j 0) (j 1) f (planarTorusCoordinates.symm t)‖ₑ ≤
      samplingBandConstant M ^ 2 * ∑' k : Fin 2 → ℕ,
        (∏ i, samplingBandFactor a (j i) (k i)) * productPeetre k a (fourierBlock k f ∘ planarTorusCoordinates.symm) t := by
  have hlim := tendsto_fourierLevelPolynomial p r hp hr f hf
  have h := (continuous_tensorSamplingPiece2_eval j (planarTorusCoordinates.symm t)).enorm.tendsto f |>.comp hlim
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro K
  simp only [Function.comp_apply, coe_fourierLevelPolynomial_eq_sum, tensorSamplingPiece2_finsetSum,
    Finset.sum_apply]
  refine (enorm_sum_le _ _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine (Finset.sum_le_sum (fun k _ => tensorSamplingPiece2_fourierBlock_le_productPeetre j k M ha ha₁ f t)).trans ?_
  simp_rw [mul_assoc (samplingBandConstant M ^ 2)]
  exact ENNReal.sum_le_tsum K

/-- The manuscript’s square-function norm admits the existing weighted
sequence-space expression. -/
theorem trigSquareNorm_eq_vectorLp {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (u : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ)
    (hu : ∀ k, Measurable (u k)) :
    trigSquareNorm p r u = eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => Rd.mixedWeight r k * ‖u k x‖ₑ))
      (ENNReal.ofReal p) volume := by
  have hh : Measurable (fun x => ENNReal.lqNorm 2 (fun k => Rd.mixedWeight r k * ‖u k x‖ₑ)) :=
    measurable_lqNorm_comp (fun j => (hu j).eNorm.const_mul _) 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hh.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div]
  unfold trigSquareNorm
  congr 1
  apply lintegral_congr
  intro x
  rw [eNorm_eq_self, ENNReal.lqNorm_eq_tsum (by norm_num) (by simp), ← ENNReal.rpow_mul]
  norm_num only [ENNReal.toReal_ofNat, one_div, show (1 : ℝ) / 2 * p = p / 2 by ring]
  congr 1
  apply tsum_congr
  intro k
  rw [trig_mixedWeight_eq_ofReal, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity)]

end SparseGridCertificate
