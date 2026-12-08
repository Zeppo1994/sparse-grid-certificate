import SparseGridCertificate.TrigSharpSynthesis
import SparseGridCertificate.TrigTensorDifferencePolynomial

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private theorem trigSquareNorm_trunc_le_tail {d : ℕ} (p r : ℝ) (hp : 0 < p) (N : ℕ)
    (t : Finset (Fin (d + 1) → ℕ)) (ht : ∀ v ∈ t, N ≤ ∑ i, v i)
    (u : (Fin (d + 1) → ℕ) → UnitAddTorus (Fin (d + 1)) → ℂ) :
    trigSquareNorm p r (fun v => if v ∈ t then u v else 0) ≤ trigTailSquareNorm p r N u := by
  unfold trigSquareNorm trigTailSquareNorm
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp.le)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply tsum_le_tsum
  intro v
  by_cases hv : v ∈ t
  · simp only [ite_eq_left hv, ite_eq_left (ht v hv), le_refl]
  · simp [hv]

/-- Every finite sum of tensor sampling pieces at or above level N is
bounded by the same-smoothness square-function tail. Hence the piece series is
unconditionally Cauchy in the mixed Sobolev norm once its full square function
is finite. -/
theorem mixedSobolevNorm_finset_tensorDifferences_le_tail {d : ℕ} (p r : ℝ)
    (hp : 1 < p) (hr : 0 < r) [Fact (1 ≤ ENNReal.ofReal p)]
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (N : ℕ) (f : UnitAddTorus (Fin (d + 1)) → ℂ)
    (t : Finset (Fin (d + 1) → ℕ)) (ht : ∀ v ∈ t, N ≤ ∑ i, v i) :
    mixedSobolevNorm p r (∑ v ∈ t, trigTensorDifference v f) ≤
      trigSharpSynthesisConstant d p m r *
        trigTailSquareNorm p r N (fun v => trigTensorDifference v f) := by
  classical
  let u v := trigTensorDifference v f
  choose S c hbox heq using fun v => trigTensorDifference_torusFinitePolynomial v f
  have hsum : (∑ v ∈ t, u v) = ∑ v ∈ t, torusFinitePolynomial (S v) (c v) := by
    apply Finset.sum_congr rfl
    intro v hv
    exact heq v
  calc
    _ = mixedSobolevNorm p r (∑ v ∈ t, torusFinitePolynomial (S v) (c v)) := by rw [hsum]
    _ ≤ trigSharpSynthesisConstant d p m r *
        trigSquareNorm p r (fun v => if v ∈ t then u v else 0) := by
      have hsynth := mixedSobolevNorm_sum_torusFinitePolynomial_le p r hp hr m hm hpm t S c
        (fun v _ => hbox v)
      have he : (fun v => if v ∈ t then torusFinitePolynomial (S v) (c v) else 0) =
          (fun v => if v ∈ t then u v else 0) := by
        funext v
        by_cases hv : v ∈ t
        · simp [hv, u, (heq v).symm]
        · simp [hv]
      rw [he] at hsynth
      exact hsynth
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (trigSquareNorm_trunc_le_tail p r (zero_lt_one.trans hp) N t ht u) (bot_le)

end SparseGridCertificate
