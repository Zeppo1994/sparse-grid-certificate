import SparseGridCertificate.HaarAnalysisPointwiseTorus
import SparseGridCertificate.HaarAnalysisPointwiseFineMaximal
import SparseGridCertificate.HaarAnalysisCellMaximal

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private def linePoint (u : ℝ) : Line := WithLp.toLp 2 fun _ => u

private theorem quotientProj_linePoint' (x : I) :
    Torus.quotientProj (linePoint x) = fun _ => intervalToCircle x := by
  funext i
  rfl

private theorem linePoint_circlePointInterval' (t : CircleTorus) :
    linePoint (circlePointInterval t) = torusCoordinateLift t := by
  apply (WithLp.equiv 2 _).injective
  funext i
  fin_cases i
  rfl

theorem enorm_torusHaarCellValue_fourier_fine_maximal (j k M : ℕ) (hk : k ≤ j) (hM : 1 < M) (c : ℤ → ℂ) (t : CircleTorus) :
    ‖torusHaarCellValue (j + 1) (circleBandPolynomial k c) t‖ₑ ≤
      2 * (periodicDifferenceConst (Fin 1) M * ((2 : ℝ≥0∞) ^ (j - k))⁻¹ *
        Rd.maximalFunction (fun z : Line => ‖circleBandPolynomial k c (Torus.quotientProj z)‖ₑ)
          (torusCoordinateLift t)) := by
  let S := (frequencyBand k).image (fun n => ![n])
  let C : (Fin 1 → ℤ) → ℂ := fun m => c (m 0)
  let x := circlePointInterval t
  have hpoint : (fun _ : Fin 1 => intervalToCircle x) = t := by
    funext i
    fin_cases i
    exact intervalToCircle_circlePointInterval t
  have hgcont : Continuous (fun z : UnitAddCircle => circleBandPolynomial k c (fun _ => z)) := by
    apply (continuous_circleBandPolynomial k c).comp
    exact continuous_pi fun _ => continuous_id
  have hmeas : AEStronglyMeasurable (fun z : UnitAddCircle => circleBandPolynomial k c (fun _ => z)) volume :=
    hgcont.measurable.aestronglyMeasurable
  have hint : Integrable (fun y : I => ∑ m ∈ S, C m *
      UnitAddTorus.mFourier m (Torus.quotientProj (linePoint y))) (volume : Measure I) := by
    have H : Continuous (fun y : I => ∑ m ∈ S, C m *
        UnitAddTorus.mFourier m (Torus.quotientProj (linePoint y))) := by
      apply continuous_finsetSum
      intro m hm
      apply continuous_const.mul
      apply (UnitAddTorus.mFourier m).continuous.comp
      apply Torus.continuous_quotientProj.comp
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
      exact continuous_pi fun _ => continuous_subtype_val
    exact H.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := enorm_intervalHaarCellValue_fourier_fine_maximal j k M hk hM S C
    (circleBandPolynomial_support k) hint x
  have he : (fun y : I => ∑ m ∈ S, C m *
      UnitAddTorus.mFourier m (Torus.quotientProj (linePoint y))) =
      (fun y => circleBandPolynomial k c (fun _ => intervalToCircle y)) := by
    funext y
    rw [← circleBandPolynomial_eq_finset k c, quotientProj_linePoint']
  change ‖intervalHaarCellValue (j + 1) (fun y : I => ∑ m ∈ S, C m *
    UnitAddTorus.mFourier m (Torus.quotientProj (linePoint y))) x‖ₑ ≤ _ at h
  rw [he, intervalHaarCellValue_eq_torusHaarCellValue _ _ hmeas x (circlePointInterval_lt_one t), hpoint] at h
  have hpoly : (fun z : Line => ∑ m ∈ S, C m * UnitAddTorus.mFourier m (Torus.quotientProj z)) =
      circleBandPolynomial k c ∘ Torus.quotientProj := by
    funext z
    exact (circleBandPolynomial_eq_finset k c _).symm
  have hpoly' : (fun z : Line => ‖∑ m ∈ S, C m * UnitAddTorus.mFourier m (Torus.quotientProj z)‖ₑ) =
      (fun z : Line => ‖circleBandPolynomial k c (Torus.quotientProj z)‖ₑ) := by
    funext z
    exact congrArg (fun v : ℂ => ‖v‖ₑ) (congrFun hpoly z)
  rw [hpoly'] at h
  change _ ≤ 2 * (_ * Rd.maximalFunction _ (linePoint x)) at h
  rw [linePoint_circlePointInterval'] at h
  exact h

end
end SparseGridCertificate
