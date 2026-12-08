import SparseGridCertificate.HaarAnalysisPointwiseFine
import SparseGridCertificate.HaarAnalysisPointwiseCoarse
import SparseGridCertificate.HaarAnalysisPointwiseZero

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private def linePoint (u : ℝ) : Line := WithLp.toLp 2 fun _ => u

/-- The canonical half-open representative of a circle point lies in the
closed interval used to define the Haar projection. -/
def circlePointInterval (t : CircleTorus) : I :=
  ⟨AddCircle.equivIco (1 : ℝ) 0 (t 0), by
    constructor
    · exact (AddCircle.equivIco (1 : ℝ) 0 (t 0)).property.1
    · simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (t 0)).property.2.le⟩

theorem circlePointInterval_lt_one (t : CircleTorus) : (circlePointInterval t : ℝ) < 1 := by
  simpa [circlePointInterval] using (AddCircle.equivIco (1 : ℝ) 0 (t 0)).property.2

theorem intervalToCircle_circlePointInterval (t : CircleTorus) :
    intervalToCircle (circlePointInterval t) = t 0 := by
  exact AddCircle.coe_equivIco

theorem linePoint_circlePointInterval (t : CircleTorus) :
    linePoint (circlePointInterval t) = torusCoordinateLift t := by
  apply (WithLp.equiv 2 _).injective
  funext i
  fin_cases i
  rfl

theorem quotientProj_linePoint (x : I) :
    Torus.quotientProj (linePoint x) = fun _ => intervalToCircle x := by
  funext i
  rfl

theorem continuous_circleBandPolynomial (k : ℕ) (c : ℤ → ℂ) :
    Continuous (circleBandPolynomial k c) := by
  have he := funext (circleBandPolynomial_eq_finset k c)
  rw [he]
  exact continuous_finsetSum _ (fun m _ => continuous_const.mul (UnitAddTorus.mFourier m).continuous)

/-- Every fine-scale torus Haar cell value of a band polynomial has the
one-power bandwidth-to-mesh gain at each torus point. -/
theorem enorm_torusHaarCellValue_fourier_fine (j k M : ℕ) (hk : k ≤ j)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (c : ℤ → ℂ) (t : CircleTorus) :
    ‖torusHaarCellValue (j + 1) (circleBandPolynomial k c) t‖ₑ ≤
      2 * ((2 : ℝ≥0∞) ^ (M + 1) *
        Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (M + 1) *
        Rd.peetreIntegral Line M * ((2 : ℝ≥0∞) ^ (j - k))⁻¹ *
        periodicPeetre k a (circleBandPolynomial k c ∘ Torus.quotientProj)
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
  have h := enorm_intervalHaarCellValue_fourier_fine j k M hk ha ha₁ S C
    (circleBandPolynomial_support k) hint x
  have he : (fun y : I => ∑ m ∈ S, C m *
      UnitAddTorus.mFourier m (Torus.quotientProj (linePoint y))) =
      (fun y => circleBandPolynomial k c (fun _ => intervalToCircle y)) := by
    funext y
    rw [← circleBandPolynomial_eq_finset k c, quotientProj_linePoint]
  change ‖intervalHaarCellValue (j + 1) (fun y : I => ∑ m ∈ S, C m *
    UnitAddTorus.mFourier m (Torus.quotientProj (linePoint y))) x‖ₑ ≤ _ at h
  rw [he, intervalHaarCellValue_eq_torusHaarCellValue _ _ hmeas x (circlePointInterval_lt_one t), hpoint] at h
  have hpoly : (fun z : Line => ∑ m ∈ S, C m * UnitAddTorus.mFourier m (Torus.quotientProj z)) =
      circleBandPolynomial k c ∘ Torus.quotientProj := by
    funext z
    exact (circleBandPolynomial_eq_finset k c _).symm
  rw [hpoly] at h
  change _ ≤ 2 * (_ * periodicPeetre k a _ (linePoint x)) at h
  rw [linePoint_circlePointInterval] at h
  exact h

/-- The coarse-scale torus Haar cell bound holds pointwise for continuous input. -/
theorem enorm_torusHaarCellValue_le_peetre_coarse (j k : ℕ) (hjk : j ≤ k)
    {a : ℝ} (ha : 0 ≤ a) (g : CircleTorus → ℂ) (hg : Continuous g) (t : CircleTorus) :
    ‖torusHaarCellValue (j + 1) g t‖ₑ ≤
      2 * (2 * ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ (k - j)) ^ a *
        periodicPeetre k a (g ∘ Torus.quotientProj) (torusCoordinateLift t)) := by
  let x := circlePointInterval t
  have hpoint : (fun _ : Fin 1 => intervalToCircle x) = t := by
    funext i
    fin_cases i
    exact intervalToCircle_circlePointInterval t
  have hc : Continuous (fun z : UnitAddCircle => g (fun _ => z)) :=
    hg.comp (continuous_pi fun _ => continuous_id)
  have hmeas : AEStronglyMeasurable (fun z : UnitAddCircle => g (fun _ => z)) volume :=
    hc.measurable.aestronglyMeasurable
  have hint : Integrable (fun y : I => (g ∘ Torus.quotientProj) (linePoint y)) (volume : Measure I) := by
    have H : Continuous (fun y : I => (g ∘ Torus.quotientProj) (linePoint y)) := by
      apply hg.comp
      apply Torus.continuous_quotientProj.comp
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
      exact continuous_pi fun _ => continuous_subtypeVal
    exact H.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := enorm_intervalHaarCellValue_le_peetre_coarse j k hjk ha (g ∘ Torus.quotientProj) hint x
  change ‖intervalHaarCellValue (j + 1) (fun y : I => (g ∘ Torus.quotientProj) (linePoint y)) x‖ₑ ≤ _ at h
  simp only [Function.comp_apply, quotientProj_linePoint,
    intervalHaarCellValue_eq_torusHaarCellValue _ _ hmeas x (circlePointInterval_lt_one t), hpoint] at h
  change _ ≤ 2 * (2 * _ * _ * periodicPeetre k a _ (linePoint x)) at h
  rw [linePoint_circlePointInterval] at h
  exact h

/-- The zero-level torus Haar cell is controlled by the Peetre supremum. -/
theorem enorm_torusHaarCellValue_zero_le_peetre (k : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (g : CircleTorus → ℂ) (hg : Continuous g) (t : CircleTorus) :
    ‖torusHaarCellValue 0 g t‖ₑ ≤
      ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ k) ^ a *
        periodicPeetre k a (g ∘ Torus.quotientProj) (torusCoordinateLift t) := by
  let x := circlePointInterval t
  have hpoint : (fun _ : Fin 1 => intervalToCircle x) = t := by
    funext i
    fin_cases i
    exact intervalToCircle_circlePointInterval t
  have hc : Continuous (fun z : UnitAddCircle => g (fun _ => z)) :=
    hg.comp (continuous_pi fun _ => continuous_id)
  have hmeas : AEStronglyMeasurable (fun z : UnitAddCircle => g (fun _ => z)) volume :=
    hc.measurable.aestronglyMeasurable
  have h := enorm_intervalHaarCellValue_zero_le_peetre k ha (g ∘ Torus.quotientProj) x
  change ‖intervalHaarCellValue 0 (fun y : I => (g ∘ Torus.quotientProj) (linePoint y)) x‖ₑ ≤ _ at h
  simp only [Function.comp_apply, quotientProj_linePoint,
    intervalHaarCellValue_eq_torusHaarCellValue _ _ hmeas x (circlePointInterval_lt_one t), hpoint] at h
  change _ ≤ _ * _ * periodicPeetre k a _ (linePoint x) at h
  rw [linePoint_circlePointInterval] at h
  exact h

end
end SparseGridCertificate
