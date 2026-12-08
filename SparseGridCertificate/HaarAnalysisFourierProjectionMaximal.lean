import SparseGridCertificate.HaarAnalysisTorusProjection
import SparseGridCertificate.HaarAnalysisProductFourierMaximal

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1000000

private abbrev PairTorus := CircleTorus × CircleTorus

private def coefficientSlice (k : Fin 2 → ℕ) (f : UnitAddTorus (Fin 2) → ℂ)
    (n : ℤ) (z : UnitAddCircle) : ℂ :=
  ∑ m ∈ frequencyBand (k 1), UnitAddTorus.mFourierCoeff f ![n, m] * AddCircle.fourier m z

private theorem coefficientSlice_continuous (k : Fin 2 → ℕ) (f : UnitAddTorus (Fin 2) → ℂ) (n : ℤ) :
    Continuous (coefficientSlice k f n) := by
  apply continuous_finsetSum
  intro m hm
  exact continuous_const.mul (AddCircle.fourier m).continuous

private theorem fourierBlock_first_expansion (k : Fin 2 → ℕ) (f : UnitAddTorus (Fin 2) → ℂ)
    (u v : CircleTorus) :
    fourierBlock k f (planarTorusCoordinates.symm (u, v)) =
      circleBandPolynomial (k 0) (fun n => coefficientSlice k f n (v 0)) u := by
  let b := UnitAddTorus.mFourierCoeff f
  have hk : k = ![k 0, k 1] := by funext i; fin_cases i <;> rfl
  have he : fourierBlock k f (planarTorusCoordinates.symm (u, v)) =
      ∑ n ∈ frequencyBand (k 0), ∑ m ∈ frequencyBand (k 1),
        b ![n, m] * AddCircle.fourier n (u 0) * AddCircle.fourier m (v 0) := by
    rw [planarTorusCoordinates_symm_apply]
    change (∑ n ∈ frequencyBox k, b n * UnitAddTorus.mFourier n ![u 0, v 0]) = _
    conv_lhs => rw [hk]
    exact trig_frequencyBox_sum_two (k 0) (k 1) b _
  rw [he, circleBandPolynomial]
  simp only [coefficientSlice, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem fourierBlock_second_section_continuous (k : Fin 2 → ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) (u : CircleTorus) :
    Continuous (fun z : UnitAddCircle => fourierBlock k f
      (planarTorusCoordinates.symm (u, fun _ => z))) := by
  have hg := hasProductBands_fourierBlock k f
  obtain ⟨d, hd⟩ := hg.2 u
  have H : (fun z : UnitAddCircle => fourierBlock k f
      (planarTorusCoordinates.symm (u, fun _ => z))) =
      (fun z => circleBandPolynomial (k 1) d (fun _ => z)) := by
    funext z
    exact hd (fun _ => z)
  rw [H]
  exact (continuous_circleBandPolynomial (k 1) d).comp (continuous_pi fun _ => continuous_id)

private theorem torusToSquareLp_ae_fourierBlock {p : ℝ≥0∞}
    (k : Fin 2 → ℕ) (f : UnitAddTorus (Fin 2) → ℂ)
    (F : Lp ℂ p (volume : Measure (UnitAddTorus (Fin 2))))
    (hF : F =ᵐ[(volume : Measure (UnitAddTorus (Fin 2)))] fourierBlock k f) :
    torusToSquareLp F =ᵐ[(volume : Measure I).prod (volume : Measure I)] fun z =>
      fourierBlock k f (planarTorusCoordinates.symm
        (fun _ => intervalToCircle z.1, fun _ => intervalToCircle z.2)) := by
  have h1 := Lp.coeFn_compMeasurePreserving F measurePreserving_squareToTorus
  have h2 := measurePreserving_squareToTorus.quasiMeasurePreserving.ae_eq_comp hF
  filter_upwards [h1, h2] with z h1 h2
  change (Lp.compMeasurePreserving squareToTorus measurePreserving_squareToTorus F) z = _
  rw [h1, h2]
  change fourierBlock k f (squareToTorus z) =
    fourierBlock k f (planarTorusCoordinates.symm (fun _ => intervalToCircle z.1, fun _ => intervalToCircle z.2))
  congr 1

/-- The actual Lp tensor Haar projection of a sharp Fourier block obeys
the product-Peetre pointwise interaction bound. -/
theorem tensorHaarBlock_fourierBlock_ae_ae_le_productMaximal
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j k : Fin 2 → ℕ) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin 2) → ℂ)
    (F : Lp ℂ p (volume : Measure (UnitAddTorus (Fin 2))))
    (hF : F =ᵐ[(volume : Measure (UnitAddTorus (Fin 2)))] fourierBlock k f) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      ‖tensorHaarBlock hp (j 0) (j 1) (torusToSquareLp F) (x, y)‖ₑ ≤
        (haarCellMaximalConstant M * haarBandFactor (j 0) (k 0)) *
        (haarCellMaximalConstant M * haarBandFactor (j 1) (k 1)) *
        torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ))
            (fun _ => intervalToCircle x, fun _ => intervalToCircle y) := by
  let g : PairTorus → ℂ := fourierBlock k f ∘ planarTorusCoordinates.symm
  have H := tensorHaarBlock_ae_ae_torusHaarCellValue hp (j 0) (j 1) (k 0)
    g (coefficientSlice k f) (fourierBlock_first_expansion k f)
    (coefficientSlice_continuous k f) (fourierBlock_second_section_continuous k f)
    (torusToSquareLp F) (torusToSquareLp_ae_fourierBlock k f F hF)
  filter_upwards [H] with y H
  filter_upwards [H] with x H
  rw [H]
  exact torusHaarCellValue_fourierBlock_le_productMaximal j k M hM f
    (fun _ => intervalToCircle x, fun _ => intervalToCircle y)

end
end SparseGridCertificate
