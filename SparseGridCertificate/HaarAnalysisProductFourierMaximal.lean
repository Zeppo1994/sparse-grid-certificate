import SparseGridCertificate.HaarAnalysisProductMaximal

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

private abbrev PairTorus := CircleTorus × CircleTorus

/-- The actual tensor Haar cell representative of every sharp rectangular
Fourier block satisfies the product-Peetre interaction bound. -/
theorem torusHaarCellValue_fourierBlock_le_productMaximal
    (j k : Fin 2 → ℕ) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin 2) → ℂ) (t : PairTorus) :
    ‖torusHaarCellValue (j 0) (fun u => torusHaarCellValue (j 1)
      (fun v => fourierBlock k f (planarTorusCoordinates.symm (u, v))) t.2) t.1‖ₑ ≤
      (haarCellMaximalConstant M * haarBandFactor (j 0) (k 0)) *
      (haarCellMaximalConstant M * haarBandFactor (j 1) (k 1)) *
        torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ)) t := by
  let b := UnitAddTorus.mFourierCoeff f
  let c (n : ℤ) (z : UnitAddCircle) := ∑ m ∈ frequencyBand (k 1), b ![n, m] * AddCircle.fourier m z
  have hk : k = ![k 0, k 1] := by funext i; fin_cases i <;> rfl
  have he (x : PairTorus) : fourierBlock k f (planarTorusCoordinates.symm x) =
      ∑ n ∈ frequencyBand (k 0), ∑ m ∈ frequencyBand (k 1),
        b ![n, m] * AddCircle.fourier n (x.1 0) * AddCircle.fourier m (x.2 0) := by
    rw [planarTorusCoordinates_symm_apply]
    change (∑ n ∈ frequencyBox k, b n * UnitAddTorus.mFourier n ![x.1 0, x.2 0]) = _
    conv_lhs => rw [hk]
    exact trig_frequencyBox_sum_two (k 0) (k 1) b _
  have hgm : Measurable (fourierBlock k f ∘ planarTorusCoordinates.symm) := by
    have hf : Continuous (fourierBlock k f) := by unfold fourierBlock; fun_prop
    exact hf.measurable.comp planarTorusCoordinates.symm.measurable
  apply torusHaarCellValue_productMaximal j k M hM
    (fourierBlock k f ∘ planarTorusCoordinates.symm) hgm (hasProductBands_fourierBlock k f) c
  · intro u v
    rw [Function.comp_apply, he, circleBandPolynomial]
    simp only [c, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    ring
  · intro l n hn
    have H : Continuous (c n) := by
      apply continuous_finsetSum
      intro m hm
      exact continuous_const.mul (AddCircle.fourier m).continuous
    exact (H.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn

end
end SparseGridCertificate
