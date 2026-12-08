import SparseGridCertificate.ProductPeetre
import SparseGridCertificate.SamplingPeetre
import SparseGridCertificate.TrigTensorAnalysis

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev PairTorus := CircleTorus × CircleTorus

/-- The actual two-coordinate torus identified with a pair of one-coordinate tori. -/
noncomputable def planarTorusCoordinates : UnitAddTorus (Fin 2) ≃ᵐ PairTorus :=
  (MeasurableEquiv.piFinTwo (fun _ => UnitAddCircle)).trans
    ((MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm.prodCongr
      (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm)

/-- Product coordinates preserve the normalized Haar probability. -/
theorem measurePreserving_planarTorusCoordinates :
    MeasurePreserving planarTorusCoordinates volume
      ((volume : Measure CircleTorus).prod (volume : Measure CircleTorus)) := by
  have h₁ := measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)
  have h₂ := measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure UnitAddCircle))
  exact (h₁.symm.prod h₁.symm).comp h₂

theorem planarTorusCoordinates_symm_apply (x : PairTorus) :
    planarTorusCoordinates.symm x = ![x.1 0, x.2 0] := by
  funext i
  fin_cases i <;> rfl

theorem planarTorusCoordinates_apply (x : UnitAddTorus (Fin 2)) :
    planarTorusCoordinates x = (fun _ => x 0, fun _ => x 1) := rfl

theorem planarTorusCoordinates_continuous : Continuous planarTorusCoordinates := by
  change Continuous (fun x : UnitAddTorus (Fin 2) => ((fun _ : Fin 1 => x 0), (fun _ : Fin 1 => x 1)))
  fun_prop

/-- Each sharp rectangular Fourier block is a one-dimensional band
polynomial in either coordinate with the other coordinate held fixed. -/
theorem hasProductBands_fourierBlock (k : Fin 2 → ℕ) (f : UnitAddTorus (Fin 2) → ℂ) :
    HasProductBands k (fourierBlock k f ∘ planarTorusCoordinates.symm) := by
  have hk : k = ![k 0, k 1] := by funext i; fin_cases i <;> rfl
  let c := UnitAddTorus.mFourierCoeff f
  have he (x : PairTorus) : fourierBlock k f (planarTorusCoordinates.symm x) =
      ∑ n ∈ frequencyBand (k 0), ∑ m ∈ frequencyBand (k 1),
        c ![n, m] * AddCircle.fourier n (x.1 0) * AddCircle.fourier m (x.2 0) := by
    rw [planarTorusCoordinates_symm_apply]
    change (∑ n ∈ frequencyBox k, c n * UnitAddTorus.mFourier n ![x.1 0, x.2 0]) = _
    conv_lhs => rw [hk]
    exact trig_frequencyBox_sum_two (k 0) (k 1) c _
  constructor
  · intro t
    refine ⟨fun n => ∑ m ∈ frequencyBand (k 1), c ![n, m] * AddCircle.fourier m (t 0), fun u => ?_⟩
    rw [Function.comp_apply, he, circleBandPolynomial]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    ring
  · intro t
    refine ⟨fun m => ∑ n ∈ frequencyBand (k 0), c ![n, m] * AddCircle.fourier n (t 0), fun u => ?_⟩
    rw [Function.comp_apply, he, circleBandPolynomial, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]

private theorem lift_eq_sampling_base (t : CircleTorus) :
    torusCoordinateLift t = WithLp.toLp 2 (fun _ : Fin 1 => (AddCircle.equivIco (1 : ℝ) 0 (t 0) : ℝ)) := by
  apply (WithLp.equiv 2 _).injective
  funext i
  fin_cases i
  rfl

theorem samplingPiece_circleBandPolynomial_le (j k M : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (c : ℤ → ℂ) (t : CircleTorus) :
    ‖samplingPiece j (circleBandPolynomial k c) t‖ₑ ≤
      samplingBandConstant M * samplingBandFactor a j k *
        periodicPeetre k a (circleBandPolynomial k c ∘ Torus.quotientProj) (torusCoordinateLift t) := by
  have h := samplingPiece_polynomial_le_samplingBandFactor j k M ha ha₁
    ((frequencyBand k).image fun n => ![n]) (fun m => c (m 0))
    (circleBandPolynomial_support k) t
  have he := funext (circleBandPolynomial_eq_finset k c)
  rw [lift_eq_sampling_base, he]
  exact h

private theorem productSampling_second_hasBand (j k : ℕ) (g : PairTorus → ℂ)
    (hg : ∀ t, ∃ c, ∀ u, g (u, t) = circleBandPolynomial k c u) (t : CircleTorus) :
    ∃ c, (fun u => samplingPiece j (fun v => g (u, v)) t) = circleBandPolynomial k c := by
  let z (j : ℕ) : CircleTorus := fun _ => dyadicLeftEndpoint j (t 0)
  cases j with
  | zero =>
    obtain ⟨c, hc⟩ := hg (z 0)
    exact ⟨c, funext hc⟩
  | succ j =>
    obtain ⟨c₁, h₁⟩ := hg (z (j + 1))
    obtain ⟨c₀, h₀⟩ := hg (z j)
    refine ⟨c₁ - c₀, funext fun u => ?_⟩
    change g (u, z (j + 1)) - g (u, z j) = _
    rw [h₁, h₀]
    simp only [circleBandPolynomial, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem periodicPeetre_secondSampling_le (j : Fin 2 → ℕ) (k : Fin 2 → ℕ)
    (M : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (g : PairTorus → ℂ)
    (hg : HasProductBands k g) (t : PairTorus) :
    periodicPeetre (k 0) a
        ((fun u => samplingPiece (j 1) (fun v => g (u, v)) t.2) ∘ Torus.quotientProj) (torusCoordinateLift t.1) ≤
      (samplingBandConstant M * samplingBandFactor a (j 1) (k 1)) * productPeetre k a g t := by
  let C := samplingBandConstant M * samplingBandFactor a (j 1) (k 1)
  unfold periodicPeetre
  refine iSup_le fun x => ?_
  obtain ⟨c, hc⟩ := hg.2 (Torus.quotientProj x)
  have h := samplingPiece_circleBandPolynomial_le (j 1) (k 1) M ha ha₁ c t.2
  rw [← funext hc] at h
  have hh := mul_le_mul_left h (coordinatePeetreWeight (k 0) a (torusCoordinateLift t.1) x)
  refine hh.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  simp only [periodicPeetre, Function.comp_apply, ENNReal.iSup_mul]
  refine iSup_le fun y => ?_
  rw [mul_right_comm]
  exact le_iSup_of_le x (le_iSup_of_le y le_rfl)

private theorem coordinateSamplingPiece0_eq_slice (j : ℕ) (f : UnitAddTorus (Fin 2) → ℂ) (x : PairTorus) :
    coordinateSamplingPiece 0 j f (planarTorusCoordinates.symm x) =
      samplingPiece j (fun u => f (planarTorusCoordinates.symm (u, x.2))) x.1 := by
  have he (k : ℕ) : coordinateInterpolant 0 k f (planarTorusCoordinates.symm x) =
      leftEndpointInterpolant k (fun u => f (planarTorusCoordinates.symm (u, x.2))) x.1 := by
    unfold coordinateInterpolant leftEndpointInterpolant
    congr 1
    simp only [planarTorusCoordinates_symm_apply]
    funext i
    fin_cases i <;> simp
  cases j with
  | zero => exact he 0
  | succ j => exact congrArg₂ (· - ·) (he _) (he _)

private theorem coordinateSamplingPiece1_eq_slice (j : ℕ) (f : UnitAddTorus (Fin 2) → ℂ) (x : PairTorus) :
    coordinateSamplingPiece 1 j f (planarTorusCoordinates.symm x) =
      samplingPiece j (fun u => f (planarTorusCoordinates.symm (x.1, u))) x.2 := by
  have he (k : ℕ) : coordinateInterpolant 1 k f (planarTorusCoordinates.symm x) =
      leftEndpointInterpolant k (fun u => f (planarTorusCoordinates.symm (x.1, u))) x.2 := by
    unfold coordinateInterpolant leftEndpointInterpolant
    congr 1
    simp only [planarTorusCoordinates_symm_apply]
    funext i
    fin_cases i <;> simp
  cases j with
  | zero => exact he 0
  | succ j => exact congrArg₂ (· - ·) (he _) (he _)

/-- The tensor sampling piece of an actual sharp Fourier block obeys the
product Peetre estimate with independently decaying or growing factors. -/
theorem tensorSamplingPiece2_fourierBlock_le_productPeetre (j k : Fin 2 → ℕ) (M : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (f : UnitAddTorus (Fin 2) → ℂ) (t : PairTorus) :
    ‖tensorSamplingPiece2 (j 0) (j 1) (fourierBlock k f) (planarTorusCoordinates.symm t)‖ₑ ≤
      samplingBandConstant M ^ 2 * (∏ i, samplingBandFactor a (j i) (k i)) *
        productPeetre k a (fourierBlock k f ∘ planarTorusCoordinates.symm) t := by
  let g := fourierBlock k f ∘ planarTorusCoordinates.symm
  have hg := hasProductBands_fourierBlock k f
  obtain ⟨c, hc⟩ := productSampling_second_hasBand (j 1) (k 0) g hg.1 t.2
  simp only [tensorSamplingPiece2, coordinateSamplingPiece0_eq_slice, coordinateSamplingPiece1_eq_slice]
  change ‖samplingPiece (j 0) (fun u => samplingPiece (j 1) (fun v => g (u, v)) t.2) t.1‖ₑ ≤ _
  have h := samplingPiece_circleBandPolynomial_le (j 0) (k 0) M ha ha₁ c t.1
  rw [← hc] at h
  refine h.trans ((mul_le_mul_right (periodicPeetre_secondSampling_le j k M ha ha₁ g hg t) _).trans_eq ?_)
  simp only [pow_two, Fin.prod_univ_two]
  ring

end SparseGridCertificate
