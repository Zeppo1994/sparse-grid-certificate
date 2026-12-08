import SparseGridCertificate.TrigSharpSynthesis
import SparseGridCertificate.SamplingSquare
import SparseGridCertificate.TrigTensorSampling
import SparseGridCertificate.TrigPolynomialLimit

open MeasureTheory ENNReal
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private theorem trigSquareNorm_trunc_le_tail {d : ℕ} (p s : ℝ) (hp : 0 < p) (N : ℕ)
    (t : Finset (Fin d → ℕ)) (ht : ∀ v ∈ t, N ≤ ∑ i, v i) (f : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ) :
    trigSquareNorm p s (fun v => if v ∈ t then f v else 0) ≤ trigTailSquareNorm p s N f := by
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

/-- Sharp-band synthesis bounds the residual of any finite trigonometric
expansion with the actual sparse-grid pieces. -/
theorem trigFiniteResidual_le {d : ℕ} (p s : ℝ) (hp : 1 < p) (hs : 0 < s)
    [Fact (1 ≤ ENNReal.ofReal p)] (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (N : ℕ) (g : UnitAddTorus (Fin (d + 1)) → ℂ)
    (t : Finset (Fin (d + 1) → ℕ)) (ht : ∀ v ∈ t, N ≤ ∑ i, v i)
    (he : g - trigSparseGrid N g = ∑ v ∈ t, trigTensorDifference v g)
    (hpiece : ∀ v, ∃ (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ),
      trigTensorDifference v g = torusFinitePolynomial S c ∧
        ∀ n ∈ S, ∀ i, (n i).natAbs ≤ 2 ^ v i) :
    mixedSobolevNorm p s (g - trigSparseGrid N g) ≤
      trigSharpSynthesisConstant d p m s * trigTailSquareNorm p s N (fun v => trigTensorDifference v g) := by
  choose S c hpoly hbox using hpiece
  rw [he]
  calc
    _ ≤ trigSharpSynthesisConstant d p m s * trigSquareNorm p s
        (fun v => if v ∈ t then trigTensorDifference v g else 0) := by
      simp_rw [hpoly]
      exact mixedSobolevNorm_sum_torusFinitePolynomial_le p s hp hs m hm hpm t S c (fun v _ => hbox v)
    _ ≤ _ := mul_le_mul' le_rfl (trigSquareNorm_trunc_le_tail p s (zero_lt_one.trans hp) N t ht _)

/-- Combine analysis and synthesis on finite Fourier expansions and pass
to the full input class for the original trigonometric interpolant. -/
theorem exists_trigBanachResidual_of_polynomial_analysis {d : ℕ} {p r s : ℝ}
    (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hs : 0 < s) (hsr : s ≤ r)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hanalysis : ∀ K (f : C(UnitAddTorus (Fin (d + 1)), ℂ)),
      let g := fourierLevelPolynomial K f
      trigSquareNorm p r (fun v => trigTensorDifference v g) ≤ C * mixedSobolevNorm p r g)
    (hresidual : ∀ N K (f : C(UnitAddTorus (Fin (d + 1)), ℂ)),
      let g := fourierLevelPolynomial K f
      ∃ t : Finset (Fin (d + 1) → ℕ), (∀ v ∈ t, N ≤ ∑ i, v i) ∧
        (⇑g - trigSparseGrid N g = ∑ v ∈ t, trigTensorDifference v g))
    (hpiece : ∀ v (g : UnitAddTorus (Fin (d + 1)) → ℂ),
      ∃ (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ),
      trigTensorDifference v g = torusFinitePolynomial S c ∧
        ∀ n ∈ S, ∀ i, (n i).natAbs ≤ 2 ^ v i) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ TrigResidualBoundAt (d := d + 1) p r s B trigSparseGrid := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨(ofReal_one_lt hp).le⟩
  have hp₀ : 0 < p := zero_lt_one.trans hp
  obtain ⟨m, hm⟩ := exists_nat_gt p
  have hm₀ : 1 ≤ m := by
    have hh : (1 : ℝ) < m := hp.trans hm
    exact (by exact_mod_cast hh.le)
  have hpm : ENNReal.ofReal p ≤ (2 * m : ℕ) := by
    have hh : p ≤ ((2 * m : ℕ) : ℝ) := hm.le.trans (by push_cast; linarith [show (0 : ℝ) ≤ m by positivity])
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hh
  let S := trigSharpSynthesisConstant d p m s
  refine ⟨S * C, ENNReal.mul_ne_top (trigSharpSynthesisConstant_ne_top hs) hC, ?_⟩
  apply trigResidualBound_of_fourierLevelPolynomial hp₀ hr tensorTrigContinuous (fun _ _ => rfl)
    continuous_tensorTrigContinuous
  intro N K f
  let g := fourierLevelPolynomial K f
  obtain ⟨t, ht, he⟩ := hresidual N K f
  exact trigRecovery_of_sampling_bounds p r s N hp₀ hsr g S C
    (trigFiniteResidual_le p s hp hs m hm₀ hpm N g t ht he (fun v => hpiece v g)) (hanalysis K f)

end SparseGridCertificate
