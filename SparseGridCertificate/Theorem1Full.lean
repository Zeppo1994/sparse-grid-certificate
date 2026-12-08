import SparseGridCertificate.BlendedRecoveryAssembly
import SparseGridCertificate.Theorem20

open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- Proposition 21 in two variables, throughout its full parameter range. -/
theorem planarTrigResidual {p r s : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (hs : 0 < s) (hsr : s < r) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ TrigResidualBoundAt (d := 2) p r s B trigSparseGrid :=
  tensorTrigResidual (d := 1) hp hr hs hsr

/-- Theorem 1's blended error bound, for every admissible exponent and
without an upper restriction on the smoothness. -/
theorem planarBlendedRecovery {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C blendedSparseGrid2 :=
  planarBlendedRecovery_of_trig hp hr (fun _ hs hsr => planarTrigResidual hp hr hs hsr)

/-- Theorem 1's optimal linear sampling rate for every admissible planar
mixed Sobolev space. -/
theorem planarBlendedOptimalSamplingRate {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    PlanarOptimalSamplingRate p r := by
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((le_max_right _ _).trans hr.le)
  obtain ⟨C, hC, hrec⟩ := planarBlendedRecovery hp hr
  exact planarOptimalSamplingRate_of_blended hp.le hr₀ hC hrec

end SparseGridCertificate
