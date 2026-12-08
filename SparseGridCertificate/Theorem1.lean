import SparseGridCertificate.PlanarRecovery
import SparseGridCertificate.SamplingHammersleyQuadrature
import SparseGridCertificate.SamplingNumberRecovery

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)

/-- Theorem 1's common finite dyadic sample set and the two linear
reconstruction maps. Their definitions use only the integer level. -/
theorem planarAlgorithms_common_dyadic_grid (N : ℕ) :
    ((correctedNodes2 N).card : ℝ) ≤ (1 + 192 * planarCostSeries) * (N + 1) * (2 : ℝ) ^ N ∧
    (∀ x ∈ correctedNodes2 N, ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k) ∧
    (∀ f : X → ℂ, correctedReconstruction2 N (fun x => f x.val) = correctedSparseGrid2 N f) ∧
    (∀ f : X → ℂ, blendedReconstruction2 N (fun x => f x.val) = blendedSparseGrid2 N f) :=
  ⟨correctedNodes2_card_le N, fun _ hx => correctedNodes2_isDyadic hx,
    correctedReconstruction2_samples N, blendedReconstruction2_samples N⟩

/-- Theorem 1's Haar recovery error for all of its admissible exponents. -/
theorem planarHaarRecovery {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C correctedSparseGrid2 :=
  exists_planarHaarRecoveryBound_of_pieceEstimate hp hr hr₁
    (fun _ hs => planarHammersleyPieceEstimate_of_gt_one hs)

/-- The Hilbert case of the blended recovery estimate, for every
admissible smoothness. -/
theorem planarBlendedHilbertRecovery {r : ℝ} (hr : 1 / 2 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt 2 r C blendedSparseGrid2 :=
  exists_planarBlendedHilbertBound_of_pieceEstimate hr (fun _ hs => planarHammersleyPieceEstimate_of_gt_one hs)

/-- Two-sided optimal order in the planar sampling problem. -/
def PlanarOptimalSamplingRate (p r : ℝ) : Prop :=
  ∃ c C : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ C ≠ ∞ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    c * samplingRate 1 r M ≤ linearSamplingNumber 2 M p r ∧
      linearSamplingNumber 2 M p r ≤ C * samplingRate 1 r M

private theorem planarOptimalSamplingRate_of_upper {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hupper : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      linearSamplingNumber 2 M p r ≤ C * samplingRate 1 r M) : PlanarOptimalSamplingRate p r := by
  obtain ⟨c, hc, hct, hlow⟩ := exists_linearSamplingNumber_lower (d := 1) hp hr
  obtain ⟨C, hC, M₀, hupp⟩ := hupper
  refine ⟨c, C, hc, hct, hC, max M₀ 1, fun M hM => ?_⟩
  exact ⟨hlow M (zero_lt_one.trans_le ((le_max_right _ _).trans hM)), hupp M ((le_max_left _ _).trans hM)⟩

/-- The exact optimal rate in the full Haar parameter range. -/
theorem planarHaarOptimalSamplingRate {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    PlanarOptimalSamplingRate p r := by
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((le_max_right _ _).trans hr.le)
  obtain ⟨C, hC, hrec⟩ := planarHaarRecovery hp hr hr₁
  exact planarOptimalSamplingRate_of_upper hp.le hr₀ (exists_linearSamplingNumber_upper_planar_corrected hr₀ hC hrec)

/-- The exact optimal rate for every admissible Hilbert-space smoothness. -/
theorem planarHilbertOptimalSamplingRate {r : ℝ} (hr : 1 / 2 < r) : PlanarOptimalSamplingRate 2 r := by
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.le
  obtain ⟨C, hC, hrec⟩ := planarBlendedHilbertRecovery hr
  exact planarOptimalSamplingRate_of_upper (by norm_num) hr₀ (exists_linearSamplingNumber_upper_planar_blended hr₀ hC hrec)

end SparseGridCertificate
