import SparseGridCertificate.Theorem1
import SparseGridCertificate.TensorFaureRecovery
import SparseGridCertificate.TrigTensorGridExact

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- Blending with any trigonometric residual bound in the permitted
intermediate range preserves the full rate. -/
theorem exists_blendedRecovery_of_residual {d : ℕ} {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r)
    {A : ℕ → TorusFunctions d → TorusFunctions d}
    (hH : ∀ s, max p⁻¹ (1 / 2) < s → s < 1 → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p s C A)
    (hT : ∀ s, 0 < s → s < r → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      TrigResidualBoundAt (d := d) p r s C trigSparseGrid) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      HaarRecoveryBoundAt p r B (fun N f => trigSparseGrid N f + A N (f - trigSparseGrid N f)) := by
  obtain ⟨s, hs, hs₁, hsr⟩ := exists_blend_smoothness hp hr
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ) < 1 / 2).trans ((le_max_right _ _).trans_lt hs)
  obtain ⟨C₁, hC₁, h₁⟩ := hH s hs hs₁
  obtain ⟨C₂, hC₂, h₂⟩ := hT s hs₀ hsr
  exact ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂,
    blendedRecoveryBound_of_residual hC₂ (fun N f => trigSparseGrid_continuous_forall N f) h₁ h₂⟩

/-- The sparse interpolant of the trigonometric residual is identically zero. -/
theorem tensorSparseInterpolant_trigResidual {d : ℕ} (N : ℕ) (f : TorusFunctions d) :
    tensorSparseInterpolant d N (f - trigSparseGrid N f) = 0 := by
  calc
    _ = tensorSparseInterpolant d N 0 := by
      apply tensorSparseInterpolant_eq_of_eqOn_nodes
      intro x hx
      simp only [Pi.sub_apply, Pi.zero_apply, trigSparseGrid_apply_tensorSparseGridNode f x hx, sub_self]
    _ = 0 := by
      rw [← tensorSparseInterpolantLinear_apply, map_zero]

/-- Theorem 1's blended estimate from the trigonometric residual estimates. -/
theorem planarBlendedRecovery_of_trig {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (hT : ∀ s, 0 < s → s < r → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      TrigResidualBoundAt (d := 2) p r s C trigSparseGrid) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ HaarRecoveryBoundAt p r B blendedSparseGrid2 :=
  exists_blendedRecovery_of_residual hp hr (fun _ hs hs₁ => planarHaarRecovery hp hs hs₁) hT

/-- The planar blended bound gives the exact optimal linear sampling rate. -/
theorem planarOptimalSamplingRate_of_blended {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hrec : HaarRecoveryBoundAt p r B blendedSparseGrid2) :
    PlanarOptimalSamplingRate p r :=
  tensorOptimalSamplingRate_of_upper (d := 1) hp hr (exists_linearSamplingNumber_upper_planar_blended hr hB hrec)

/-- Any bound for the actual blended local Faure rule gives the optimal
sampling rate with its finite sites and linear reconstruction. -/
theorem tensorFaureOptimalSamplingRate_of_blended {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a)
    {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hrec : HaarRecoveryBoundAt p r B (faureBlendedSparseInterpolant ha.ne' hda)) :
    TensorOptimalSamplingRate d p r := by
  let nodes := faureCorrectedGridSites a ha.ne' hda
  let R := faureBlendedReconstruction ha.ne' hda
  obtain ⟨C, hC, hbudget⟩ := exists_faureGridBudget ha hda hd
  have hb (N : ℕ) : (nodes N).card ≤ C * (N + 1) ^ d * 2 ^ N := by
    simpa only [Nat.add_sub_cancel] using hbudget N
  have hR (N : ℕ) (f : nodes N → ℂ) : MemLp (R N f) (ENNReal.ofReal p) volume := by
    change MemLp (faureBlendedReconstruction ha.ne' hda N f) _ _
    rw [faureBlendedReconstruction, LinearMap.comp_apply, faureBlendedSparseLinear_apply]
    exact memLp_faureBlendedSparseInterpolant ha.ne' hda N _ _
  apply tensorOptimalSamplingRate_of_upper hp hr
  obtain ⟨D, hD, hupper⟩ := exists_tensorSamplingNumber_upper (d := d) (p := p) (r := r)
    hr hC nodes hb R hR (faureBlendedReconstruction_samples ha.ne' hda) hB hrec
  exact ⟨D, hD, max C 2, hupper⟩

end SparseGridCertificate
