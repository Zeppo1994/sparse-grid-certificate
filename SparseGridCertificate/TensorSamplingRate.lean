import SparseGridCertificate.TensorRecovery
import SparseGridCertificate.FaurePieceEstimate
import SparseGridCertificate.FaureSamplingRate

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- Two-sided optimal order for sampling recovery on the positive-dimensional torus. -/
def TensorOptimalSamplingRate (d : ℕ) (p r : ℝ) : Prop :=
  ∃ c C : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ C ≠ ∞ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    c * samplingRate d r M ≤ linearSamplingNumber (d + 1) M p r ∧
      linearSamplingNumber (d + 1) M p r ≤ C * samplingRate d r M

theorem tensorOptimalSamplingRate_of_upper {d : ℕ} {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hupper : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      linearSamplingNumber (d + 1) M p r ≤ C * samplingRate d r M) : TensorOptimalSamplingRate d p r := by
  obtain ⟨c, hc, hct, hlow⟩ := exists_linearSamplingNumber_lower (d := d) hp hr
  obtain ⟨C, hC, M₀, hupp⟩ := hupper
  refine ⟨c, C, hc, hct, hC, max M₀ 1, fun M hM => ?_⟩
  exact ⟨hlow M (zero_lt_one.trans_le ((le_max_right _ _).trans hM)), hupp M ((le_max_left _ _).trans hM)⟩

/-- The locally translated Faure net realizes the quadratic Haar estimate
on each dyadic parent, and yields the full recovery error once the tensor
Haar overlap estimate is supplied. -/
theorem tensorFaureHaarRecovery_of_overlap {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a)
    {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hH : TensorHaarWeightedBound d (ENNReal.ofReal p) ENNReal.ofReal_ne_top C) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ HaarRecoveryBoundAt p r B (faureCorrectedSparseInterpolant a ha.ne' hda) :=
  exists_tensorHaarRecoveryBound_of_pieceEstimate hd hp hr hr₁ hC hH (faureCellQuadrature ha.ne' hda)
    (fun _ hs => ⟨_, by positivity, faurePieceQuadratureAt ha hda hs⟩)
    (fun _ _ h f => faureCorrectedSparseInterpolant_tensorInterpolant_same ha.ne' hda h f)

set_option maxHeartbeats 600000 in
/-- A finite locally translated Faure recovery with the asserted error
realizes the optimal order of the linear sampling numbers. -/
theorem tensorFaureOptimalSamplingRate_of_haar {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a)
    {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hrec : HaarRecoveryBoundAt p r B (faureCorrectedSparseInterpolant a ha.ne' hda)) :
    TensorOptimalSamplingRate d p r := by
  let nodes := faureCorrectedGridSites a ha.ne' hda
  let R := faureReconstruction ha.ne' hda
  obtain ⟨C, hC, hbudget⟩ := exists_faureGridBudget ha hda hd
  have hb (N : ℕ) : (nodes N).card ≤ C * (N + 1) ^ d * 2 ^ N := by
    simpa only [Nat.add_sub_cancel] using hbudget N
  have hR (N : ℕ) (f : nodes N → ℂ) : MemLp (R N f) (ENNReal.ofReal p) volume := by
    change MemLp (faureReconstruction ha.ne' hda N f) _ _
    rw [faureReconstruction, LinearMap.comp_apply, faureCorrectedSparseLinear_apply]
    exact memLp_faureCorrectedSparseInterpolant ha.ne' hda N _ _
  apply tensorOptimalSamplingRate_of_upper hp hr
  obtain ⟨D, hD, hupper⟩ := exists_tensorSamplingNumber_upper (d := d) (p := p) (r := r)
    hr hC nodes hb R hR (faureReconstruction_samples ha.ne' hda) hB hrec
  exact ⟨D, hD, max C 2, hupper⟩

end SparseGridCertificate
