import SparseGridCertificate.HaarAnalysisNear
import SparseGridCertificate.SamplingFourierAnalysis
import SparseGridCertificate.SamplingGeometry

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

/-- Lemma 18's near-pair bound for a finite collection of actual sampling
pieces, in terms of the manuscript's `trigSquareNorm`. -/
theorem exists_nearSamplingFamily_trigSquare_bound {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N n : ℕ) (v : Fin n → (Fin 2 → ℕ)), Function.Injective v →
      (∀ i, N ≤ ∑ a, v i a) → ∀ (U : Fin n → Finset (ℕ × ℕ)),
      (∀ i u, u ∈ U i → ∀ a, haarIndexToLevel u a ≤ v i a) →
      (∀ i u, u ∈ U i → ¬ IsFarPair N (haarIndexToLevel u) (v i)) →
      ∀ (f : UnitAddTorus (Fin 2) → ℂ)
        (hf : ∀ i, MemLp (tensorSamplingPiece2 (v i 0) (v i 1) f) (ENNReal.ofReal p) volume),
      eLpNorm (tensorHaarFamily ENNReal.ofReal_ne_top Finset.univ U
        (fun i => torusToSquareLp (nearSamplingLp f (v i) (hf i)))) (ENNReal.ofReal p)
          ((volume : Measure I).prod (volume : Measure I)) ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) *
          trigSquareNorm p r (fun z => tensorSamplingPiece2 (z 0) (z 1) f) := by
  obtain ⟨C, hC, hbound⟩ := exists_nearSamplingFamily_vector_bound (p := p) (r := r) hp hr
  refine ⟨C, hC, ?_⟩
  intro N n v hv hN U horder hnear f hf
  have h := hbound N n v hv hN U horder hnear f hf
    (fun i => measurable_tensorSamplingPiece2 (v i 0) (v i 1) f)
  rw [← trigSquareNorm_eq_vectorLp p r (zero_lt_one.trans hp)
    (fun z => tensorSamplingPiece2 (z 0) (z 1) f)
    (fun z => measurable_tensorSamplingPiece2 (z 0) (z 1) f)] at h
  exact h

end
end SparseGridCertificate
