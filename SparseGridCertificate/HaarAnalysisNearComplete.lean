import SparseGridCertificate.HaarAnalysisNearFinal
import SparseGridCertificate.HaarTableBox

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- Every actual finite-table sampling piece belongs to every Lp space. -/
theorem memLp_tensorSamplingPiece2 (j k : ℕ) (f : UnitAddTorus (Fin 2) → ℂ)
    (p : ℝ≥0∞) : MemLp (tensorSamplingPiece2 j k f) p volume := by
  rw [tensorSamplingPiece2_eq_dyadicTableFunction]
  exact memLp_dyadicTableFunction (tensorSamplingPieceTable ![j, k] f) p

/-- The near-pair bound with its sampling-piece integrability proved. -/
theorem exists_nearSamplingFamily_trigSquare_bound_complete {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N n : ℕ) (v : Fin n → (Fin 2 → ℕ)), Function.Injective v →
      (∀ i, N ≤ ∑ a, v i a) → ∀ (U : Fin n → Finset (ℕ × ℕ)),
      (∀ i u, u ∈ U i → ∀ a, haarIndexToLevel u a ≤ v i a) →
      (∀ i u, u ∈ U i → ¬ IsFarPair N (haarIndexToLevel u) (v i)) →
      ∀ (f : UnitAddTorus (Fin 2) → ℂ),
      eLpNorm (tensorHaarFamily ENNReal.ofReal_ne_top Finset.univ U
        (fun i => torusToSquareLp (nearSamplingLp (p := ENNReal.ofReal p) f (v i)
          (memLp_tensorSamplingPiece2 (v i 0) (v i 1) f (ENNReal.ofReal p))))) (ENNReal.ofReal p)
          ((volume : Measure I).prod (volume : Measure I)) ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) *
          trigSquareNorm p r (fun z => tensorSamplingPiece2 (z 0) (z 1) f) := by
  obtain ⟨C, hC, hbound⟩ := exists_nearSamplingFamily_trigSquare_bound hp hr
  exact ⟨C, hC, fun N n v hv hN U horder hnear f =>
    hbound N n v hv hN U horder hnear f
      (fun i => memLp_tensorSamplingPiece2 (v i 0) (v i 1) f (ENNReal.ofReal p))⟩

end
end SparseGridCertificate
