import SparseGridCertificate.WhitneyResidualPartition
import SparseGridCertificate.SamplingBlockFilter

open MeasureTheory
open scoped ENNReal TorusHaar unitInterval Classical

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private noncomputable abbrev ν : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)

/-- The nonzero terms of the block-filtered sampling residual over a finite
set of sampled levels. -/
noncomputable def filteredSamplingSum (N : ℕ) (b : WhitneyBlock 2) (s : Finset (Fin 2 → ℕ))
    (f : X → ℂ) : X → ℂ :=
  ∑ v ∈ s.filter (b.SamplingBoxInterval N), tensorSamplingPiece2 (v 0) (v 1) f

/-- The difference between net and exact averages, before Haar projection. -/
noncomputable def hammersleyErrorTable (N : ℕ) (b : WhitneyBlock 2) (f : X → ℂ) : DyadicTable (b.shape N) :=
  hammersleyAverageTable N b f - exactDyadicTable (b.shape N) f

/-- The step function of the errors on each averaging rectangle. -/
noncomputable def hammersleyErrorFunction (N : ℕ) (b : WhitneyBlock 2) (f : X → ℂ) : X → ℂ :=
  dyadicTableFunction (hammersleyErrorTable N b f)

/-- The Lp class of the finite block-filtered residual. -/
noncomputable def filteredSamplingSumLp (p : ℝ≥0∞) (N : ℕ) (b : WhitneyBlock 2)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) : Lp ℂ p (volume : Measure X) :=
  ∑ v ∈ s.filter (b.SamplingBoxInterval N), dyadicTableLp (tensorSamplingPieceTable v f) p

private theorem dyadicTableLp_samplingPiece_ae_eq (p : ℝ≥0∞) (v : Fin 2 → ℕ) (f : X → ℂ) :
    dyadicTableLp (tensorSamplingPieceTable v f) p =ᵐ[volume] tensorSamplingPiece2 (v 0) (v 1) f := by
  have h := dyadicTableLp_ae_eq (tensorSamplingPieceTable v f) p
  rw [← tensorSamplingPieceList_eq_dyadicTableFunction, coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2] at h
  exact h

private theorem filteredSamplingSumLp_ae_eq (p : ℝ≥0∞) (N : ℕ) (b : WhitneyBlock 2)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) :
    filteredSamplingSumLp p N b s f =ᵐ[volume] filteredSamplingSum N b s f := by
  unfold filteredSamplingSumLp filteredSamplingSum
  exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun v _ => dyadicTableLp_samplingPiece_ae_eq p v f)

private theorem exactDyadicTable_congr_ae (shape : Fin 2 → ℕ) {f g : X → ℂ}
    (h : f =ᵐ[volume] g) : exactDyadicTable shape f = exactDyadicTable shape g := by
  funext k
  unfold exactDyadicTable torusTensorCellAverage
  exact average_congr (ae_restrict_of_ae h)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem torusToSquareLp_filteredSamplingSumLp (N : ℕ) (b : WhitneyBlock 2)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) :
    torusToSquareLp (filteredSamplingSumLp p N b s f) =
      ∑ v ∈ s.filter (b.SamplingBoxInterval N), tensorSamplingPieceOnSquare p v f := by
  let T : Lp ℂ p (volume : Measure X) →ₗ[ℂ] Lp ℂ p ν :=
    Lp.compMeasurePreservingₗ ℂ squareToTorus measurePreserving_squareToTorus
  change T (∑ v ∈ s.filter (b.SamplingBoxInterval N), dyadicTableLp (tensorSamplingPieceTable v f) p) =
    ∑ v ∈ s.filter (b.SamplingBoxInterval N), T (dyadicTableLp (tensorSamplingPieceTable v f) p)
  exact map_sum T _ _

/-- Exact correction of a finite filtered block in the Haar space. -/
theorem exact_block_correction_ae (hp : p ≠ ∞) {N : ℕ} {b : WhitneyBlock 2} (hb : b.Valid N)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) :
    (haarBoxOfTable N b (exactDyadicTable (b.shape N) (filteredSamplingSum N b s f)) ∘ squareToTorus) =ᵐ[ν]
      ⇑((∑ v ∈ s.filter (b.SamplingBoxInterval N), ∑ u ∈ b.haarLevelBox N,
        tensorHaarBlock hp u.2 u.1 (tensorSamplingPieceOnSquare p v f)) : Lp ℂ p ν) := by
  rw [← exactDyadicTable_congr_ae _ (filteredSamplingSumLp_ae_eq p N b s f)]
  have he := haarBoxOfTable_exact_ae_eq_tensorHaar hp hb (filteredSamplingSumLp p N b s f)
  rw [torusToSquareLp_filteredSamplingSumLp] at he
  have h (u : ℕ × ℕ) : tensorHaarBlock hp u.2 u.1
      (∑ v ∈ s.filter (b.SamplingBoxInterval N), tensorSamplingPieceOnSquare p v f) =
      ∑ v ∈ s.filter (b.SamplingBoxInterval N), tensorHaarBlock hp u.2 u.1 (tensorSamplingPieceOnSquare p v f) :=
    map_sum (tensorHaarBlockL hp u.2 u.1) _ _
  have hsum : (∑ u ∈ b.haarLevelBox N, (tensorHaarBlock hp u.2 u.1
      (∑ v ∈ s.filter (b.SamplingBoxInterval N), tensorSamplingPieceOnSquare p v f) : Lp ℂ p ν)) =
      ∑ v ∈ s.filter (b.SamplingBoxInterval N), ∑ u ∈ b.haarLevelBox N,
        tensorHaarBlock hp u.2 u.1 (tensorSamplingPieceOnSquare p v f) := by
    simp_rw [h]
    exact Finset.sum_comm
  refine he.trans ((Lp.coeFn_finsetSum _ _).symm.trans (Filter.Eventually.of_forall fun x => ?_))
  exact congrArg (fun z : Lp ℂ p ν => z x) hsum

end SparseGridCertificate
