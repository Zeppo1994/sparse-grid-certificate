import SparseGridCertificate.HaarTableBox
import SparseGridCertificate.WhitneyBoxGeometry

open MeasureTheory
open scoped ENNReal TorusHaar unitInterval

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private noncomputable abbrev ν : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)

/-- The project step function lifted to the actual Haar space. -/
noncomputable def tensorSamplingPieceOnSquare (p : ℝ≥0∞) (v : Fin 2 → ℕ) (f : X → ℂ) :
    Lp ℂ p ν := torusToSquareLp (dyadicTableLp (tensorSamplingPieceTable v f) p)

/-- The canonical pointwise representative of a lifted sampling piece. -/
theorem tensorSamplingPieceOnSquare_ae_eq (p : ℝ≥0∞) (v : Fin 2 → ℕ) (f : X → ℂ) :
    tensorSamplingPieceOnSquare p v f =ᵐ[ν] (tensorSamplingPiece2 (v 0) (v 1) f ∘ squareToTorus) := by
  have h := Lp.coeFn_compMeasurePreserving (dyadicTableLp (tensorSamplingPieceTable v f) p)
    measurePreserving_squareToTorus
  have he := measurePreserving_squareToTorus.quasiMeasurePreserving.ae_eq_comp
    (dyadicTableLp_ae_eq (tensorSamplingPieceTable v f) p)
  rw [← tensorSamplingPieceList_eq_dyadicTableFunction, coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2] at he
  exact h.trans he

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The rectangular Haar expansion of a dyadic table has no higher levels. -/
theorem sum_tensorHaarBlock_dyadicTable (hp : p ≠ ∞) {v : Fin 2 → ℕ} (a : DyadicTable v) :
    (∑ b ∈ Finset.range (v 1 + 1), ∑ c ∈ Finset.range (v 0 + 1),
      tensorHaarBlock hp c b (torusToSquareLp (dyadicTableLp a p))) = torusToSquareLp (dyadicTableLp a p) := by
  let f := dyadicTableLp a p
  rw [sum_tensorHaarBlock_rectangle]
  apply Lp.ext
  have hAvg := tensorDyadicAverage_ae_eq_torusCellAverage hp v f
  have h₁ := Lp.coeFn_compMeasurePreserving f measurePreserving_squareToTorus
  have h₂ := measurePreserving_squareToTorus.quasiMeasurePreserving.ae_eq_comp (dyadicTableLp_ae_eq a p)
  refine hAvg.trans (Filter.EventuallyEq.trans ?_ (h₁.trans h₂).symm)
  apply Filter.Eventually.of_forall
  intro x
  change torusTensorCellAverage v f (squareToTorus x) = dyadicTableFunction a (squareToTorus x)
  unfold torusTensorCellAverage
  rw [average_congr (ae_restrict_of_ae (dyadicTableLp_ae_eq a p)), ← averageDyadicTable_eq_setAverage v (fun _ => le_rfl),
    averageDyadicTable_self]

/-- Each actual sampling piece has only the Haar levels below its sampling level. -/
theorem sum_tensorHaarBlock_samplingPiece (hp : p ≠ ∞) (v : Fin 2 → ℕ) (f : X → ℂ) :
    ∑ b ∈ Finset.range (v 1 + 1), ∑ c ∈ Finset.range (v 0 + 1),
      tensorHaarBlock hp c b (tensorSamplingPieceOnSquare p v f) = tensorSamplingPieceOnSquare p v f :=
  sum_tensorHaarBlock_dyadicTable hp (tensorSamplingPieceTable v f)

/-- The step function associated to a sampling piece belongs to every Lp. -/
theorem memLp_tensorSamplingPiece (p : ℝ≥0∞) (v : Fin 2 → ℕ) (f : X → ℂ) :
    MemLp (tensorSamplingPiece2 (v 0) (v 1) f) p volume := by
  rw [← coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2 v f,
    tensorSamplingPieceList_eq_dyadicTableFunction]
  exact memLp_dyadicTableFunction _ _

end SparseGridCertificate
