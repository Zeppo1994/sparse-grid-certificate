import SparseGridCertificate.PlanarSampling
import SparseGridCertificate.HaarSamplingExpansion
import SparseGridCertificate.TrigResidualExtension

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)

/-- The Haar box evaluated on finite data is itself a step table on the
same finest grid as its input table. -/
theorem haarBoxOfTable_eq_dyadicTableFunction {d N : ℕ} {b : WhitneyBlock d}
    (hb : b.Valid N) (a : DyadicTable (b.shape N)) :
    haarBoxOfTable N b a =
      dyadicTableFunction (fun k => haarBoxOfTable N b a (tensorDyadicNode (b.shape N) k)) := by
  funext x
  let k := fun i => dyadicCellIndex (b.shape N i) (x i)
  let y := tensorDyadicNode (b.shape N) k
  change haarBoxOfTable N b a x = haarBoxOfTable N b a y
  unfold haarBoxOfTable
  apply Finset.sum_congr rfl
  intro mask _
  by_cases hm : ∀ i, mask i = true → 0 < b.haarLower N i
  · rw [if_pos hm, if_pos hm]
    let J (i : Fin d) := if mask i then b.haarLower N i - 1 else b.haarUpper N i
    have hJ (i : Fin d) : J i ≤ b.shape N i := by
      have h := b.haarEnd_bounds hb i
      unfold J
      split_ifs
      · exact (Nat.sub_le _ _).trans (h.1.trans h.2)
      · exact h.2
    have he (i : Fin d) : dyadicCellIndex (J i) (x i) = dyadicCellIndex (J i) (y i) := by
      apply Fin.ext
      change dyadicCellNumber (J i) (x i) = dyadicCellNumber (J i) (dyadicNode (b.shape N i) (k i))
      rw [dyadicCellNumber_coarsen (hJ i), dyadicCellNumber_node_coarsen (hJ i)]
      rfl
    change stencilSign mask * averageDyadicTable J a x = stencilSign mask * averageDyadicTable J a y
    simp only [averageDyadicTable, he]
  · rw [if_neg hm, if_neg hm]

theorem memLp_haarBoxOfTable {d N : ℕ} {b : WhitneyBlock d}
    (hb : b.Valid N) (a : DyadicTable (b.shape N)) (p : ℝ≥0∞) :
    MemLp (haarBoxOfTable N b a) p volume := by
  rw [haarBoxOfTable_eq_dyadicTableFunction hb]
  exact memLp_dyadicTableFunction _ _

theorem memLp_sparseGridInterpolant_two (N : ℕ) (f : X → ℂ) (p : ℝ≥0∞) :
    MemLp (sparseGridInterpolant2 N f) p volume := by
  rw [sparseGridInterpolant2_eq_triangular_sum]
  have he : (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N - j + 1), tensorSamplingPiece2 j k f) =
      fun x => ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N - j + 1), tensorSamplingPiece2 j k f x := by
    funext x
    simp only [Finset.sum_apply]
  rw [he]
  apply memLp_finsetSum
  intro j _
  apply memLp_finsetSum
  intro k _
  have h := memLp_tensorSamplingPiece p (![j, k] : Fin 2 → ℕ) f
  exact h

/-- Both reconstruction algorithms produce genuine Lp functions on any
finite input sample data. -/
theorem memLp_correctedSparseGrid_two (N : ℕ) (f : X → ℂ) (p : ℝ≥0∞) :
    MemLp (correctedSparseGrid2 N f) p volume := by
  change MemLp (sparseGridInterpolant2 N f + (fun x => ∑ b ∈ whitneyBlocks 2 N, haarBoxOfTable N b
    (hammersleyAverageTable N b (samplingBoxFilter N b (f - sparseGridInterpolant2 N f))) x)) p volume
  apply (memLp_sparseGridInterpolant_two N f p).add
  exact memLp_finsetSum _ fun b hb => memLp_haarBoxOfTable (mem_whitneyBlocks.mp hb) _ p

theorem memLp_blendedSparseGrid_two (N : ℕ) (f : X → ℂ) (p : ℝ≥0∞) :
    MemLp (blendedSparseGrid2 N f) p volume := by
  unfold blendedSparseGrid2
  exact ((trigSparseGrid_continuous_forall_two N f).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).add (memLp_correctedSparseGrid_two N _ p)

end SparseGridCertificate
