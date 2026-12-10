import SparseGridCertificate.HaarTableBox
import SparseGridCertificate.SamplingLimit

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)

/-- The generic tensor sparse interpolant specializes to the exact planar
operator with the triangular set of retained scales. -/
theorem tensorSparseInterpolant_two_eq (N : ℕ) (f : X → ℂ) :
    tensorSparseInterpolant 2 N f = sparseGridInterpolant2 N f := by
  classical
  let D := Finset.range (N + 1)
  let U := (D ×ˢ D).filter (fun t => t.1 + t.2 ≤ N)
  let e (z : ℕ × ℕ) : Fin 2 → ℕ := ![z.1, z.2]
  have he : Function.Injective e := by
    intro a b h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  have hU : tensorSparseLevels 2 N = U.image e := by
    ext v
    rw [mem_tensorSparseLevels_iff_sum_le, Finset.mem_image, Fin.sum_univ_two]
    constructor
    · intro hv
      refine ⟨(v 0, v 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hv⟩, ?_⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
      · funext i; fin_cases i <;> rfl
    · rintro ⟨⟨a, b⟩, hv, rfl⟩
      exact (Finset.mem_filter.mp hv).2
  funext x
  rw [tensorSparseInterpolant, hU, Finset.sum_apply, Finset.sum_image (fun a _ b _ hab => he hab),
    sparseGridInterpolant2_eq_triangular_sum, Finset.sum_filter, Finset.sum_product]
  simp only [coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2, Finset.sum_apply, e, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp ha
  have hB : D.filter (fun b => a + b ≤ N) = Finset.range (N - a + 1) := by
    ext b
    simp only [D, Finset.mem_filter, Finset.mem_range]
    omega
  change (∑ b ∈ D, if a + b ≤ N then tensorSamplingPiece2 a b f x else 0) = _
  rw [← Finset.sum_filter, hB]

/-- The finite dyadic projection at sufficiently high resolution fixes every
sample used by the corrected planar algorithm. -/
theorem correctedSparseGrid2_tensorInterpolant_same {N M : ℕ} (h : N ≤ M) (f : X → ℂ) :
    correctedSparseGrid2 N (tensorLeftEndpointInterpolant (fun _ => M) f) = correctedSparseGrid2 N f := by
  apply correctedSparseGrid2_eq_of_eqOn_nodes
  intro x hx
  unfold tensorLeftEndpointInterpolant
  congr 1
  funext i
  obtain ⟨k, hk⟩ := correctedNodes2_isDyadic hx i
  rw [hk]
  exact dyadicLeftEndpoint_fine_node h k

/-- The piecewise-constant sparse interpolant is measurable for arbitrary
data, since it is a finite sum of table functions. -/
theorem measurable_sparseGridInterpolant2 (N : ℕ) (f : X → ℂ) :
    Measurable (sparseGridInterpolant2 N f) := by
  rw [sparseGridInterpolant2_eq_triangular_sum]
  have he : (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1), tensorSamplingPiece2 a b f) =
      fun x => ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1), tensorSamplingPiece2 a b f x := by
    funext x
    simp only [Finset.sum_apply]
  rw [he]
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    measurable_tensorSamplingPiece2 a b f

/-- A Haar box of a valid Whitney block is a finite sum of measurable
cell averages. -/
theorem measurable_haarBoxOfTable {N : ℕ} {b : WhitneyBlock 2} (hb : b.Valid N)
    (a : DyadicTable (b.shape N)) : Measurable (haarBoxOfTable N b a) := by
  unfold haarBoxOfTable
  apply Finset.measurable_sum
  intro mask _
  by_cases hm : ∀ i, mask i = true → 0 < b.haarLower N i
  · let J (i : Fin 2) := if mask i then b.haarLower N i - 1 else b.haarUpper N i
    have hj (i : Fin 2) : J i ≤ b.shape N i := by
      have h := b.haarEnd_bounds hb i
      unfold J
      split_ifs
      · exact (Nat.sub_le _ _).trans (h.1.trans h.2)
      · exact h.2
    have h : averageDyadicTable J a = torusTensorCellAverage J (dyadicTableFunction a) :=
      funext (averageDyadicTable_eq_setAverage J hj a)
    have hμ : Measurable (averageDyadicTable J a) := by
      rw [h]
      exact measurable_torusTensorCellAverage J (dyadicTableFunction a)
    simp only [if_pos hm]
    exact measurable_const.mul hμ
  · simp only [if_neg hm]
    exact measurable_const

/-- The corrected algorithm itself is a measurable function of position. -/
theorem measurable_correctedSparseGrid2 (N : ℕ) (f : X → ℂ) : Measurable (correctedSparseGrid2 N f) := by
  unfold correctedSparseGrid2
  apply (measurable_sparseGridInterpolant2 N f).add
  change Measurable (fun x => ∑ b ∈ whitneyBlocks 2 N,
    haarBoxOfTable N b (hammersleyAverageTable N b (samplingBoxFilter N b (f - sparseGridInterpolant2 N f))) x)
  exact Finset.measurable_sum _ fun b hb => measurable_haarBoxOfTable (mem_whitneyBlocks.mp hb) _

end SparseGridCertificate
