import SparseGridCertificate.TensorHaarSparseProjection
import SparseGridCertificate.PlanarSampling
import SparseGridCertificate.CorrectedSamplingLp

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

set_option maxHeartbeats 1500000

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The levels extracted by a valid correction block lie below the published Haar cutoff. -/
theorem published_haarBox_subset_sparse {N : ℕ} {b : WhitneyBlock (d + 1)}
    (hb : b.Valid N) : tensorHaarLevelBox N b ⊆ tensorSparseLevels (d + 1) N := by
  intro u hu
  apply (mem_tensorSparseLevels_iff_sum_le u).mpr
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans (b.shape_total_le hb)
  exact ((mem_tensorHaarLevelBox.mp hu) i).2.trans (b.haarEnd_bounds hb i).2

/-- An Lp representative of the finite-data Haar reconstruction. -/
noncomputable def publishedHaarRepresentative (hp : p ≠ ∞) (Q : TensorCellQuadrature d)
    (N : ℕ) (f : X d → ℂ) : H d p :=
  tensorSparseInterpolantLp N f + ∑ b ∈ whitneyBlocks (d + 1) N,
    ∑ u ∈ tensorHaarLevelBox N b,
      torusTensorHaarProjection hp (List.finRange (d + 1)) u
        (dyadicTableLp (Q N b (samplingBoxFilter N b
          (f - tensorSparseInterpolant (d + 1) N f))) p)

/-- The representative is the actual pointwise reconstruction almost everywhere. -/
theorem publishedHaarRepresentative_ae (hp : p ≠ ∞) (Q : TensorCellQuadrature d)
    (N : ℕ) (f : X d → ℂ) :
    ⇑(publishedHaarRepresentative hp Q N f) =ᵐ[volume] tensorCorrectedSparse Q N f := by
  unfold publishedHaarRepresentative tensorCorrectedSparse
  refine (Lp.coeFn_add _ _).trans ?_
  refine (tensorSparseInterpolantLp_ae N f).add ?_
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hfun : (fun x => ∑ b ∈ whitneyBlocks (d + 1) N, haarBoxOfTable N b
      (Q N b (samplingBoxFilter N b (f - tensorSparseInterpolant (d + 1) N f))) x) =
      (∑ b ∈ whitneyBlocks (d + 1) N, haarBoxOfTable N b
      (Q N b (samplingBoxFilter N b (f - tensorSparseInterpolant (d + 1) N f)))) := by
    funext x
    simp only [Finset.sum_apply]
  rw [hfun]
  change (∑ b ∈ whitneyBlocks (d + 1) N, ⇑(∑ u ∈ tensorHaarLevelBox N b,
      torusTensorHaarProjection hp (List.finRange (d + 1)) u
        (dyadicTableLp (Q N b (samplingBoxFilter N b
          (f - tensorSparseInterpolant (d + 1) N f))) p))) =ᵐ[volume]
    (∑ b ∈ whitneyBlocks (d + 1) N, haarBoxOfTable N b
      (Q N b (samplingBoxFilter N b (f - tensorSparseInterpolant (d + 1) N f))))
  apply eventuallyEq_sum
  intro b hb
  exact (tensor_haarBoxOfTable_ae_projection (p := p) hp (mem_whitneyBlocks.mp hb) _).symm

/-- The published Haar recovery operator takes values in the range of P_N. -/
theorem publishedHaarRepresentative_mem_range (hp : p ≠ ∞) (Q : TensorCellQuadrature d)
    (N : ℕ) (f : X d → ℂ) :
    publishedHaarRepresentative hp Q N f ∈ Set.range (torusHyperbolicHaarProjection hp N) := by
  refine ⟨publishedHaarRepresentative hp Q N f, ?_⟩
  unfold publishedHaarRepresentative
  rw [map_add, torusHyperbolicHaarProjection_fixes_sparseInterpolant, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have h := published_haarBox_subset_sparse (mem_whitneyBlocks.mp hb) hu
  rw [torusHyperbolicHaarProjection_apply]
  have he (v : Fin (d + 1) → ℕ) :
      torusTensorHaarProjection hp (List.finRange (d + 1)) v
          (torusTensorHaarProjection hp (List.finRange (d + 1)) u
            (dyadicTableLp (Q N b (samplingBoxFilter N b
              (f - tensorSparseInterpolant (d + 1) N f))) p)) =
        if v = u then torusTensorHaarProjection hp (List.finRange (d + 1)) u
          (dyadicTableLp (Q N b (samplingBoxFilter N b
            (f - tensorSparseInterpolant (d + 1) N f))) p) else 0 := by
    have hc := DFunLike.congr_fun (torusTensorHaarProjection_comp hp v u)
      (dyadicTableLp (Q N b (samplingBoxFilter N b
        (f - tensorSparseInterpolant (d + 1) N f))) p)
    by_cases hv : v = u <;> simpa [hv] using hc
  simp only [he, Finset.sum_ite_eq', h, ite_eq_left]

/-- The planar Hammersley tables form an instance of the general cell rule. -/
noncomputable def publishedHammersleyQuadrature : TensorCellQuadrature 1 :=
  fun N b => ⟨⟨hammersleyAverageTable N b, hammersleyAverageTable_add N b⟩,
    hammersleyAverageTable_smul N b⟩

/-- The general representative specializes to the published planar algorithm. -/
theorem publishedPlanarHaarRepresentative_ae (hp : p ≠ ∞)
    (N : ℕ) (f : X 1 → ℂ) :
    ⇑(publishedHaarRepresentative hp publishedHammersleyQuadrature N f) =ᵐ[volume]
      correctedSparseGrid2 N f := by
  refine (publishedHaarRepresentative_ae hp publishedHammersleyQuadrature N f).trans ?_
  apply Filter.Eventually.of_forall
  intro x
  simp [tensorCorrectedSparse, correctedSparseGrid2, whitneyCorrection2,
    publishedHammersleyQuadrature, tensorSparseInterpolant_two_eq]

/-- The actual planar output agrees almost everywhere with an element of
    the range of the hyperbolic Haar projection. -/
theorem publishedPlanarHaar_mem_range_ae (hp : p ≠ ∞)
    (N : ℕ) (f : X 1 → ℂ) :
    ∃ g : H 1 p, g ∈ Set.range (torusHyperbolicHaarProjection hp N) ∧
      ⇑g =ᵐ[volume] correctedSparseGrid2 N f :=
  ⟨publishedHaarRepresentative hp publishedHammersleyQuadrature N f,
    publishedHaarRepresentative_mem_range hp publishedHammersleyQuadrature N f,
    publishedPlanarHaarRepresentative_ae hp N f⟩

end SparseGridCertificate
