import SparseGridCertificate.PlanarCorrectionError
import SparseGridCertificate.SamplingQuadratureMajorant
import SparseGridCertificate.WhitneyQuadratureWeights

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)

/-- The piecewise-constant error table is additive on any finite sum of
integrable sampling pieces. -/
theorem hammersleyErrorFunction_filteredSamplingSum (N : ℕ) (b : WhitneyBlock 2)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) (x : X) :
    hammersleyErrorFunction N b (filteredSamplingSum N b s f) x =
      ∑ v ∈ s.filter (b.SamplingBoxInterval N), hammersleyErrorFunction N b (tensorSamplingPiece2 (v 0) (v 1) f) x := by
  let P (v : Fin 2 → ℕ) := tensorSamplingPiece2 (v 0) (v 1) f
  let t := s.filter (b.SamplingBoxInterval N)
  let T : (X → ℂ) →ₗ[ℂ] DyadicTable (b.shape N) :=
    ⟨⟨hammersleyAverageTable N b, hammersleyAverageTable_add N b⟩, hammersleyAverageTable_smul N b⟩
  have h₁ : hammersleyAverageTable N b (∑ v ∈ t, P v) = ∑ v ∈ t, hammersleyAverageTable N b (P v) :=
    map_sum T P t
  have h₂ : exactDyadicTable (b.shape N) (∑ v ∈ t, P v) = ∑ v ∈ t, exactDyadicTable (b.shape N) (P v) := by
    funext k
    unfold exactDyadicTable torusTensorCellAverage
    rw [Finset.sum_apply]
    apply setAverage_finsetSum
    intro v _
    exact (memLp_one_iff_integrable.mp (memLp_tensorSamplingPiece 1 v f)).integrableOn
  let k := fun i => dyadicCellIndex (b.shape N i) (x i)
  change hammersleyAverageTable N b (∑ v ∈ t, P v) k - exactDyadicTable (b.shape N) (∑ v ∈ t, P v) k =
    ∑ v ∈ t, (hammersleyAverageTable N b (P v) k - exactDyadicTable (b.shape N) (P v) k)
  rw [h₁, h₂, Finset.sum_apply, Finset.sum_apply, Finset.sum_sub_distrib]

/-- The real constant before the scale factor in the squared error. -/
noncomputable def planarQuadratureSquareConstant (r σ : ℝ) : ℝ :=
  4 * (1 - ((2 : ℝ) ^ (-(r - σ⁻¹))) ^ 2)⁻¹

theorem planarQuadratureSquareConstant_nonneg {r σ : ℝ} (h : σ⁻¹ < r) :
    0 ≤ planarQuadratureSquareConstant r σ := by
  have hq : (2 : ℝ) ^ (-(r - σ⁻¹)) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (sub_pos.mpr h))
  have h₀ : 0 ≤ (2 : ℝ) ^ (-(r - σ⁻¹)) := by positivity
  have h₂ : 0 ≤ 1 - ((2 : ℝ) ^ (-(r - σ⁻¹))) ^ 2 := by nlinarith
  exact mul_nonneg (by norm_num) (inv_nonneg.mpr h₂)

/-- The two individual net estimates, stated at their actual evaluation
points and on the sampling pieces used by the algorithm. -/
def PlanarHammersleyPieceEstimate (σ : ℝ) : Prop :=
  ∀ (N : ℕ) (b : WhitneyBlock 2), b.Valid N → ∀ (v : Fin 2 → ℕ), b.SamplingBoxInterval N v →
    ∀ (f : X → ℂ) (x : X),
      (b.exactnessLevel N ≥ ∑ i, v i →
        hammersleyErrorFunction N b (tensorSamplingPiece2 (v 0) (v 1) f) x = 0) ∧
      (b.exactnessLevel N < ∑ i, v i →
        ‖hammersleyErrorFunction N b (tensorSamplingPiece2 (v 0) (v 1) f) x‖ ≤
          2 * ((2 : ℝ) ^ ((∑ i, v i) - b.exactnessLevel N)) ^ σ⁻¹ *
            dyadicCellPowerMean (b.shape N) (tensorSamplingPiece2 (v 0) (v 1) f) σ x)

/-- Once the termwise exactness and fine estimates are inserted, the
finite projected proof uses precisely the per-block error weights. -/
theorem planar_block_filtered_error_sq_le {r σ : ℝ} (hσ : 0 < σ) (hrσ : σ⁻¹ < r)
    (hnet : PlanarHammersleyPieceEstimate σ) (N : ℕ) (b : WhitneyBlock 2) (hb : b.Valid N)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) (x : X) :
    ‖hammersleyErrorFunction N b (filteredSamplingSum N b s f) x‖ ^ 2 ≤
      (planarQuadratureSquareConstant r σ * (2 : ℝ) ^ (-2 * r * N)) * planarBlockWeight r b ^ 2 *
        ∑ v ∈ s.filter (b.SamplingBoxInterval N), ((samplingStrongMajorant r σ f v x).toReal) ^ 2 := by
  let t := s.filter (b.SamplingBoxInterval N)
  let fine := t.filter (fun v => b.exactnessLevel N < ∑ i, v i)
  let E (v : Fin 2 → ℕ) := hammersleyErrorFunction N b (tensorSamplingPiece2 (v 0) (v 1) f) x
  let B (v : Fin 2 → ℕ) := (samplingStrongMajorant r σ f v x).toReal
  let K := planarQuadratureSquareConstant r σ * (2 : ℝ) ^ (-2 * r * N)
  have hpos : 0 ≤ K * planarBlockWeight r b ^ 2 :=
    mul_nonneg (mul_nonneg (planarQuadratureSquareConstant_nonneg hrσ) (by positivity)) (sq_nonneg _)
  have hsubset : fine ⊆ t := Finset.filter_subset _ _
  have heq : ∑ v ∈ t, E v = ∑ v ∈ fine, E v := by
    symm
    apply Finset.sum_subset hsubset
    intro v hv hno
    exact (hnet N b hb v (Finset.mem_filter.mp hv).2 f x).1
      (le_of_not_gt fun h => hno (Finset.mem_filter.mpr ⟨hv, h⟩))
  have hs : ∀ v ∈ fine, b.SamplingBoxInterval N v := fun v hv => (Finset.mem_filter.mp (hsubset hv)).2
  have hfine : ∀ v ∈ fine, b.exactnessLevel N < ∑ i, v i := fun v hv => (Finset.mem_filter.mp hv).2
  have h := planar_block_quadrature_sq_le hσ hrσ fine hs hfine B E fun v hv =>
    samplingPiece_quadrature_error_le_majorant b v hσ (hfine v hv).le f x (E v)
      ((hnet N b hb v (hs v hv) f x).2 (hfine v hv))
  rw [hammersleyErrorFunction_filteredSamplingSum]
  change ‖∑ v ∈ t, E v‖ ^ 2 ≤ K * planarBlockWeight r b ^ 2 * ∑ v ∈ t, B v ^ 2
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => sq_nonneg _)) hpos)

end SparseGridCertificate
