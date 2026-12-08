import SparseGridCertificate.BlockBudget
import SparseGridCertificate.CorrectedSampling

namespace SparseGridCertificate

/-- Each parent of a block contributes at most one stencil per Hammersley word. -/
theorem blockCorrectionSites2_card_le {N : ℕ} {block : WhitneyBlock 2} (hb : block.Valid N) :
    (blockCorrectionSites2 N block).card ≤ 4 * 2 ^ block.exactnessLevel N := by
  classical
  unfold blockCorrectionSites2
  calc
    _ ≤ ∑ parent : DyadicIndex (block.shape N),
        ∑ word : Fin (block.refinement N) → Bool, (stencilSites N block
          (parentHammersleyPoint (block.shape N) parent word)).card := by
      exact Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _ : DyadicIndex (block.shape N), ∑ _ : Fin (block.refinement N) → Bool, 4 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => stencilSites_card_le _ _ _
    _ = _ := by
      have ha : Fintype.card (DyadicIndex (block.shape N)) =
          2 ^ (∑ i, block.shape N i) := by
        simp [DyadicIndex, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
      have hw : Fintype.card (Fin (block.refinement N) → Bool) = 2 ^ block.refinement N := by
        simp
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ha, hw]
      rw [← mul_assoc, mul_comm _ 4]
      congr 1
      simpa using block.rectangle_net_count hb 0

/-- The planar correction uses at most a constant times `(N+1)2^N` sites. -/
theorem correctionSites2_card_le (N : ℕ) :
    ((correctionSites2 N).card : ℝ) ≤
      192 * (N + 1) * (2 : ℝ) ^ N * planarCostSeries := by
  classical
  have hb : (correctionSites2 N).card ≤
      ∑ block ∈ whitneyBlocks 2 N, 4 * 2 ^ block.exactnessLevel N := by
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ h => blockCorrectionSites2_card_le (mem_whitneyBlocks.mp h))
  have hr : ((correctionSites2 N).card : ℝ) ≤
      ∑ block ∈ whitneyBlocks 2 N, 4 * (2 : ℝ) ^ (block.exactnessLevel N) := by
    exact_mod_cast hb
  simp only [WhitneyBlock.exactnessLevel, overResolutionDigits_eq,
    pow_add, ← mul_assoc, ← Finset.mul_sum] at hr
  exact hr.trans ((mul_le_mul_of_nonneg_left (planar_extra_digits_budget N)
    (show 0 ≤ 4 * (2 : ℝ) ^ N by positivity)).trans_eq (by ring))

/-- The sparse-grid nodes and their correction sites have the same order of
growth as the original sparse grid. The displayed constant is independent
of smoothness and integrability. -/
theorem correctedNodes2_card_le (N : ℕ) :
    ((correctedNodes2 N).card : ℝ) ≤
      (1 + 192 * planarCostSeries) * (N + 1) * (2 : ℝ) ^ N := by
  classical
  have hc : ((correctedNodes2 N).card : ℝ) ≤
      ((sparseGridNodes2 N).card : ℝ) + ((correctionSites2 N).card : ℝ) := by
    exact_mod_cast (Finset.card_union_le (sparseGridNodes2 N) (correctionSites2 N))
  have hs : ((sparseGridNodes2 N).card : ℝ) ≤ (N + 1) * (2 : ℝ) ^ N := by
    exact_mod_cast sparseGridNodes2_card_le N
  exact hc.trans ((add_le_add hs (correctionSites2_card_le N)).trans_eq (by ring))

end SparseGridCertificate
