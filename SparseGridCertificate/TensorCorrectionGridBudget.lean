import SparseGridCertificate.DigitalCorrectionGlobalCost

open scoped Classical

namespace SparseGridCertificate

/-- Summing a uniform per-block stencil budget against the checked Whitney
scale count gives the common sparse-grid and correction sample budget. -/
theorem exists_tensorCorrectionGridBudget {d : ℕ} (hd : 2 ≤ d) {A : ℕ}
    (sites : ℕ → WhitneyBlock d → Finset (UnitAddTorus (Fin d)))
    (hsites : ∀ N b, b ∈ whitneyBlocks d N →
      (sites N b).card ≤ A * 2 ^ (N + overResolutionFor d b.scaleTotal)) :
    ∃ C : ℕ, 0 < C ∧ ∀ N,
      (tensorSparseGridNodes d N ∪ (whitneyBlocks d N).biUnion (sites N)).card ≤
        C * (N + 1) ^ (d - 1) * 2 ^ N := by
  let B : ℝ := d * (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) * faureGlobalCostSeries d
  let K : ℝ := 2 + A * B
  obtain ⟨C, hC⟩ := exists_nat_gt (max 1 K)
  refine ⟨C, by exact_mod_cast ((zero_lt_one.trans_le (le_max_left _ _)).trans hC), fun N => ?_⟩
  let U := (whitneyBlocks d N).biUnion (sites N)
  have hc : ((U.card : ℕ) : ℝ) ≤ ∑ b ∈ whitneyBlocks d N, ((sites N b).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : U.card ≤ ∑ b ∈ whitneyBlocks d N, (sites N b).card)
  have hsum : (∑ b ∈ whitneyBlocks d N, ((sites N b).card : ℝ)) ≤ A * (2 : ℝ) ^ N *
      (B * (N + 1 : ℝ) ^ (d - 1)) := by
    have hW := faureWhitneyBlockWeightSum_le (N := N) hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hW.trans_eq ?_) (by positivity))
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b hb
      have hh := hsites N b hb
      exact_mod_cast (by simpa only [pow_add, mul_assoc] using hh)
    · unfold B
      ring
  have hgrid : ((tensorSparseGridNodes d N).card : ℝ) ≤ 2 * (N + 1 : ℝ) ^ (d - 1) * 2 ^ N := by
    exact_mod_cast (tensorSparseGridNodes_card_le_sharp (N := N) (by omega : 1 ≤ d))
  have hu : ((tensorSparseGridNodes d N ∪ U).card : ℝ) ≤
      ((tensorSparseGridNodes d N).card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast Finset.card_union_le (s := tensorSparseGridNodes d N) (t := U)
  have hr : ((tensorSparseGridNodes d N ∪ U).card : ℝ) ≤ (C : ℝ) * (N + 1 : ℝ) ^ (d - 1) * 2 ^ N := by
    refine hu.trans ((add_le_add hgrid (hc.trans hsum)).trans ?_)
    calc
      _ = K * (N + 1 : ℝ) ^ (d - 1) * 2 ^ N := by unfold K; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC.le) (by positivity)) (by positivity)
  exact_mod_cast hr

end SparseGridCertificate
