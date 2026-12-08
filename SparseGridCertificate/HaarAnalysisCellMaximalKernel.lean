import SparseGridCertificate.HaarAnalysisTorusFineMaximal
import SparseGridCertificate.HaarAnalysisWeighted

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- A uniform constant for fine and coarse torus Haar cell estimates. -/
def haarCellMaximalConstant (M : ℕ) : ℝ≥0∞ := 4 * (1 + periodicDifferenceConst (Fin 1) M)

theorem haarCellMaximalConstant_ne_top {M : ℕ} (hM : 1 < M) : haarCellMaximalConstant M ≠ ∞ := by
  unfold haarCellMaximalConstant periodicDifferenceConst
  apply ENNReal.mul_ne_top (by norm_num)
  apply ENNReal.add_ne_top.mpr
  refine ⟨by norm_num, ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_⟩
  · apply Rd.decayMaximalConst_ne_top
    simpa [finrank_euclideanSpace] using hM
  · exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  · exact Rd.schwartzDecayConst_ne_top _ _ _

private theorem weight_neg_one (n : ℕ) : ENNReal.dyadicWeight (-1) n = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have h := ENNReal.dyadicWeight_neg 1 n
  rw [h, ENNReal.dyadicWeight]
  simp [ENNReal.rpow_natCast]

private theorem haarBandFactor_zero (k : ℕ) : haarBandFactor 0 k = 1 := by
  by_cases hk : k = 0
  · subst k
    simp [haarBandFactor]
  · simp [haarBandFactor, show ¬ k ≤ 0 by omega]

private theorem haarBandFactor_coarse (j k : ℕ) (h : j < k) : haarBandFactor j k = 1 := by
  simp [haarBandFactor, show ¬ k ≤ j by omega]

/-- The actual one-coordinate Haar cell of a band polynomial is controlled
by the ordinary directional maximal function with the exact no-growth/
one-power interaction kernel, for all Haar and Fourier levels. -/
theorem enorm_torusHaarCellValue_le_maximalKernel {Z : Type*} [MeasurableSpace Z]
    (j k M : ℕ) (hM : 1 < M) (g : CircleTorus × Z → ℂ) (hg : Measurable g)
    (x : CircleTorus × Z) (c : ℤ → ℂ)
    (hc : ∀ t, g (t, x.2) = circleBandPolynomial k c t) :
    ‖torusHaarCellValue j (fun t => g (t, x.2)) x.1‖ₑ ≤
      haarCellMaximalConstant M * haarBandFactor j k * torusCoordinateMax (fun z => ‖g z‖ₑ) x := by
  let D := periodicDifferenceConst (Fin 1) M
  let C := haarCellMaximalConstant M
  let W := torusCoordinateMax (fun z => ‖g z‖ₑ) x
  have hC2 : (2 : ℝ≥0∞) ≤ C := by
    change 2 ≤ 4 * (1 + D)
    calc
      _ ≤ (4 : ℝ≥0∞) := by norm_num
      _ = (4 : ℝ≥0∞) * 1 := by simp
      _ ≤ (4 : ℝ≥0∞) * (1 + D) := mul_le_mul_right (show (1 : ℝ≥0∞) ≤ 1 + D from le_self_add) 4
  have hCD : 4 * D ≤ C := by
    change 4 * D ≤ 4 * (1 + D)
    exact mul_le_mul_right (show D ≤ 1 + D from le_add_left le_rfl) (4 : ℝ≥0∞)
  have hcoarse := enorm_torusHaarCellValue_le_torusCoordinateMax j g hg x
  cases j with
  | zero =>
    rw [haarBandFactor_zero, mul_one]
    exact hcoarse.trans (mul_le_mul_left hC2 W)
  | succ j =>
    by_cases hk : k ≤ j
    · have hpol := enorm_torusHaarCellValue_fourier_fine_maximal j k M hk hM c x.1
      rw [← funext hc] at hpol
      have hm := maximalFunction_le_torusCoordinateMax (fun z => ‖g z‖ₑ) x
      have hscale : j + 1 - k = (j - k) + 1 := by omega
      have hb : haarBandFactor (j + 1) k = ((2 : ℝ≥0∞) ^ (j - k))⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        simp only [haarBandFactor, if_pos (show k ≤ j + 1 by omega), weight_neg_one, hscale,
          pow_succ (2 : ℝ≥0∞) (j - k)]
        exact ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      rw [hb]
      refine hpol.trans ?_
      change 2 * (D * ((2 : ℝ≥0∞) ^ (j - k))⁻¹ * _) ≤
        C * (((2 : ℝ≥0∞) ^ (j - k))⁻¹ * 2⁻¹) * W
      calc
        _ ≤ 2 * (D * ((2 : ℝ≥0∞) ^ (j - k))⁻¹ * W) := by gcongr
        _ = (4 * D) * (((2 : ℝ≥0∞) ^ (j - k))⁻¹ * 2⁻¹) * W := by
          calc
            _ = (2 * (2 : ℝ≥0∞)⁻¹) * (2 * (D * ((2 : ℝ≥0∞) ^ (j - k))⁻¹ * W)) := by
              rw [ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
            _ = _ := by ring
        _ ≤ _ := by gcongr
    · have hbound : haarBandFactor (j + 1) k = 1 := by
        by_cases he : k = j + 1
        · subst k; simp [haarBandFactor]
        · exact haarBandFactor_coarse _ _ (by omega)
      rw [hbound, mul_one]
      exact hcoarse.trans (mul_le_mul_left hC2 W)

end
end SparseGridCertificate
