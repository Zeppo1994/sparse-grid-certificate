import SparseGridCertificate.HaarAnalysisMixedFractionalHilbert
import SparseGridCertificate.HaarAnalysisZeroAllDimensions
import SparseGridCertificate.TorusAxisFamilySquare

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1200000

/-- The actual Lp Fourier block with the manuscript's dyadic weight. -/
def mixedWeightedFourierBlockLp {d : ℕ} (p r : ℝ)
    (k : Fin d → ℕ) (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin d)))) :=
  (((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ) • fourierBlockLp (ENNReal.ofReal p) k f

/-- The square norm of the weighted Lp blocks is exactly the manuscript norm. -/
theorem mixedSobolevNorm_eq_weightedBlockSquare {d : ℕ} {p : ℝ} (hp : 0 < p) (r : ℝ)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin d)))) :
    mixedSobolevNorm p r f = eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin d → ℕ =>
      ‖mixedWeightedFourierBlockLp p r k f x‖ₑ)) (ENNReal.ofReal p) volume := by
  rw [← trigSquareNorm_fourierBlock, trigSquareNorm_eq_vectorLp p r hp _
    (fun k => (continuous_fourierBlock k f).measurable)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.2 (fun k : Fin d → ℕ => fourierBlockLp_ae (ENNReal.ofReal p) k f),
    ae_all_iff.2 (fun k : Fin d → ℕ => Lp.coeFn_smul
      (((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ) (fourierBlockLp (ENNReal.ofReal p) k f))] with x hx hy
  congr 1
  funext k
  unfold mixedWeightedFourierBlockLp
  rw [hy k]
  simp only [Pi.smul_apply, smul_eq_mul, hx k]
  have hW : ‖(((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal ((2 : ℝ) ^ (r * (∑ i, k i : ℕ))) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [eNorm_mul, trig_mixedWeight_eq_ofReal, hW]

/-- Any two uniformly square-bounded normalized multiplier families which
intertwine the weighted Fourier blocks and the derivative blocks yield the
full mixed derivative norm comparison. -/
theorem mixedFractionalGraph_equivalence_of_blockOperators {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ)
    (F G : (Fin (d + 1) → ℕ) →
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (A B : ℝ≥0∞) (hA : A ≠ ∞) (hB : B ≠ ∞)
    (hF : ∀ (u : (Fin (d + 1) → ℕ) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1))))), eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖F k (u k) x‖ₑ)) (ENNReal.ofReal p) volume ≤
      A * eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖u k x‖ₑ)) (ENNReal.ofReal p) volume)
    (hG : ∀ (u : (Fin (d + 1) → ℕ) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1))))), eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖G k (u k) x‖ₑ)) (ENNReal.ofReal p) volume ≤
      B * eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖u k x‖ₑ)) (ENNReal.ofReal p) volume)
    (f g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hf : ∀ k, F k (mixedWeightedFourierBlockLp p r k f) = fourierBlockLp (ENNReal.ofReal p) k g)
    (hg : ∀ k, G k (fourierBlockLp (ENNReal.ofReal p) k g) = mixedWeightedFourierBlockLp p r k f) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧
      mixedSobolevNorm p r f ≤ C * ‖g‖ₑ ∧ ‖g‖ₑ ≤ D * mixedSobolevNorm p r f := by
  obtain ⟨C, D, hC, hD, hEq⟩ := exists_mixedSobolevNorm_zero_equivalence (d := d) hp
  refine ⟨B * C, D * A, ENNReal.mul_ne_top hB hC, ENNReal.mul_ne_top hD hA, ?_, ?_⟩
  · have h := hG (fun k => fourierBlockLp (ENNReal.ofReal p) k g)
    simp_rw [hg] at h
    rw [← mixedSobolevNorm_eq_weightedBlockSquare (zero_lt_one.trans hp) r f,
      ← mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp) g] at h
    exact h.trans ((mul_le_mul_right (hEq g).1 B).trans_eq (by ring))
  · have h := hF (fun k => mixedWeightedFourierBlockLp p r k f)
    simp_rw [hf] at h
    rw [← mixedSobolevNorm_eq_weightedBlockSquare (zero_lt_one.trans hp) r f,
      ← mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp) g] at h
    exact (hEq g).2.trans ((mul_le_mul_right h D).trans_eq (by ring))

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
noncomputable section
set_option maxHeartbeats 1200000

private theorem mixedGraph_mFourierCoeff_block {d : ℕ} (p : ℝ≥0∞) (k : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (n : Fin d → ℤ) :
    mFourierCoeff (fourierBlockLp p k f) n = if n ∈ frequencyBox k then mFourierCoeff f n else 0 := by
  rw [Torus.mFourierCoeff_congr_ae (fourierBlockLp_ae p k f) n]
  have he : fourierBlock k f = synthesizeFourier (frequencyBox k) (fun m => mFourierCoeff f m.val) := by
    funext x
    rw [synthesizeFourier_apply, fourierBlock, ← Finset.sum_coe_sort (frequencyBox k)]
  rw [he, mFourierCoeff_synthesizeFourier]
  split_ifs <;> rfl

/-- Coefficient-level identification turns a sharp-band multiplier into the
actual mixed fractional derivative block. -/
theorem mixedFractionalGraph_forward_block {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (r : ℝ)
    (f g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hfg : IsMixedFractionalDerivative r f g) (k : Fin (d + 1) → ℕ)
    (T : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (w : (Fin (d + 1) → ℤ) → ℂ)
    (hT : ∀ n, mFourierCoeff (T (fourierBlockLp (ENNReal.ofReal p) k f)) n =
      if n ∈ frequencyBox k then w n * mFourierCoeff f n else 0)
    (hw : ∀ n ∈ frequencyBox k,
      (((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ) * w n = mixedFractionalMultiplier r n) :
    T (mixedWeightedFourierBlockLp p r k f) = fourierBlockLp (ENNReal.ofReal p) k g := by
  apply Torus.eq_of_mFourierCoeff_eq
  intro n
  rw [mixedWeightedFourierBlockLp, map_smul, Torus.mFourierCoeff_smul, hT n,
    mixedGraph_mFourierCoeff_block]
  by_cases hn : n ∈ frequencyBox k
  · simp only [hn, ↓reduceIte]
    rw [← mul_assoc, hw n hn, ← hfg n]
  · simp [hn]

/-- The inverse sharp-band multiplier reconstructs the weighted original block
from the mixed fractional derivative block. -/
theorem mixedFractionalGraph_reverse_block {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (r : ℝ)
    (f g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hfg : IsMixedFractionalDerivative r f g) (k : Fin (d + 1) → ℕ)
    (T : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (w : (Fin (d + 1) → ℤ) → ℂ)
    (hT : ∀ n, mFourierCoeff (T (fourierBlockLp (ENNReal.ofReal p) k g)) n =
      if n ∈ frequencyBox k then w n * mFourierCoeff g n else 0)
    (hw : ∀ n ∈ frequencyBox k,
      w n * (mixedFractionalMultiplier r n : ℂ) =
        (((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ)) :
    T (fourierBlockLp (ENNReal.ofReal p) k g) = mixedWeightedFourierBlockLp p r k f := by
  apply Torus.eq_of_mFourierCoeff_eq
  intro n
  rw [mixedWeightedFourierBlockLp, Torus.mFourierCoeff_smul, hT n,
    mixedGraph_mFourierCoeff_block]
  by_cases hn : n ∈ frequencyBox k
  · simp only [hn, ↓reduceIte]
    rw [hfg n, ← mul_assoc, hw n hn]
  · simp [hn]

end
end SparseGridCertificate
