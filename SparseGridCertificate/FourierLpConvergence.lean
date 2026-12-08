import SparseGridCertificate.FourierEmbedding
import FunctionSpaces.Rd.MixedSmoothness.MixedSequences
import SparseGridCertificate.SamplingLowerBound
import FunctionSpaces.Torus.LpFourierCoefficients

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar Topology Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

theorem continuous_fourierBlock {d : ℕ} (k : Fin d → ℕ) (f : X d → ℂ) :
    Continuous (fourierBlock k f) := by
  unfold fourierBlock
  fun_prop

/-- The actual sharp Fourier block as an Lp class. -/
noncomputable def fourierBlockLp {d : ℕ} (p : ℝ≥0∞) (k : Fin d → ℕ) (f : X d → ℂ) :
    Lp ℂ p (volume : Measure (X d)) :=
  ((continuous_fourierBlock k f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp _

theorem fourierBlockLp_ae {d : ℕ} (p : ℝ≥0∞) (k : Fin d → ℕ) (f : X d → ℂ) :
    fourierBlockLp p k f =ᵐ[(volume : Measure (X d))] fourierBlock k f :=
  MemLp.coeFn_toLp _

theorem mFourierCoeff_fourierBlockLp {d : ℕ} (p : ℝ≥0∞) (k : Fin d → ℕ)
    (f : X d → ℂ) (n : Fin d → ℤ) :
    mFourierCoeff (fourierBlockLp p k f) n = if n ∈ frequencyBox k then mFourierCoeff f n else 0 := by
  rw [Torus.mFourierCoeff_congr_ae (fourierBlockLp_ae p k f) n]
  have he : fourierBlock k f = synthesizeFourier (frequencyBox k) (fun m => mFourierCoeff f m.val) := by
    funext x
    rw [synthesizeFourier_apply, fourierBlock, ← Finset.sum_coe_sort (frequencyBox k)]
  rw [he, mFourierCoeff_synthesizeFourier]
  split_ifs <;> rfl

set_option maxHeartbeats 600000 in
/-- At every positive mixed smoothness the sharp Fourier series is
absolutely summable in Lp. Fourier uniqueness identifies its limit. -/
theorem hasSum_fourierBlockLp {d : ℕ} {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 0 < p) (hr : 0 < r) (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d)))
    (hf : mixedSobolevNorm p r f ≠ ∞) :
    HasSum (fun k : Fin d → ℕ => fourierBlockLp (ENNReal.ofReal p) k f) f := by
  letI : Fact (ENNReal.ofReal p ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  let B (k : Fin d → ℕ) := fourierBlockLp (ENNReal.ofReal p) k f
  let A := mixedSobolevNorm p r f
  let q := (2 : ℝ≥0∞) ^ (-r)
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr)
  have hgeom : (∑' v : Fin d → ℕ, q ^ (∑ i, v i)) ≠ ∞ := by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    refine ne_top_of_le_ne_top ?_ (Rd.tsum_prod_le_prod_tsum (fun _ n => q ^ n))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.tsum_geometric]
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne')
  have hbound (k : Fin d → ℕ) : ‖B k‖ₑ ≤ q ^ (∑ i, k i) * A := by
    have hw : q ^ (∑ i, k i) * ENNReal.ofReal ((2 : ℝ) ^ (r * (∑ i, k i : ℕ))) = 1 := by
      unfold q
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_add]
      · rw [show -r * (∑ i, k i : ℕ) + r * (∑ i, k i : ℕ) = 0 by ring, ENNReal.rpow_zero]
      · norm_num
      · norm_num
    have hb := mul_le_mul' (show q ^ (∑ i, k i) ≤ q ^ (∑ i, k i) from le_rfl)
      (weighted_fourierBlock_norm_le p r hp k f)
    rw [← mul_assoc, hw, one_mul] at hb
    change ‖fourierBlockLp (ENNReal.ofReal p) k f‖ₑ ≤ _
    unfold fourierBlockLp
    rwa [Lp.eNorm_toLp]
  have hsum : (∑' k, ‖B k‖ₑ) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hgeom hf
  have hs : Summable B := by
    apply Summable.of_norm
    simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hsum
  have he : (∑' k, B k) = f := by
    apply Torus.eq_of_mFourierCoeff_eq
    intro n
    change Torus.coeffCLM (ENNReal.ofReal p) n (∑' k, B k) = Torus.coeffCLM (ENNReal.ofReal p) n f
    rw [ContinuousLinearMap.map_tsum _ hs]
    simp only [Torus.coeffCLM_apply, B, mFourierCoeff_fourierBlockLp]
    let k := ((frequencyBoxEquiv d).symm n).1
    have hn : n ∈ frequencyBox k := by
      have hh : ((frequencyBoxEquiv d).symm n).2.val = n := (frequencyBoxEquiv d).apply_symm_apply n
      exact (congrArg (fun z => z ∈ frequencyBox k) hh).mp ((frequencyBoxEquiv d).symm n).2.2
    rw [tsum_eq_single k (fun j hj => ite_eq_right (fun hjn =>
      (Finset.disjoint_left.mp (frequencyBox_disjoint hj)) hjn hn)), ite_eq_left hn]
  simpa only [he] using (hs.hasSum : HasSum B (∑' k, B k))

end SparseGridCertificate
