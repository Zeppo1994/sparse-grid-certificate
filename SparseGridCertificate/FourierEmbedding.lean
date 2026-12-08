import SparseGridCertificate.FourierParseval
import FunctionSpaces.Analysis.Lp.Interpolation
import Mathlib.Algebra.Order.Chebyshev
import FunctionSpaces.Rd.MixedSmoothness.MixedSequences

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private theorem finiteFourier_norm_le {d : ℕ} (F : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    ‖∑ n ∈ F, c n * mFourier n x‖ ≤ ∑ n ∈ F, ‖c n‖ := by
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro n _
  simp only [norm_mul, mFourier, ContinuousMap.coe_mk, norm_prod, AddCircle.fourier_apply,
    Circle.norm_coe, Finset.prod_const_one, mul_one]

/-- A direct Nikolskii estimate for the sum of absolute coefficients of an
arbitrary finite torus polynomial. Its constant depends on the number of
frequencies, which preserves the rectangular dyadic scales. -/
theorem sum_norm_coeff_le_card_rpow_mul_eLpNorm {d : ℕ} (F : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) {p : ℝ} (hp : 0 < p) :
    let T (x : UnitAddTorus (Fin d)) := ∑ n ∈ F, c n * mFourier n x
    (∑ n ∈ F, ‖c n‖) ≤ (F.card : ℝ) ^ max p⁻¹ (1 / 2) *
      (eLpNorm T (ENNReal.ofReal p) volume).toReal := by
  let T (x : UnitAddTorus (Fin d)) := ∑ n ∈ F, c n * mFourier n x
  let U := ∑ n ∈ F, ‖c n‖
  let D := (F.card : ℝ)
  let L := (eLpNorm T (ENNReal.ofReal p) volume).toReal
  let X := (eLpNorm T 2 volume).toReal
  have hT : Continuous T :=
    continuous_finsetSum _ (fun n _ => continuous_const.mul (mFourier n).continuous)
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hparse : X ^ 2 = ∑ n ∈ F, ‖c n‖ ^ 2 := by
    unfold X
    rw [eLpNorm_two_eq_ofReal_sq hT.aestronglyMeasurable, torus_finset_parseval,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hbase : U ≤ D ^ (1 / 2 : ℝ) * X := by
    rw [← Real.sqrt_eq_rpow]
    have h := sq_sum_le_card_mul_sum_sq (s := F) (f := fun n => ‖c n‖)
    change U ^ 2 ≤ D * _ at h
    rw [← hparse] at h
    have hh : (Real.sqrt D * X) ^ 2 = D * X ^ 2 := by rw [mul_pow, Real.sq_sqrt hD]
    exact (le_of_sq_le_sq (h.trans_eq hh.symm) (by positivity))
  change U ≤ D ^ max p⁻¹ (1 / 2) * L
  by_cases hp2 : 2 ≤ p
  · have hLp : X ≤ L := by
      have hh : eLpNorm T 2 volume ≤ eLpNorm T (ENNReal.ofReal p) volume :=
        eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp2)
      exact ENNReal.toReal_mono
        (hT.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top hh
    have hmax : max p⁻¹ (1 / 2) = 1 / 2 := by
      rw [max_eq_right]
      simpa only [one_div] using (inv_le_inv₀ hp (by norm_num : (0 : ℝ) < 2)).mpr hp2
    rw [hmax]
    exact hbase.trans (mul_le_mul_of_nonneg_left hLp (by positivity))
  · have hlo : p ≤ 2 := le_of_not_ge hp2
    have hmax : max p⁻¹ (1 / 2) = p⁻¹ := by
      rw [max_eq_left]
      simpa only [one_div] using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hp).mpr hlo
    rw [hmax]
    by_cases hz : U = 0
    · rw [hz]
      exact mul_nonneg (Real.rpow_nonneg hD _) ENNReal.toReal_nonneg
    have hU' : 0 < U := lt_of_le_of_ne hU (Ne.symm hz)
    have hX : X ≤ U ^ (1 - p / 2) * L ^ (p / 2) := by
      have h := toReal_eLpNorm_le_rpow_mul (μ := volume) hT.aestronglyMeasurable hU
        (Filter.Eventually.of_forall (finiteFourier_norm_le F c))
        (ENNReal.ofReal_pos.mpr hp).ne'
        (show ENNReal.ofReal p ≤ 2 from by simpa using ENNReal.ofReal_le_ofReal hlo)
        (by simp : (2 : ℝ≥0∞) ≠ ∞)
      simpa only [X, L, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofNat] using h
    have hchain := hbase.trans (mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hD _))
    have hh : U ^ (p / 2) ≤ D ^ (1 / 2 : ℝ) * L ^ (p / 2) := by
      apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hU' (1 - p / 2))
      rw [← Real.rpow_add hU', sub_add_cancel, Real.rpow_one]
      calc
        _ ≤ _ := hchain
        _ = _ := by ring
    have ht := Real.rpow_le_rpow (Real.rpow_nonneg hU _) hh (show 0 ≤ 2 / p by positivity)
    rw [← Real.rpow_mul hU, Real.mul_rpow (Real.rpow_nonneg hD _) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← Real.rpow_mul hD, ← Real.rpow_mul ENNReal.toReal_nonneg] at ht
    have ht1 : p / 2 * (2 / p) = 1 := by field_simp
    have ht2 : 1 / 2 * (2 / p) = p⁻¹ := by field_simp
    rw [ht1, ht2, Real.rpow_one, Real.rpow_one] at ht
    exact ht

/-- The weighted (L^p) norm of any single sharp block is bounded by the
full mixed Sobolev norm. -/
theorem weighted_fourierBlock_norm_le {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (k : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    ENNReal.ofReal ((2 : ℝ) ^ (r * (∑ i, k i : ℕ))) *
      eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume ≤ mixedSobolevNorm p r f := by
  let w := (2 : ℝ) ^ (r * (∑ i, k i : ℕ))
  let T (x : UnitAddTorus (Fin d)) := w • fourierBlock k f x
  have hw : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  have hT : Continuous T := by
    unfold T fourierBlock
    exact (continuous_const (y := w)).smul (continuous_finsetSum (frequencyBox k) (fun n _ =>
      continuous_const.mul (mFourier n).continuous))
  have he : eLpNorm T (ENNReal.ofReal p) volume =
      ENNReal.ofReal w * eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume := by
    change eLpNorm (w • fourierBlock k f) (ENNReal.ofReal p) volume = _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hw.le]
  change ENNReal.ofReal w * _ ≤ _
  rw [← he, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hT.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div]
  unfold mixedSobolevNorm
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono
  intro x
  have hterm : ‖T x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ i, k i : ℕ)) * ‖fourierBlock k f x‖ ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    rw [show ‖T x‖ = w * ‖fourierBlock k f x‖ by
      exact (norm_smul _ _).trans (by rw [Real.norm_eq_abs, abs_of_nonneg hw.le]), mul_pow]
    unfold w
    rw [pow_two, ← Real.rpow_add (by norm_num)]
    congr 2
    ring
  have hle := le_tsum (f := fun j : Fin d → ℕ =>
    ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ i, j i : ℕ)) * ‖fourierBlock j f x‖ ^ 2)) k
  rw [← hterm] at hle
  have hle' := ENNReal.rpow_le_rpow hle (show 0 ≤ p / 2 by positivity)
  rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] at hle'

/-- The Fourier coefficients are absolutely summable in the
smoothness range used by the paper, so the Fourier series of the
continuous representative converges in the uniform norm. -/
theorem summable_mFourierCoeff_of_mixedSobolevNorm_lt_top {d : ℕ} (p r : ℝ)
    (hp : 0 < p) (hr : max p⁻¹ (1 / 2) < r)
    (f : UnitAddTorus (Fin d) → ℂ) (hfinite : mixedSobolevNorm p r f < ∞) :
    Summable (mFourierCoeff f) := by
  let a := max p⁻¹ (1 / 2)
  let W := (mixedSobolevNorm p r f).toReal
  let q := (2 : ℝ≥0∞) ^ (a - r)
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hr)
  have hbound (k : Fin d → ℕ) :
      (∑ n ∈ frequencyBox k, ‖mFourierCoeff f n‖ₑ) ≤
        q ^ (∑ i, k i) * ENNReal.ofReal W := by
    let j := ∑ i, k i
    have hW := ENNReal.toReal_mono hfinite.ne (weighted_fourierBlock_norm_le p r hp k f)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hW
    change (2 : ℝ) ^ (r * (j : ℝ)) * (eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume).toReal ≤ W at hW
    have hw : 0 < (2 : ℝ) ^ (r * (j : ℝ)) := by positivity
    have hc := sum_norm_coeff_le_card_rpow_mul_eLpNorm (frequencyBox k) (mFourierCoeff f) hp
    change ∑ n ∈ frequencyBox k, ‖mFourierCoeff f n‖ ≤
      ((frequencyBox k).card : ℝ) ^ a * (eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume).toReal at hc
    have hpow : ((frequencyBox k).card : ℝ) ^ a = (2 : ℝ) ^ (a * (j : ℝ)) := by
      rw [frequencyBox_card]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm]
    have hcalc :
        (2 : ℝ) ^ (a * (j : ℝ)) * (W / (2 : ℝ) ^ (r * (j : ℝ))) =
          (2 : ℝ) ^ ((a - r) * (j : ℝ)) * W := by
      calc
        _ = (2 ^ (a * (j : ℝ)) / 2 ^ (r * (j : ℝ))) * W := by ring
        _ = _ := by rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), sub_mul]
    have hdiv : (eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume).toReal ≤
        W / (2 : ℝ) ^ (r * (j : ℝ)) := (le_div_iff₀ hw).mpr (by rwa [mul_comm])
    have hb := hc.trans (mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [hpow, hcalc] at hb
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat]
    unfold q
    rw [ENNReal.rpow_mul, ENNReal.rpow_natCast]
  apply Summable.of_eNorm
  rw [← tsum_frequencyBox]
  have hgeom : (∑' k : Fin d → ℕ, q ^ (∑ i, k i)) ≠ ∞ := by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    refine ne_top_of_le_ne_top ?_ (Rd.tsum_prod_le_prod_tsum (fun _ i => q ^ i))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.tsum_geometric]
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne')
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top hgeom ENNReal.ofReal_ne_top

/-- Uniform convergence of the Fourier series in the actual mixed Sobolev
class of continuous inputs. -/
theorem hasSum_fourier_of_inMixedSobolev {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (hr : max p⁻¹ (1 / 2) < r) (f : C(UnitAddTorus (Fin d), ℂ))
    (hf : InMixedSobolev p r f) :
    HasSum (fun n => mFourierCoeff f n • mFourier n) f :=
  hasSum_mFourier_series_of_summable (summable_mFourierCoeff_of_mixedSobolevNorm_lt_top p r hp hr f hf.2)

end SparseGridCertificate
