import SparseGridCertificate.SamplingLowerBound

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

theorem tsum_frequencyBox {d : ℕ} (a : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' k : Fin d → ℕ, ∑ n ∈ frequencyBox k, a n) = ∑' n, a n := by
  calc
    _ = ∑' q : Σ k : Fin d → ℕ, frequencyBox k, a q.2.val := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun k => ?_
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort (frequencyBox k) a).symm
    _ = _ := (frequencyBoxEquiv d).tsum_eq a

private theorem torus_series_parseval {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) =
      ∑' n : Fin d → ℤ, ENNReal.ofReal (‖mFourierCoeff f n‖ ^ 2) := by
  have hs := hasSum_sq_mFourierCoeff f
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_norm_pow' (p := 2)) (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← hs.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable

set_option maxHeartbeats 600000 in
/-- Parseval for a finite sum of distinct torus Fourier modes. -/
theorem torus_finset_parseval {d : ℕ} (F : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal (‖∑ n ∈ F, c n * mFourier n x‖ ^ 2)) =
      ∑ n ∈ F, ENNReal.ofReal (‖c n‖ ^ 2) := by
  let U := synthesizeFourier F (fun n => c n.val)
  let G : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := U.toLp 2 volume ℂ
  have hU (x : UnitAddTorus (Fin d)) : U x = ∑ n ∈ F, c n * mFourier n x := by
    rw [synthesizeFourier_apply]
    exact Finset.sum_coe_sort F (fun n => c n * mFourier n x)
  have hG : (G : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      (fun x => ∑ n ∈ F, c n * mFourier n x) :=
    (U.coeFn_toAEEqFun _).trans (Filter.Eventually.of_forall hU)
  have he (n : Fin d → ℤ) : mFourierCoeff G n = if n ∈ F then c n else 0 := by
    change mFourierCoeff (U.toLp 2 volume ℂ) n = _
    rw [mFourierCoeff_toLp, mFourierCoeff_synthesizeFourier]
    by_cases hn : n ∈ F <;> simp [hn]
  have hl :
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal (‖∑ n ∈ F, c n * mFourier n x‖ ^ 2)) =
        ∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal (‖G x‖ ^ 2) := by
    refine lintegral_congr_ae ?_
    exact hG.symm.fun_comp (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2))
  have hs : (∑' n : Fin d → ℤ, ENNReal.ofReal (‖mFourierCoeff G n‖ ^ 2)) =
      ∑ n ∈ F, ENNReal.ofReal (‖c n‖ ^ 2) := by
    rw [tsum_eq_sum (s := F)]
    · exact Finset.sum_congr rfl fun n hn => by rw [he, ite_eq_left hn]
    · intro n hn
      simp only [he, ite_eq_right hn, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
  exact hl.trans ((torus_series_parseval G).trans hs)

private theorem torus_block_parseval {d : ℕ}
    (f : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℕ) :
    (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal (‖fourierBlock k f x‖ ^ 2)) =
      ∑ n ∈ frequencyBox k, ENNReal.ofReal (‖mFourierCoeff f n‖ ^ 2) :=
  torus_finset_parseval (frequencyBox k) (fun n => mFourierCoeff f n)

private theorem torus_block_energy {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (∫⁻ x : UnitAddTorus (Fin d), ∑' k : Fin d → ℕ,
      ENNReal.ofReal (‖fourierBlock k f x‖ ^ 2)) =
        ∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal (‖f x‖ ^ 2) := by
  have hm (k : Fin d → ℕ) : Measurable (fun x => ENNReal.ofReal (‖fourierBlock k f x‖ ^ 2)) := by
    have hc : Continuous (fourierBlock k f) := by unfold fourierBlock; fun_prop
    exact (hc.norm.pow 2).measurable.ennreal_ofReal
  rw [lintegral_tsum (fun k => (hm k).aemeasurable), torus_series_parseval f]
  have hb (k : Fin d → ℕ) :
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal (‖fourierBlock k f x‖ ^ 2)) =
        ∑ n ∈ frequencyBox k, ENNReal.ofReal (‖mFourierCoeff f n‖ ^ 2) :=
    torus_block_parseval (⇑f) k
  exact (tsum_congr hb).trans (tsum_frequencyBox (fun n => ENNReal.ofReal (‖mFourierCoeff f n‖ ^ 2)))

theorem eLpNorm_two_eq_ofReal_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ^ ((2 : ℝ)⁻¹) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- At zero smoothness on (L^2), the manuscript’s norm is exactly the
Haar-probability (L^2) seminorm, by regrouping Parseval's identity. -/
theorem mixedSobolevNorm_two_zero {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    mixedSobolevNorm 2 0 f = eLpNorm f 2 volume := by
  rw [eLpNorm_two_eq_ofReal_sq (Lp.aestronglyMeasurable f)]
  simp only [mixedSobolevNorm, mul_zero, zero_mul, Real.rpow_zero, one_mul,
    show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.rpow_one]
  rw [torus_block_energy f]

/-- The norm depends only on the almost-everywhere class of the function. -/
theorem mixedSobolevNorm_congr_ae {d : ℕ} {p r : ℝ}
    {f g : UnitAddTorus (Fin d) → ℂ} (h : f =ᵐ[volume] g) :
    mixedSobolevNorm p r f = mixedSobolevNorm p r g := by
  have hc (n : Fin d → ℤ) : mFourierCoeff f n = mFourierCoeff g n := by
    exact integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl h)
  simp only [mixedSobolevNorm, fourierBlock, hc]

theorem mixedSobolevNorm_two_zero_continuous {d : ℕ}
    (f : C(UnitAddTorus (Fin d), ℂ)) :
    mixedSobolevNorm 2 0 f = eLpNorm f 2 volume := by
  let F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := f.toLp 2 volume ℂ
  have h : (F : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f := f.coeFn_toAEEqFun _
  rw [← mixedSobolevNorm_congr_ae h, mixedSobolevNorm_two_zero F, eLpNorm_congr_ae h]

end SparseGridCertificate
