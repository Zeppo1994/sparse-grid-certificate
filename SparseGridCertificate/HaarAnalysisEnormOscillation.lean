import SparseGridCertificate.HaarAnalysisOscillation

open MeasureTheory
open scoped ENNReal unitInterval
namespace SparseGridCertificate
noncomputable section

/-- The oscillation estimate in extended norms, including an infinite bound. -/
theorem enorm_dyadicAverage_sub_le_localOscillation_of_ae {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    {g : I → 𝕜} (hfg : f =ᵐ[(volume : Measure I)] g)
    (D : I → ℝ≥0∞)
    (hlocal : ∀ x y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) → ‖g y - g x‖ₑ ≤ D x) :
    ∀ᵐ x ∂(volume : Measure I), ‖dyadicAverage j f x - g x‖ₑ ≤ D x := by
  have hg : Integrable g (volume : Measure I) := ((Lp.memLp f).integrable Fact.out).congr hfg
  filter_upwards [dyadicAverage_ae_eq_average_of_ae_eq j f hfg] with x hx
  by_cases hD : D x = ∞
  · simp [hD]
  rw [hx]
  let s := TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x)
  have hs0 : (volume : Measure I) s ≠ 0 := by
    apply TauCeti.unitInterval.volume_dyadicCell_ne_zero
    have h := TauCeti.unitInterval.dyadicAtom_mem_Ico (show 0 < 2 ^ j by positivity) x
    exact lt_of_lt_of_le (by positivity) h.1
  have hs : (volume : Measure I) s ≠ ∞ := measure_ne_top _ _
  have h := norm_setAverage_sub_le_of_oscillation hs0 hs hg.integrableOn x
    (show 0 ≤ (D x).toReal from ENNReal.toReal_nonneg) (by
      intro y hy
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      simpa only [ENNReal.ofReal_toReal hD, ofReal_norm] using
        hlocal x y (dist_le_dyadicAtom_width j x y hy))
  have hh := ENNReal.ofReal_le_ofReal h
  simpa only [ENNReal.ofReal_toReal hD, ofReal_norm] using hh

/-- Extended-norm parent-cell oscillation controls a positive Haar block. -/
theorem enorm_haarBlock_succ_le_localOscillation_of_ae {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    {g : I → 𝕜} (hfg : f =ᵐ[(volume : Measure I)] g) (D : I → ℝ≥0∞)
    (hlocal : ∀ x y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) → ‖g y - g x‖ₑ ≤ D x) :
    ∀ᵐ x ∂(volume : Measure I), ‖haarBlock (j + 1) f x‖ₑ ≤ 2 * D x := by
  have hwidth : 1 / ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    push_cast
    rw [pow_succ]
    apply one_div_le_one_div_of_le hpos
    nlinarith
  have hc := enorm_dyadicAverage_sub_le_localOscillation_of_ae j f hfg D hlocal
  have hf := enorm_dyadicAverage_sub_le_localOscillation_of_ae (j + 1) f hfg D
    (fun x y hy => hlocal x y (hy.trans hwidth))
  filter_upwards [hc, hf, Lp.coeFn_sub (dyadicAverage (j + 1) f) (dyadicAverage j f)]
    with x hc hf hs
  change (dyadicAverage (j + 1) f - dyadicAverage j f) x = _ at hs
  change ‖(dyadicAverage (j + 1) f - dyadicAverage j f) x‖ₑ ≤ _
  rw [hs, Pi.sub_apply]
  have ht : ‖dyadicAverage (j + 1) f x - dyadicAverage j f x‖ₑ ≤
      ‖dyadicAverage (j + 1) f x - g x‖ₑ + ‖g x - dyadicAverage j f x‖ₑ := by
    simpa only [edist_eq_enorm_sub] using edist_triangle (dyadicAverage (j + 1) f x) (g x) (dyadicAverage j f x)
  have hc' : ‖g x - dyadicAverage j f x‖ₑ ≤ D x := by simpa only [enorm_sub_rev] using hc
  exact ht.trans (by simpa only [two_mul] using add_le_add hf hc')

end
end SparseGridCertificate
