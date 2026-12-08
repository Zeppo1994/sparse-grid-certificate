import SparseGridCertificate.SamplingFourierAnalysis
import SparseGridCertificate.SamplingGeometry

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private abbrev PairTorus := CircleTorus × CircleTorus

/-- The constant in the sampling square-function estimate, written in
terms of the upstream almost-diagonal and maximal-function constants. -/
noncomputable def samplingSquareConstant (p r a σ : ℝ) (M : ℕ) : ℝ≥0∞ :=
  (samplingBandConstant M * ENNReal.almostDiagonalConst (r - a) (1 - a)) ^ 2 *
    (periodicPeetreConst (Fin 1) M (a * σ) σ ^ 2) ^ σ⁻¹ *
    ((2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal (p / σ)) (ENNReal.ofReal (2 / σ))) ^ (2 : ℕ)) ^ σ⁻¹

theorem samplingSquare_parameters {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ a σ : ℝ, 0 < a ∧ a < r ∧ 1 < σ ∧ 1 < a * σ ∧ σ < p ∧ σ < 2 := by
  obtain ⟨a, ha, har⟩ := exists_between hr
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans (lt_of_le_of_lt (le_max_right _ _) ha)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hpa : 1 / a < p := by
    apply (div_lt_iff₀ ha₀).mpr
    have hv : (1 : ℝ) / p < a := by
      rw [one_div]
      exact (le_max_left _ _).trans_lt ha
    simpa only [mul_comm] using (div_lt_iff₀ hp₀).mp hv
  have hta : 1 / a < 2 := by
    apply (div_lt_iff₀ ha₀).mpr
    linarith [(le_max_right p⁻¹ (1 / 2 : ℝ)).trans_lt ha]
  obtain ⟨σ, hσ, hσ'⟩ := exists_between
    (lt_min (max_lt hp hpa) (max_lt (by norm_num : (1 : ℝ) < 2) hta))
  have hs : 1 < a * σ := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha₀).mp ((le_max_right _ _).trans_lt hσ)
  exact ⟨a, σ, ha₀, har, (le_max_left _ _).trans_lt hσ, hs,
    hσ'.trans_le (min_le_left _ _), hσ'.trans_le (min_le_right _ _)⟩

theorem ofReal_one_lt {t : ℝ} (ht : 1 < t) : (1 : ℝ≥0∞) < ENNReal.ofReal t := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans ht) |>.mpr ht

/-- The constant in the chosen range is finite and independent of the input. -/
theorem samplingSquareConstant_ne_top {p r a σ : ℝ} {M : ℕ} (hM : 1 < M)
    (har : a < r) (hr : r < 1) (hs : 1 < a * σ) (hσ : 1 < σ) (hσp : σ < p) (hσ₂ : σ < 2) :
    samplingSquareConstant p r a σ M ≠ ∞ := by
  have hσ₀ := zero_lt_one.trans hσ
  have hp : (1 : ℝ≥0∞) < ENNReal.ofReal (p / σ) := ofReal_one_lt ((one_lt_div hσ₀).mpr hσp)
  have hq : (1 : ℝ≥0∞) < ENNReal.ofReal (2 / σ) := ofReal_one_lt ((one_lt_div hσ₀).mpr hσ₂)
  unfold samplingSquareConstant
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
  · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (samplingBandConstant_ne_top hM)
      (ENNReal.almostDiagonalConst_ne_top (sub_pos.mpr har) (by linarith)))
  · exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ₀.le)
      (ENNReal.pow_ne_top (periodicPeetreConst_ne_top (d := Fin 1) M (by simpa using hs) hσ))
  · exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ₀.le)
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (Torus.periodicFSConst_ne_top hp ENNReal.ofReal_ne_top hq)))

set_option maxHeartbeats 1200000 in
/-- Proposition 3's square-function estimate for the actual tensor
sampling pieces and the exact sharp Fourier definition of the input norm. -/
theorem samplingSquare_le_mixedSobolevNorm_of_parameters {p r a σ : ℝ} (M : ℕ)
    (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) (ha : 0 ≤ a) (har : a < r)
    (hσ : 1 < σ) (hs : 1 < a * σ) (hMs : a * σ ≤ M) (hσp : σ < p) (hσ₂ : σ < 2)
    (f : C(X, ℂ)) (hf : InMixedSobolev p r f) :
    trigSquareNorm p r (fun j => tensorSamplingPiece2 (j 0) (j 1) f) ≤
      samplingSquareConstant p r a σ M * mixedSobolevNorm p r f := by
  let E := planarTorusCoordinates
  let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
  let U (j : Fin 2 → ℕ) := tensorSamplingPiece2 (j 0) (j 1) f
  have hMeas (j : Fin 2 → ℕ) : Measurable (U j) := by
    change Measurable (tensorSamplingPiece2 (j 0) (j 1) f)
    rw [← coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2 j f]
    exact measurable_coordinateSamplingPieceList j f
  let G (j : Fin 2 → ℕ) (x : PairTorus) := Rd.mixedWeight r j * ‖fourierBlock j f (E.symm x)‖ₑ
  let H (j : Fin 2 → ℕ) := productMaximalPower σ (G j)
  let S := (samplingBandConstant M * ENNReal.almostDiagonalConst (r - a) (1 - a)) ^ (2 : ℕ)
  let D := (periodicPeetreConst (Fin 1) M (a * σ) σ ^ (2 : ℕ)) ^ σ⁻¹
  let p₀ := ENNReal.ofReal (p / σ)
  let q₀ := ENNReal.ofReal (2 / σ)
  let F := ((2 * Torus.periodicFSConst (Fin 1) p₀ q₀) ^ (2 : ℕ)) ^ σ⁻¹
  let w := ENNReal.ofReal σ
  have hσ₀ := zero_lt_one.trans hσ
  have hp₀ := hσ₀.trans hσp
  have hp₁ : 1 < p₀ := ofReal_one_lt ((one_lt_div hσ₀).mpr hσp)
  have hq₁ : 1 < q₀ := ofReal_one_lt ((one_lt_div hσ₀).mpr hσ₂)
  have hpw : p₀ * w = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp₀.le hσ₀.le), div_mul_cancel₀ _ hσ₀.ne']
  have hqw : q₀ * w = 2 := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) hσ₀.le), div_mul_cancel₀ _ hσ₀.ne', ENNReal.ofReal_ofNat]
  have hF (j : Fin 2 → ℕ) : Measurable (fourierBlock j f) := by
    have hc : Continuous (fourierBlock j f) := by unfold fourierBlock; fun_prop
    exact hc.measurable
  have hG (j : Fin 2 → ℕ) : Measurable (G j) := ((hF j).comp E.symm.measurable).eNorm.const_mul _
  have hH (j : Fin 2 → ℕ) : Measurable (H j) := measurable_productMaximalPower σ (hG j)
  have hPeetre (x : X) :
      ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖U j x‖ₑ) ≤
        (S * D) * ENNReal.lqNorm 2 (fun j => H j (E x)) := by
    let t := E x
    let V (k : Fin 2 → ℕ) := productMaximalPower σ (fun y : PairTorus => ‖fourierBlock k f (E.symm y)‖ₑ) t
    have hu (j : Fin 2 → ℕ) : ‖U j x‖ₑ ≤ samplingBandConstant M ^ 2 * ∑' k,
        (∏ i, samplingBandFactor a (j i) (k i)) * (D * V k) := by
      have h := tensorSamplingPiece2_le_tsum_productPeetre p r hp₀ hr f hf j M ha
        (har.trans hr₁).le t
      change ‖U j (E.symm (E x))‖ₑ ≤ _ at h
      rw [E.symm_apply_apply] at h
      refine h.trans (mul_le_mul_right (tsum_le_tsum fun k => mul_le_mul_right ?_ _) _)
      exact productPeetre_le_productMaximalPower k a σ M hs hσ hMs (fourierBlock k f ∘ E.symm)
        (hasProductBands_fourierBlock k f) t
    refine (sampling_weighted_lqNorm_le har.le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu).trans_eq ?_
    have he (k : Fin 2 → ℕ) : Rd.mixedWeight r k * (D * V k) = D * H k t := by
      rw [mul_left_comm]
      congr 1
      symm
      exact productMaximalPower_const_mul hσ₀ (Rd.mixedWeight_ne_top _ _) _ _
    simp_rw [he]
    rw [ENNReal.lqNorm_const_mul, ← mul_assoc]
  let e : ℕ ≃ (Fin 2 → ℕ) := ((finTwoArrowEquiv ℕ).trans Nat.pairEquiv).symm
  let gn (j : ℕ) : PairTorus → ℝ≥0∞ := G (e j)
  let hn (j : ℕ) : PairTorus → ℝ≥0∞ := H (e j)
  have hgn (j : ℕ) : Measurable (gn j) := hG (e j)
  have hencoded := productMaximalPower_sequence_nat hp₁ ENNReal.ofReal_ne_top hq₁ hσ₀ gn hgn
  change eLpNorm (fun x => ENNReal.lqNorm (q₀ * w) (fun j => hn j x)) (p₀ * w) μ ≤
    F * eLpNorm (fun x => ENNReal.lqNorm (q₀ * w) (fun j => gn j x)) (p₀ * w) μ at hencoded
  rw [hpw, hqw] at hencoded
  have h₁ (x : PairTorus) : ENNReal.lqNorm 2 (fun j => hn j x) = ENNReal.lqNorm 2 (fun j => H j x) :=
    ENNReal.lqNorm_comp_equiv e (fun j => H j x)
  have h₂ (x : PairTorus) : ENNReal.lqNorm 2 (fun j => gn j x) = ENNReal.lqNorm 2 (fun j => G j x) :=
    ENNReal.lqNorm_comp_equiv e (fun j => G j x)
  rw [funext h₁, funext h₂] at hencoded
  have h := hencoded
  have hmp : MeasurePreserving E volume μ := measurePreserving_planarTorusCoordinates
  have hmg : MeasurePreserving E.symm μ volume := hmp.symm
  have hsumQ : Measurable (fun x : PairTorus => ENNReal.lqNorm 2 (fun j => H j x)) :=
    measurable_lqNorm_comp hH 2
  have hsumF : Measurable (fun x : X => ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖fourierBlock j f x‖ₑ)) :=
    measurable_lqNorm_comp (fun j => (hF j).eNorm.const_mul _) 2
  have hmeasU : Measurable (fun x : X => ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖U j x‖ₑ)) :=
    measurable_lqNorm_comp (fun j => (hMeas j).eNorm.const_mul _) 2
  have hmain := eLpNorm_mono_eNorm (μ := (volume : Measure X)) (p := ENNReal.ofReal p)
    (g := fun x : X => (S * D) * ENNReal.lqNorm 2 (fun j => H j (E x)))
    hmeasU.aestronglyMeasurable (fun x => by simpa only [eNorm_eq_self] using hPeetre x)
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp₀),
    show (fun x : X => ENNReal.lqNorm 2 (fun j => H j (E x))) =
      (fun x : PairTorus => ENNReal.lqNorm 2 (fun j => H j x)) ∘ E from rfl,
    eLpNorm_comp_measurePreserving hsumQ.aestronglyMeasurable hmp,
    ← trigSquareNorm_eq_vectorLp p r hp₀ U hMeas] at hmain
  have hnorm : eLpNorm (fun x : PairTorus => ENNReal.lqNorm 2 (fun j => G j x)) (ENNReal.ofReal p) μ =
      mixedSobolevNorm p r f := by
    change eLpNorm ((fun x : X => ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖fourierBlock j f x‖ₑ)) ∘ E.symm) _ _ = _
    rw [eLpNorm_comp_measurePreserving hsumF.aestronglyMeasurable hmg,
      ← trigSquareNorm_eq_vectorLp p r hp₀ _ hF, trigSquareNorm_fourierBlock]
  rw [hnorm] at h
  exact hmain.trans ((mul_le_mul_right h _).trans_eq (by unfold samplingSquareConstant F S D; ring))

/-- The uniform square-function part of Proposition 3 for all admissible
integrability and smoothness parameters. -/
theorem exists_samplingSquare_bound {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : C(X, ℂ), InMixedSobolev p r f →
      trigSquareNorm p r (fun j => tensorSamplingPiece2 (j 0) (j 1) f) ≤
        C * mixedSobolevNorm p r f := by
  obtain ⟨a, σ, ha, har, hσ, hs, hσp, hσ₂⟩ := samplingSquare_parameters hp hr
  obtain ⟨M, hM⟩ := exists_nat_gt (a * σ)
  have hM₁ : 1 < M := by exact_mod_cast hs.trans hM
  exact ⟨samplingSquareConstant p r a σ M, samplingSquareConstant_ne_top hM₁ har hr₁ hs hσ hσp hσ₂,
    samplingSquare_le_mixedSobolevNorm_of_parameters M hr hr₁ ha.le har hσ hs hM.le hσp hσ₂⟩

end SparseGridCertificate
