import SparseGridCertificate.PlanarErrorBounds
import SparseGridCertificate.RecoveryBounds
import SparseGridCertificate.TrigResidualExtension

open MeasureTheory Filter
open scoped ENNReal TorusHaar unitInterval Topology

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private noncomputable abbrev ν : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)

theorem exists_quadrature_exponent {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    ∃ sigma : ℝ, 1 < sigma ∧ sigma < p ∧ sigma < 2 ∧ sigma⁻¹ < r := by
  have hr₀ : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans ((le_max_right _ _).trans_lt hr)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hpr : (1 : ℝ) / p < r := by rw [one_div]; exact (le_max_left _ _).trans_lt hr
  have hₚ : (1 : ℝ) / r < p := (div_lt_iff₀ hr₀).mpr (by
    simpa only [mul_comm] using (div_lt_iff₀ hp₀).mp hpr)
  have h₂ : (1 : ℝ) / r < 2 := (div_lt_iff₀ hr₀).mpr (by linarith [(le_max_right p⁻¹ (1 / 2 : ℝ)).trans_lt hr])
  obtain ⟨sigma, hlow, hhigh⟩ := exists_between
    (lt_min (max_lt hp hₚ) (max_lt (by norm_num : (1 : ℝ) < 2) h₂))
  have hsigma : 1 < sigma := (le_max_left _ _).trans_lt hlow
  have hsigmar : sigma⁻¹ < r := by
    rw [← one_div]
    exact (div_lt_iff₀ (zero_lt_one.trans hsigma)).mpr (by
      simpa only [mul_comm] using (div_lt_iff₀ hr₀).mp ((le_max_right _ _).trans_lt hlow))
  exact ⟨sigma, hsigma, hhigh.trans_le (min_le_left _ _), hhigh.trans_le (min_le_right _ _), hsigmar⟩

private theorem measurable_planarSamplingPartialSum (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) :
    Measurable (planarSamplingPartialSum s f) := by
  have h : planarSamplingPartialSum s f = fun x => ∑ v ∈ s, tensorSamplingPiece2 (v 0) (v 1) f x := by
    funext x
    simp only [planarSamplingPartialSum, Finset.sum_apply]
  rw [h]
  exact Finset.measurable_sum _ fun v _ => measurable_tensorSamplingPiece2 (v 0) (v 1) f

/-- The finite residual estimates pass to the actual Haar recovery algorithm,
whose samples stabilize on sufficiently fine rectangular approximants. -/
theorem exists_planarHaarRecoveryBound_of_pieceEstimate {p r : ℝ}
    (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1)
    (hnet : ∀ sigma : ℝ, 1 < sigma → PlanarHammersleyPieceEstimate sigma) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C correctedSparseGrid2 := by
  have hp₀ := zero_lt_one.trans hp
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp₁⟩
  have hr₂ : (1 / 2 : ℝ) < r := (le_max_right _ _).trans_lt hr
  have hr₀ : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans hr₂
  obtain ⟨sigma, hsigma, hsigmap, hsigma₂, hrsigma⟩ := exists_quadrature_exponent hp hr
  obtain ⟨Cnear, hCnear, hnear⟩ := exists_planarNearResidual_bound hp hr₀
  obtain ⟨Cquad, hCquad, hquad⟩ := exists_planarProjectedQuadratureError_bound hp hr₂ hsigma hsigmap hsigma₂ hrsigma (hnet sigma hsigma)
  obtain ⟨Csq, hCsq, hsq⟩ := exists_samplingSquare_bound hp hr hr₁
  let C := (Cnear + Cquad) * Csq
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hCnear, hCquad⟩) hCsq, ?_⟩
  intro N f hf
  let V (v : Fin 2 → ℕ) := tensorSamplingPiece2 (v 0) (v 1) f
  let B := C * recoveryDecay r N * mixedSobolevNorm p r f
  have hfinite (sources : Finset (Fin 2 → ℕ)) :
      let g := planarSamplingPartialSum sources f
      eLpNorm (g - correctedSparseGrid2 N g) (ENNReal.ofReal p) volume ≤ B := by
    let g := planarSamplingPartialSum sources f
    let s := planarSamplingTailLevels N sources
    let A := planarNearResidual (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top N s f
    let Q := planarProjectedQuadratureError (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top N s f
    have hmeas : Measurable (g - correctedSparseGrid2 N g) :=
      (measurable_planarSamplingPartialSum sources f).sub (measurable_correctedSparseGrid2 N g)
    change eLpNorm (g - correctedSparseGrid2 N g) (ENNReal.ofReal p) volume ≤ B
    rw [← eLpNorm_comp_squareToTorus hmeas.aestronglyMeasurable,
      eLpNorm_congr_ae (planarCorrectionError_ae (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top N sources f)]
    have he := Lp.coeFn_sub A Q
    rw [eLpNorm_congr_ae he]
    calc
      _ ≤ eLpNorm A (ENNReal.ofReal p) ν + eLpNorm Q (ENNReal.ofReal p) ν := eLpNorm_sub_le hp₁
      _ ≤ Cnear * recoveryDecay r N * trigSquareNorm p r V +
          Cquad * recoveryDecay r N * trigSquareNorm p r V :=
        add_le_add (hnear N s (fun v hv => (Finset.mem_filter.mp hv).2) f) (hquad N s f)
      _ = ((Cnear + Cquad) * recoveryDecay r N) * trigSquareNorm p r V := by ring
      _ ≤ _ := (mul_le_mul_right (hsq f hf) _).trans_eq (by unfold B C; ac_rfl)
  let U (m : ℕ) := tensorLeftEndpointInterpolant (fun _ : Fin 2 => m + 1) f
  let F (m : ℕ) := U m - correctedSparseGrid2 N f
  let S (m : ℕ) := Fintype.piFinset (fun i : Fin 2 => Finset.range ((![m + 1, m + 1] : Fin 2 → ℕ) i + 1))
  have hU (m : ℕ) : U m = planarSamplingPartialSum (S m) f := by
    have h := sum_tensorSamplingPieceList_piFinset_eq_tensorInterpolant2 (m + 1) (m + 1) f
    simp only [coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2] at h
    have he : (![m + 1, m + 1] : Fin 2 → ℕ) = fun _ => m + 1 := by funext i; fin_cases i <;> rfl
    rw [he] at h
    exact h.symm
  have hF (m : ℕ) : AEStronglyMeasurable (F m) (volume : Measure X) := by
    change AEStronglyMeasurable (U m - correctedSparseGrid2 N f) _
    rw [hU]
    exact ((measurable_planarSamplingPartialSum (S m) f).sub (measurable_correctedSparseGrid2 N f)).aestronglyMeasurable
  have htend : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun n => F n x) atTop (𝓝 ((⇑f - correctedSparseGrid2 N f) x)) := by
    apply Eventually.of_forall
    intro x
    exact ((tendstoUniformly_tensorLeftEndpointInterpolant_of_continuous f.continuous).tendsto_at x).sub tendsto_const_nhds
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p) hF _
    ((f.continuous.measurable.sub (measurable_correctedSparseGrid2 N f)).aestronglyMeasurable) htend
  have htail : ∀ᶠ m : ℕ in atTop, eLpNorm (F m) (ENNReal.ofReal p) volume ≤ B := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have he := correctedSparseGrid2_tensorInterpolant_same (Nat.le_succ_of_le hm) (⇑f)
    change eLpNorm (U m - correctedSparseGrid2 N f) _ _ ≤ B
    rw [← he]
    change eLpNorm (U m - correctedSparseGrid2 N (U m)) _ _ ≤ B
    rw [hU]
    exact hfinite (S m)
  exact hlim.trans (liminf_le_of_frequently_le' htail.frequently)

/-- In the Hilbert case, the verified trigonometric residual estimate gives
blended recovery for every admissible smoothness once the Haar estimate is supplied. -/
theorem exists_planarBlendedHilbertBound_of_pieceEstimate {r : ℝ} (hr : 1 / 2 < r)
    (hnet : ∀ sigma : ℝ, 1 < sigma → PlanarHammersleyPieceEstimate sigma) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt (d := 2) 2 r C blendedSparseGrid2 := by
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hrr : max (2 : ℝ)⁻¹ (1 / 2) < r := by simpa using hr
  obtain ⟨s, hs, hs₁, hsr⟩ := exists_blend_smoothness h₂ hrr
  have hs₂ : (1 / 2 : ℝ) < s := (le_max_right _ _).trans_lt hs
  obtain ⟨CH, hCH, hH⟩ := exists_planarHaarRecoveryBound_of_pieceEstimate h₂ hs hs₁ hnet
  obtain ⟨L, hL⟩ := exists_nat_gt (r - 1 / 2)
  let CT := trigHilbertResidualConst r s L
  have hCT : CT ≠ ∞ := trigHilbertResidualConst_ne_top hr ((by norm_num : (0 : ℝ) < 1 / 2).trans hs₂) hs₁ L hL
  refine ⟨CH * CT, ENNReal.mul_ne_top hCH hCT, ?_⟩
  exact blendedRecoveryBound_of_residual hCT (fun N f => trigSparseGrid_continuous N f f.continuous) hH
    (trigHilbertResidualBound hr ((by norm_num : (0 : ℝ) < 1 / 2).trans hs₂) hsr.le L)

end SparseGridCertificate
