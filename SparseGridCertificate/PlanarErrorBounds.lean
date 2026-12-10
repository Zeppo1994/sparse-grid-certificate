import SparseGridCertificate.PlanarResidualIdentity
import SparseGridCertificate.PlanarQuadratureSummation
import SparseGridCertificate.HaarAnalysisOverlapFinset
import SparseGridCertificate.HaarAnalysisNearComplete
import SparseGridCertificate.RecoveryBounds

open MeasureTheory
open scoped ENNReal TorusHaar unitInterval Classical

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private noncomputable abbrev ν : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)

/-- The uniform overlap of the two kinds of planar Whitney intervals. -/
noncomputable def planarOverlapBound (r : ℝ) : ℝ :=
  48 * ∑' j : ℕ, (2 : ℝ) ^ (-r * (overResolution j : ℝ) + (j : ℝ) / 2)

theorem planarOverlapBound_nonneg (r : ℝ) : 0 ≤ planarOverlapBound r := by
  unfold planarOverlapBound
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

/-- Lemma 18 on the actual finite near residual of the implementation. -/
theorem exists_planarNearResidual_bound {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ) (s : Finset (Fin 2 → ℕ)),
      (∀ v ∈ s, N < ∑ i, v i) → ∀ f : X → ℂ,
      eLpNorm (planarNearResidual (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top N s f) (ENNReal.ofReal p) ν ≤
        C * recoveryDecay r N * trigSquareNorm p r (fun v => tensorSamplingPiece2 (v 0) (v 1) f) := by
  obtain ⟨C, hC, hnear⟩ := exists_nearSamplingFamily_trigSquare_bound_complete hp hr
  refine ⟨C, hC, ?_⟩
  intro N s hs f
  let e : Fin s.card ≃ {v // v ∈ s} := s.equivFin.symm
  let v (i : Fin s.card) := (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hN (i : Fin s.card) : N ≤ ∑ j, v i j := (hs _ (e i).property).le
  let U (i : Fin s.card) := nearHaarLevels N (v i)
  have hOrd (i : Fin s.card) (u : ℕ × ℕ) (hu : u ∈ U i) : ∀ a, haarIndexToLevel u a ≤ v i a :=
    (mem_nearHaarLevels.mp hu).1
  have hNo (i : Fin s.card) (u : ℕ × ℕ) (hu : u ∈ U i) : ¬ IsFarPair N (haarIndexToLevel u) (v i) :=
    (mem_nearHaarLevels.mp hu).2
  have h := hnear N s.card v hv hN U hOrd hNo f
  have hPiece (i : Fin s.card) :
      torusToSquareLp (nearSamplingLp f (v i) (memLp_tensorSamplingPiece2 (v i 0) (v i 1) f (ENNReal.ofReal p))) =
        tensorSamplingPieceOnSquare (ENNReal.ofReal p) (v i) f := by
    apply Lp.ext
    have he := Lp.coeFn_compMeasurePreserving
      (nearSamplingLp f (v i) (memLp_tensorSamplingPiece2 (v i 0) (v i 1) f (ENNReal.ofReal p)))
      measurePreserving_squareToTorus
    have h₀ : nearSamplingLp f (v i) (memLp_tensorSamplingPiece2 (v i 0) (v i 1) f (ENNReal.ofReal p)) =ᵐ[volume]
        tensorSamplingPiece2 (v i 0) (v i 1) f := MemLp.coeFn_toLp _
    have he' := measurePreserving_squareToTorus.quasiMeasurePreserving.ae_eq_comp h₀
    exact (he.trans he').trans (tensorSamplingPieceOnSquare_ae_eq _ _ _).symm
  simp only [hPiece] at h
  let F (z : Fin 2 → ℕ) : Lp ℂ (ENNReal.ofReal p) ν :=
    ∑ u ∈ nearHaarLevels N z, tensorHaarBlock ENNReal.ofReal_ne_top u.2 u.1
      (tensorSamplingPieceOnSquare (ENNReal.ofReal p) z f)
  have he : (∑ i : Fin s.card, F (v i)) = ∑ z ∈ s, F z := by
    calc
      _ = ∑ z : {z // z ∈ s}, F z.val := e.sum_comp (fun j => F j.val)
      _ = _ := by simpa using Finset.sum_attach s F
  change eLpNorm (⇑(∑ i : Fin s.card, F (v i))) _ _ ≤ _ at h
  rw [he] at h
  exact h

private theorem hammersleyErrorFunction_measurable (N : ℕ) (b : WhitneyBlock 2) (f : X → ℂ) :
    Measurable (hammersleyErrorFunction N b f) := measurable_dyadicTableFunction _

private theorem ofReal_sqrt_majorants_le_lq (r sigma : ℝ) (hsigma : 0 < sigma) (f : X → ℂ)
    (s : Finset (Fin 2 → ℕ)) (x : X) :
    ENNReal.ofReal (Real.sqrt (∑ v ∈ s, ((samplingStrongMajorant r sigma f v x).toReal) ^ 2)) ≤
      ENNReal.lqNorm 2 (fun v => samplingStrongMajorant r sigma f v x) := by
  let B (v : Fin 2 → ℕ) := samplingStrongMajorant r sigma f v x
  let S := ∑ v ∈ s, (B v).toReal ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ENNReal.ofReal (Real.sqrt S) ≤ ENNReal.lqNorm 2 B
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hS (by norm_num),
    ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  unfold S
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact (Finset.sum_congr rfl fun v _ => by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (samplingStrongMajorant_ne_top r sigma hsigma f v x)]).le.trans
    (ENNReal.sum_le_tsum s)

private theorem planar_quadrature_sqrt_pointwise {r sigma : ℝ} (hr : 1 / 2 < r) (hsigma : 0 < sigma) (hrsigma : sigma⁻¹ < r)
    (hnet : PlanarHammersleyPieceEstimate sigma) (N : ℕ) (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) (x : X) :
    ENNReal.ofReal (Real.sqrt (∑ b ∈ whitneyBlocks 2 N,
      ‖hammersleyErrorFunction N b (filteredSamplingSum N b s f) x‖ ^ 2 / planarBlockWeight r b)) ≤
      ENNReal.ofReal (Real.sqrt (planarQuadratureSquareConstant r sigma * planarOverlapBound r)) *
        recoveryDecay r N * ENNReal.lqNorm 2 (fun v => samplingStrongMajorant r sigma f v x) := by
  let K := planarQuadratureSquareConstant r sigma
  let R := planarOverlapBound r
  let d := (2 : ℝ) ^ (-r * (N : ℝ))
  let B (v : Fin 2 → ℕ) := samplingStrongMajorant r sigma f v x
  let e (b : WhitneyBlock 2) := hammersleyErrorFunction N b (filteredSamplingSum N b s f) x
  have hK : 0 ≤ K := planarQuadratureSquareConstant_nonneg hrsigma
  have hR : 0 ≤ R := planarOverlapBound_nonneg r
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : (∑ b ∈ whitneyBlocks 2 N, ‖e b‖ ^ 2 / planarBlockWeight r b) ≤
      K * (2 : ℝ) ^ (-2 * r * N) * R * ∑ v ∈ s, (B v).toReal ^ 2 :=
    planar_quadrature_weighted_sum_le hr (mul_nonneg hK (by positivity)) s (fun v => (B v).toReal) e
      (fun b hb => planar_block_filtered_error_sq_le hsigma hrsigma hnet N b (mem_whitneyBlocks.mp hb) s f x)
  have hd2 : (2 : ℝ) ^ (-2 * r * (N : ℝ)) = d ^ 2 := by
    unfold d
    rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hd2, show K * d ^ 2 * R * (∑ v ∈ s, (B v).toReal ^ 2) =
    (K * R) * (d ^ 2 * ∑ v ∈ s, (B v).toReal ^ 2) by ring] at he
  have h := ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt he)
  rw [Real.sqrt_mul (mul_nonneg hK hR), Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd,
    ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
  exact h.trans (mul_le_mul_right (ofReal_sqrt_majorants_le_lq r sigma hsigma f s x) _)

/-- The projected finite quadrature error, in the same Lp space as the
near residual, with a scale-independent constant. -/
theorem exists_planarProjectedQuadratureError_bound {p r sigma : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : 1 / 2 < r) (hsigma : 1 < sigma) (hsigmap : sigma < p) (hsigma₂ : sigma < 2) (hrsigma : sigma⁻¹ < r)
    (hnet : PlanarHammersleyPieceEstimate sigma) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ) (s : Finset (Fin 2 → ℕ)) (f : X → ℂ),
      eLpNorm (planarProjectedQuadratureError (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top N s f) (ENNReal.ofReal p) ν ≤
        C * recoveryDecay r N * trigSquareNorm p r (fun v => tensorSamplingPiece2 (v 0) (v 1) f) := by
  let t := ENNReal.ofReal p
  let R := planarOverlapBound r
  let K := planarQuadratureSquareConstant r sigma
  let C₀ := ENNReal.ofReal (Real.sqrt (K * R))
  let C₁ := ((2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal (p / sigma)) (ENNReal.ofReal (2 / sigma))) ^ (2 : ℕ)) ^ sigma⁻¹
  have hsigma₀ := zero_lt_one.trans hsigma
  have ht : 1 < t := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp) |>.mpr hp
  obtain ⟨C, hC, hbound⟩ := exists_torusHaarFamily_finset_overlap_constant (𝕜 := ℂ) ht ENNReal.ofReal_ne_top
  let C₂ := C * ENNReal.ofReal (Real.sqrt R) * C₀ * C₁
  have hC₁ : C₁ ≠ ∞ := by
    have hlt {x : ℝ} (hh : sigma < x) : (1 : ℝ≥0∞) < ENNReal.ofReal (x / sigma) := by
      have hx := (one_lt_div hsigma₀).mpr hh
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hx) |>.mpr hx
    exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hsigma₀.le) (ENNReal.pow_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (Torus.periodicFSConst_ne_top (hlt hsigmap) ENNReal.ofReal_ne_top (hlt hsigma₂))))
  refine ⟨C₂, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top) hC₁, ?_⟩
  intro N s f
  let W := whitneyBlocks 2 N
  let w := planarBlockWeight r
  let G (b : WhitneyBlock 2) := hammersleyErrorFunction N b (filteredSamplingSum N b s f)
  let F (b : WhitneyBlock 2) := dyadicTableLp (hammersleyErrorTable N b (filteredSamplingSum N b s f)) t
  have hw (b : WhitneyBlock 2) (_ : b ∈ W) : 0 < w b := by unfold w planarBlockWeight; positivity
  have hO (u : ℕ × ℕ) : (∑ b ∈ W.filter (fun b => u ∈ b.haarLevelBox N), w b) ≤ R := by
    let k : Fin 2 → ℕ := ![u.2, u.1]
    apply planar_block_weight_overlap (Finset.filter_subset _ _) hr k .haar
    intro b hb
    have h := (Finset.mem_filter.mp hb).2
    exact WhitneyBlock.haarBoxInterval_matchesLevel ((WhitneyBlock.mem_haarLevelBox_iff k).mp h)
  have h := hbound W (fun b => b.haarLevelBox N) w hw F R (planarOverlapBound_nonneg r) hO
  have hFG : ∀ᵐ x ∂(volume : Measure X), ∀ b ∈ W, F b x = G b x :=
    (Filter.eventually_all_finset W).mpr (fun b _ => dyadicTableLp_ae_eq _ t)
  have he : (fun x => Real.sqrt (∑ b ∈ W, ‖F b x‖ ^ 2 / w b)) =ᵐ[volume]
      (fun x => Real.sqrt (∑ b ∈ W, ‖G b x‖ ^ 2 / w b)) := by
    filter_upwards [hFG] with x hx
    congr 1
    exact Finset.sum_congr rfl fun b hb => by rw [hx b hb]
  rw [eLpNorm_congr_ae he] at h
  have hmeas : Measurable (fun x => Real.sqrt (∑ b ∈ W, ‖G b x‖ ^ 2 / w b)) := by
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_sum _ fun b _ => ((hammersleyErrorFunction_measurable N b _).norm.pow_const _).div_const _
  have hP (x : X) : ‖Real.sqrt (∑ b ∈ W, ‖G b x‖ ^ 2 / w b)‖ₑ ≤
      ‖(C₀ * recoveryDecay r N) * ENNReal.lqNorm 2 (fun v => samplingStrongMajorant r sigma f v x)‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self]
    exact planar_quadrature_sqrt_pointwise hr hsigma₀ hrsigma hnet N s f x
  have hD := eLpNorm_mono_eNorm (p := t) (μ := (volume : Measure X)) hmeas.aestronglyMeasurable hP
  rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans ht)] at hD
  have hF := samplingStrongMajorant_vector_bound (r := r) hsigma₀ hsigmap hsigma₂ f
  change eLpNorm (planarProjectedQuadratureError (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top N s f) t ν ≤ _
  refine h.trans ((mul_le_mul_right (hD.trans (mul_le_mul_right hF _)) _).trans_eq ?_)
  unfold C₂ C₁
  ac_rfl

end SparseGridCertificate
