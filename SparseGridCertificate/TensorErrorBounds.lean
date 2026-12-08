import SparseGridCertificate.TensorQuadratureAnalysis

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- The weighted operator overlap bound for genuine finite tensor Haar
families, in the form needed by the two residual terms. -/
def TensorHaarWeightedBound (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (C : ℝ≥0∞) : Prop :=
  ∀ {I : Type} [DecidableEq I] (s : Finset I) (U : I → Finset (Fin (d + 1) → ℕ))
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 < w i) (f : I → H d p) (B : ℝ), 0 ≤ B →
    (∀ u, ∑ i ∈ s.filter (fun i => u ∈ U i), w i ≤ B) →
      eLpNorm (tensorTorusHaarFamily hp s U f) p volume ≤ C * ENNReal.ofReal (Real.sqrt B) *
        eLpNorm (fun z => Real.sqrt (∑ i ∈ s, ‖f i z‖ ^ 2 / w i)) p volume

private noncomputable def tensorNearOverlap (d : ℕ) (r : ℝ) : ℝ :=
  ((1 - (2 : ℝ) ^ (-(r / ((d : ℝ) * (d + 1)))))⁻¹) ^ d

/-- The near residual bound, using weighted overlap and the geometric
near-pair sum, with no projected quadrature input. -/
theorem exists_tensorNearResidual_bound {d : ℕ} {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : 0 < r) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hH : TensorHaarWeightedBound d (ENNReal.ofReal p) ENNReal.ofReal_ne_top C) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (N : ℕ) (s : Finset (Fin (d + 1) → ℕ)),
      (∀ v ∈ s, N ≤ ∑ i, v i) → ∀ f : X d → ℂ,
      eLpNorm (tensorNearResidual (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top N s f) (ENNReal.ofReal p) volume ≤
        B * recoveryDecay r N * trigSquareNorm p r (fun v => coordinateSamplingPieceList (List.finRange (d + 1)) v f) := by
  let R := tensorNearOverlap (d + 1) r
  let t := ENNReal.ofReal p
  have hp₀ := zero_lt_one.trans hp
  have hR : 0 ≤ R := by
    have hr' : 0 < r / (((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) + 1)) := by positivity
    have hlt : (2 : ℝ) ^ (-(r / (((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) + 1)))) < 1 := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hr'))
    unfold R tensorNearOverlap
    exact pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) _
  refine ⟨C * ENNReal.ofReal (Real.sqrt R), ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, ?_⟩
  intro N s hs f
  let U (v : Fin (d + 1) → ℕ) := coordinateSamplingPieceList (List.finRange (d + 1)) v f
  let F (v : Fin (d + 1) → ℕ) := tensorSamplingPieceLp (p := t) v f
  let w := tensorNearWeight (d := d + 1) r N
  have h := hH s (tensorNearHaarLevels N) w (fun v _ => tensorNearWeight_pos r N v) F R hR
    (fun u => tensorNearWeight_overlap (Nat.succ_pos d) hr s u)
  have hFU : ∀ᵐ x ∂(volume : Measure (X d)), ∀ v ∈ s, F v x = U v x :=
    (Filter.eventually_all_finset s).mpr (fun v _ => tensorSamplingPieceLp_ae_eq v f)
  have he : (fun x => Real.sqrt (∑ v ∈ s, ‖F v x‖ ^ 2 / w v)) =ᵐ[volume]
      (fun x => Real.sqrt (∑ v ∈ s, ‖U v x‖ ^ 2 / w v)) := by
    filter_upwards [hFU] with x hx
    congr 1
    exact Finset.sum_congr rfl fun v hv => by rw [hx v hv]
  rw [eLpNorm_congr_ae he] at h
  have hU (v : Fin (d + 1) → ℕ) : Measurable (U v) := measurable_coordinateSamplingPieceList v f
  have hm : Measurable (fun x => Real.sqrt (∑ v ∈ s, ‖U v x‖ ^ 2 / w v)) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun v _ => ((hU v).norm.pow_const 2).div_const _)
  have hP (x : X d) : ‖Real.sqrt (∑ v ∈ s, ‖U v x‖ ^ 2 / w v)‖ₑ ≤
      ‖recoveryDecay r N * ENNReal.lqNorm 2 (fun v => Rd.mixedWeight r v * ‖U v x‖ₑ)‖ₑ := by
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self, w, recoveryDecay] using
      tensorNearWeightedSquare_pointwise r N s hs U x
  have hS := eLpNorm_mono_eNorm (p := t) (μ := (volume : Measure (X d))) hm.aestronglyMeasurable hP
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp₀), ← trigSquareNorm_eq_vectorLp p r hp₀ U hU] at hS
  exact h.trans ((mul_le_mul_right hS _).trans_eq (mul_assoc _ _ _).symm)

/-- The projected digital quadrature error from the verified per-piece
quadrature estimate and the genuine Haar overlap inequality. -/
theorem exists_tensorProjectedQuadratureError_bound {d : ℕ} (hd : 2 ≤ d + 1) {p r sigma K : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 1 / 2 < r) (hsigma : 0 < sigma)
    (hsigmap : sigma < p) (hsigma₂ : sigma < 2) (hrsigma : sigma⁻¹ < r) (hK : 0 ≤ K)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hH : TensorHaarWeightedBound d (ENNReal.ofReal p) ENNReal.ofReal_ne_top C)
    {Q : TensorCellQuadrature d} (hnet : TensorPieceQuadratureAt Q sigma K) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (N : ℕ) (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ),
      eLpNorm (tensorProjectedQuadratureError (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top Q N s f)
          (ENNReal.ofReal p) volume ≤ B * recoveryDecay r N *
        trigSquareNorm p r (fun v => coordinateSamplingPieceList (List.finRange (d + 1)) v f) := by
  let t := ENNReal.ofReal p
  let R := tensorOverlapBound (d + 1) r
  let A := ENNReal.ofReal (Real.sqrt (planarQuadratureSquareConstant r sigma * K ^ 2 * R))
  let D := tensorStrongFactor (d + 1) p sigma
  let B := C * ENNReal.ofReal (Real.sqrt R) * A * D
  have ht : 0 < t := ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)
  refine ⟨B, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top) (tensorStrongFactor_ne_top _ hsigma hsigmap hsigma₂), ?_⟩
  intro N s f
  let W := whitneyBlocks (d + 1) N
  let w := tensorBlockWeight (d := d + 1) r
  let E (b : WhitneyBlock (d + 1)) := tensorQuadratureErrorTable Q N b
    (tensorSamplingPartialSum (s.filter (b.SamplingBoxInterval N)) f)
  let G (b : WhitneyBlock (d + 1)) := dyadicTableFunction (E b)
  let F (b : WhitneyBlock (d + 1)) := dyadicTableLp (E b) t
  have hO (u : Fin (d + 1) → ℕ) : (∑ b ∈ W.filter (fun b => u ∈ tensorHaarLevelBox N b), w b) ≤ R := by
    apply tensor_block_weight_overlap hd (Finset.filter_subset _ _) hr u .haar
    intro b hb
    exact WhitneyBlock.haarBoxInterval_matchesLevel (mem_tensorHaarLevelBox.mp (Finset.mem_filter.mp hb).2)
  have h := hH W (tensorHaarLevelBox N) w (fun b _ => tensorBlockWeight_pos r b) F R (tensorOverlapBound_nonneg _ _) hO
  have hFG : ∀ᵐ x ∂(volume : Measure (X d)), ∀ b ∈ W, F b x = G b x :=
    (Filter.eventually_all_finset W).mpr (fun b _ => dyadicTableLp_ae_eq _ t)
  have he : (fun x => Real.sqrt (∑ b ∈ W, ‖F b x‖ ^ 2 / w b)) =ᵐ[volume]
      (fun x => Real.sqrt (∑ b ∈ W, ‖G b x‖ ^ 2 / w b)) := by
    filter_upwards [hFG] with x hx
    congr 1
    exact Finset.sum_congr rfl fun b hb => by rw [hx b hb]
  rw [eLpNorm_congr_ae he] at h
  have hm : Measurable (fun x => Real.sqrt (∑ b ∈ W, ‖G b x‖ ^ 2 / w b)) := by
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_sum _ fun b _ => ((measurable_dyadicTableFunction (E b)).norm.pow_const _).div_const _
  have hP (x : X d) : ‖Real.sqrt (∑ b ∈ W, ‖G b x‖ ^ 2 / w b)‖ₑ ≤
      ‖(A * recoveryDecay r N) * ENNReal.lqNorm 2 (fun v => tensorSamplingStrongMajorant r sigma f v x)‖ₑ := by
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self, A, R, W, w, G, E,
        tensorQuadratureErrorFunction] using
      tensor_quadrature_sqrt_pointwise hd hr hsigma hrsigma hK hnet N s f x
  have hS := eLpNorm_mono_eNorm (p := t) (μ := (volume : Measure (X d))) hm.aestronglyMeasurable hP
  rw [eLpNorm_const_mul_ennreal_of_pos ht] at hS
  have hV := tensorSamplingStrongMajorant_vector_bound (r := r) hsigma hsigmap hsigma₂ f
  refine h.trans ((mul_le_mul_right (hS.trans (mul_le_mul_right hV _)) _).trans_eq ?_)
  unfold B D
  ac_rfl

end SparseGridCertificate
