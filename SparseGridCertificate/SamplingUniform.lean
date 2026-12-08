import SparseGridCertificate.SamplingFourierAnalysis
import SparseGridCertificate.SamplingGeometry
import SparseGridCertificate.SamplingTensorExpansion
import SparseGridCertificate.SamplingLimit
import SparseGridCertificate.TrigPolynomialLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

/-- The probability of a dyadic cell controls the pointwise value of a
step table by its `L^p` norm. -/
theorem dyadicTableFunction_enorm_le_eLpNorm {d : ℕ} (p : ℝ) (hp : 0 < p) {v : Fin d → ℕ}
    (a : DyadicTable v) (x : X d) :
    ‖dyadicTableFunction a x‖ₑ ≤
      (2 : ℝ≥0∞) ^ (p⁻¹ * (∑ i, v i : ℕ)) * eLpNorm (dyadicTableFunction a) (ENNReal.ofReal p) volume := by
  let j := ∑ i, v i
  let k (i : Fin d) := dyadicCellIndex (v i) (x i)
  let A := Set.pi Set.univ (fun i => torusDyadicCell (v i) (k i))
  let μ : Measure (X d) := volume
  let K := ((2 : ℝ≥0∞) ^ j) ^ p⁻¹
  have hA : MeasurableSet A := MeasurableSet.pi (Set.toFinite _).countable fun i _ => measurableSet_torusDyadicCell _ _
  have he (y : X d) (hy : y ∈ A) : dyadicTableFunction a y = a k := by
    apply congrArg a
    funext i
    apply Fin.ext
    exact hy i (Set.mem_univ _)
  have hconst : (dyadicTableFunction a) =ᵐ[μ.restrict A] (fun _ => a k) :=
    (ae_restrict_iff' hA).mpr (Eventually.of_forall he)
  have hvol : μ A = ((2 : ℝ≥0∞) ^ j)⁻¹ := volume_tensorDyadicCell v k
  have hnorm := eLpNorm_restrict_le (dyadicTableFunction a) (ENNReal.ofReal p) μ A
  rw [eLpNorm_congr_ae hconst, eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    Measure.restrict_apply_univ, hvol, ENNReal.toReal_ofReal hp.le, ENNReal.inv_rpow, one_div] at hnorm
  have hK0 : K ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).ne'
  have hKtop : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have h := mul_le_mul_right hnorm K
  change K * (‖a k‖ₑ * K⁻¹) ≤ K * _ at h
  rw [mul_left_comm, ENNReal.mul_inv_cancel hK0 hKtop, mul_one] at h
  simpa only [K, j, dyadicTableFunction, k, ENNReal.rpow_natCast_mul, mul_comm p⁻¹] using h

private theorem weighted_samplingPiece_norm_le {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (f : X d → ℂ) (v : Fin d → ℕ) :
    Rd.mixedWeight r v * eLpNorm (coordinateSamplingPieceList (List.finRange d) v f) (ENNReal.ofReal p) volume ≤
      trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f) := by
  let V (k : Fin d → ℕ) := coordinateSamplingPieceList (List.finRange d) k f
  let G (k : Fin d → ℕ) (x : X d) := Rd.mixedWeight r k * ‖V k x‖ₑ
  have hV (k : Fin d → ℕ) : Measurable (V k) := measurable_coordinateSamplingPieceList k f
  have hG (k : Fin d → ℕ) : Measurable (G k) := (hV k).eNorm.const_mul _
  rw [trigSquareNorm_eq_vectorLp p r hp V hV]
  have hh := eLpNorm_mono_eNorm (μ := (volume : Measure (X d))) (p := ENNReal.ofReal p)
    (f := G v) (g := fun x => ENNReal.lqNorm 2 (fun k => G k x)) (hG v).aestronglyMeasurable
    (fun x => by simpa only [eNorm_eq_self] using ENNReal.le_lqNorm (by norm_num) (fun k => G k x) v)
  change eLpNorm (fun x => Rd.mixedWeight r v * ‖V v x‖ₑ) _ _ ≤ _ at hh
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp), eLpNorm_eNorm (V v) (hV v).aestronglyMeasurable] at hh
  exact hh

/-- An absolutely summable uniform majorant for the entire sampling
expansion, obtained from its weighted square norm. -/
theorem exists_samplingUniform_majorant {d : ℕ} {p r : ℝ} (hp : 0 < p) (hr : p⁻¹ < r)
    (f : X d → ℂ) (hf : trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞) :
    ∃ B : (Fin d → ℕ) → ℝ, Summable B ∧ ∀ v x,
      ‖coordinateSamplingPieceList (List.finRange d) v f x‖ ≤ B v := by
  let A := trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f)
  let q := (2 : ℝ≥0∞) ^ (p⁻¹ - r)
  let B (v : Fin d → ℕ) := q ^ (∑ i, v i) * A
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hr)
  have hgeom : (∑' v : Fin d → ℕ, q ^ (∑ i, v i)) ≠ ∞ := by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    refine ne_top_of_le_ne_top ?_ (Rd.tsum_prod_le_prod_tsum (fun _ n => q ^ n))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.tsum_geometric]
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne')
  have hsum : (∑' v, B v) ≠ ∞ := by
    simp only [B, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hgeom hf
  refine ⟨fun v => (B v).toReal, ENNReal.summable_toReal hsum, fun v x => ?_⟩
  let m := ∑ i, v i
  let U := coordinateSamplingPieceList (List.finRange d) v f
  have hV := dyadicTableFunction_enorm_le_eLpNorm p hp (tensorSamplingPieceTable v f) x
  rw [← tensorSamplingPieceList_eq_dyadicTableFunction] at hV
  have hW := weighted_samplingPiece_norm_le p r hp f v
  have hw : q ^ m * Rd.mixedWeight r v = (2 : ℝ≥0∞) ^ (p⁻¹ * m) := by
    unfold q
    rw [trig_mixedWeight_eq_ofReal, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_add]
    · congr 1; unfold m; ring
    · norm_num
    · norm_num
  have he : ‖U x‖ₑ ≤ B v := by
    refine hV.trans ?_
    change (2 : ℝ≥0∞) ^ (p⁻¹ * m) * _ ≤ q ^ m * A
    rw [← hw, mul_assoc]
    exact mul_le_mul_right hW _
  have hB : B v ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (hq.trans ENNReal.one_lt_top).ne) hf
  simpa using ENNReal.toReal_mono hB he

/-- The flat, absolutely summable expansion of the input converges
uniformly over all finite subsets of tensor levels. -/
theorem tendstoUniformly_samplingExpansion {d : ℕ} {p r : ℝ} (hp : 0 < p) (hr : p⁻¹ < r)
    (f : C(X d, ℂ)) (hf : trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞) :
    TendstoUniformly (fun s : Finset (Fin d → ℕ) => fun x =>
      ∑ v ∈ s, coordinateSamplingPieceList (List.finRange d) v f x) f atTop := by
  obtain ⟨B, hB, h⟩ := exists_samplingUniform_majorant hp hr (⇑f) hf
  let V (v : Fin d → ℕ) := coordinateSamplingPieceList (List.finRange d) v f
  let F (s : Finset (Fin d → ℕ)) (x : X d) := ∑ v ∈ s, V v x
  let K (m : ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range (m + 1 + 1))
  have hK : Tendsto K atTop atTop := tendsto_rectangularFourierLevels.comp (tendsto_add_atTop_nat 2)
  have hlim : TendstoUniformly F (fun x => ∑' v, V v x) atTop := tendstoUniformly_tsum hB h
  have he (m : ℕ) : F (K m) = tensorLeftEndpointInterpolant (fun _ : Fin d => m + 1) f := by
    have hh := sum_coordinateSamplingPieceList_piFinset_eq_tensorInterpolant (fun _ : Fin d => m + 1) (⇑f)
    funext x
    simpa only [Finset.sum_apply, F, K, V] using congrFun hh x
  have htsum (x : X d) : (∑' v, V v x) = f x := by
    have h₁ := (hlim.tendsto_at x).comp hK
    have h₂ := (tendstoUniformly_tensorLeftEndpointInterpolant_of_continuous f.continuous).tendsto_at x
    change Tendsto (fun m => F (K m) x) atTop (𝓝 (∑' v, V v x)) at h₁
    rw [show (fun m => F (K m) x) = fun m => tensorLeftEndpointInterpolant (fun _ : Fin d => m + 1) f x
      from funext (fun m => congrFun (he m) x)] at h₁
    exact tendsto_nhds_unique h₁ h₂
  simpa only [htsum] using hlim

/-- The sparse-grid residual is exactly the sum of sampling pieces beyond
the retained hyperbolic level. -/
theorem tensorSparseResidual_eq_samplingTail {d : ℕ} {p r : ℝ} (hp : 0 < p) (hr : p⁻¹ < r)
    (f : C(X d, ℂ))
    (hf : trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (N : ℕ) (x : X d) :
    f x - tensorSparseInterpolant d N f x =
      ∑' v : {v : Fin d → ℕ // N < ∑ i, v i},
        coordinateSamplingPieceList (List.finRange d) v.val f x := by
  let V (v : Fin d → ℕ) := coordinateSamplingPieceList (List.finRange d) v f x
  let s := tensorSparseLevels d N
  have hsum : HasSum V (f x) := (tendstoUniformly_samplingExpansion hp hr f hf).tendsto_at x
  have hs : (fun v => v ∉ s) = (fun v : Fin d → ℕ => N < ∑ i, v i) := by
    funext v
    exact propext (by simp [s, mem_tensorSparseLevels_iff_sum_le])
  have htail := hsum.summable.sum_add_tsum_subtype_compl s
  rw [hs, hsum.tsum_eq] at htail
  rw [tensorSparseInterpolant, Finset.sum_apply]
  change f x - (∑ v ∈ s, V v) = ∑' v : {v : Fin d → ℕ // N < ∑ i, v i}, V v.val
  exact sub_eq_of_eq_add (htail.symm.trans (add_comm _ _))

end SparseGridCertificate
