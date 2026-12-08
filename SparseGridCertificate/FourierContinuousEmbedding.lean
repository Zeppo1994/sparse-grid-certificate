import SparseGridCertificate.FourierLpConvergence
import SparseGridCertificate.FourierRectNikolskii

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar Classical Topology

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

set_option maxHeartbeats 600000 in
/-- A sharp rectangular Fourier-block bound yields the quantitative continuous
embedding. The representative is the absolute sum of the blocks in uniform norm. -/
theorem exists_continuousEmbedding_of_fourierBlock_bound {d : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p) (hr : p⁻¹ < r)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hN : ∀ (k : Fin d → ℕ) (f : X d → ℂ) (x : X d),
      ‖fourierBlock k f x‖ₑ ≤ K * (2 : ℝ≥0∞) ^ (p⁻¹ * (∑ i, k i : ℕ)) *
        eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : X d → ℂ), InMixedSobolev p r f →
      ∃! g : C(X d, ℂ), (⇑g) =ᵐ[volume] f ∧ ‖g‖ₑ ≤ C * mixedSobolevNorm p r f := by
  let q := (2 : ℝ≥0∞) ^ (p⁻¹ - r)
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hr)
  have hqFin : (1 - q)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne'
  let C := K * ((1 - q)⁻¹) ^ d
  refine ⟨C, ENNReal.mul_ne_top hK (ENNReal.pow_ne_top hqFin), ?_⟩
  intro f hf
  let W := mixedSobolevNorm p r f
  let B (k : Fin d → ℕ) : C(X d, ℂ) := ⟨fourierBlock k f, continuous_fourierBlock k f⟩
  have hbound (k : Fin d → ℕ) : ‖B k‖ₑ ≤ K * q ^ (∑ i, k i) * W := by
    let J := ∑ i, k i
    have hpow : q ^ J * (2 : ℝ≥0∞) ^ (r * (J : ℝ)) = (2 : ℝ≥0∞) ^ (p⁻¹ * (J : ℝ)) := by
      unfold q
      rw [← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_add]
      · congr 1
        ring
      · norm_num
      · norm_num
    have hW : (2 : ℝ≥0∞) ^ (r * (J : ℝ)) *
        eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume ≤ W := by
      simpa only [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, J, W] using
        weighted_fourierBlock_norm_le p r hp k f
    have hpoint (x : X d) : ‖B k x‖ₑ ≤ K * q ^ J * W := calc
      _ ≤ K * (2 : ℝ≥0∞) ^ (p⁻¹ * (J : ℝ)) *
          eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume := hN k f x
      _ = K * q ^ J * ((2 : ℝ≥0∞) ^ (r * (J : ℝ)) *
          eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume) := by
        rw [← hpow]
        ring
      _ ≤ _ := mul_le_mul_right hW _
    have hfin : K * q ^ J * W ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (ENNReal.pow_ne_top (ne_top_of_lt hq))) hf.2.ne
    rw [← ENNReal.ofReal_toReal hfin, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact (ContinuousMap.norm_le (B k) ENNReal.toReal_nonneg).2 fun x => by
      simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
        ENNReal.toReal_mono hfin (hpoint x)
  have hgeom : (∑' k : Fin d → ℕ, q ^ (∑ i, k i)) ≤ ((1 - q)⁻¹) ^ d := by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    refine (Rd.tsum_prod_le_prod_tsum (fun _ n => q ^ n)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.tsum_geometric]
  have hnormSum : (∑' k, ‖B k‖ₑ) ≤ C * W := calc
    _ ≤ ∑' k : Fin d → ℕ, K * q ^ (∑ i, k i) * W := tsum_le_tsum hbound
    _ = K * (∑' k : Fin d → ℕ, q ^ (∑ i, k i)) * W := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ C * W := by
      exact mul_le_mul' (mul_le_mul' (show K ≤ K from le_rfl) hgeom) (show W ≤ W from le_rfl)
  have hnormSumFin : (∑' k, ‖B k‖ₑ) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (ENNReal.pow_ne_top hqFin)) hf.2.ne) hnormSum
  have hsum : Summable B := Summable.of_eNorm hnormSumFin
  let g : C(X d, ℂ) := ∑' k, B k
  let F := hf.1.toLp f
  let L : C(X d, ℂ) →L[ℂ] Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d)) :=
    ContinuousMap.toLp _ volume ℂ
  have hL (u : C(X d, ℂ)) : L u =ᵐ[volume] u := ContinuousMap.coeFn_toLp volume u
  have hF : F =ᵐ[volume] f := MemLp.coeFn_toLp hf.1
  have hFB (k : Fin d → ℕ) : L (B k) = fourierBlockLp (ENNReal.ofReal p) k F := by
    apply Lp.ext
    have heq : fourierBlock k f = fourierBlock k F := by
      funext x
      simp only [fourierBlock, Torus.mFourierCoeff_congr_ae hF]
    exact (hL (B k)).trans (heq.eventuallyEq.trans (fourierBlockLp_ae _ k F).symm)
  have hr0 : 0 < r := (inv_pos.mpr hp).trans hr
  have hW : mixedSobolevNorm p r F ≠ ∞ := (mixedSobolevNorm_congr_ae hF).trans_ne hf.2.ne
  have hg : L g = F := by
    unfold g
    rw [ContinuousLinearMap.map_tsum _ hsum]
    simp_rw [hFB]
    exact (hasSum_fourierBlockLp hp hr0 F hW).tsum_eq
  have hEq : (⇑g) =ᵐ[volume] f :=
    (hL g).symm.trans ((congrArg (fun u : Lp ℂ (ENNReal.ofReal p) volume => (⇑u : X d → ℂ)) hg).eventuallyEq.trans hF)
  have hgNorm : ‖g‖ₑ ≤ C * W := by
    unfold g
    exact (eNorm_tsum_le_tsum_eNorm (f := B)).trans hnormSum
  refine ⟨g, ⟨hEq, hgNorm⟩, ?_⟩
  intro u hu
  apply (ContinuousMap.toLp_injective (p := ENNReal.ofReal p) (𝕜 := ℂ) volume)
  apply Lp.ext
  exact (hL u).trans (hu.1.trans (hEq.symm.trans (hL g).symm))

/-- The manuscript's continuous embedding on the full range `r > 1/p`.
The representative and its uniform norm are controlled in every dimension. -/
theorem exists_continuousEmbedding {d : ℕ} {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : p⁻¹ < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : X d → ℂ), InMixedSobolev p r f →
      ∃! g : C(X d, ℂ), (⇑g) =ᵐ[volume] f ∧ ‖g‖ₑ ≤ C * mixedSobolevNorm p r f := by
  obtain ⟨K, hK, hN⟩ := exists_fourierBlock_pointwise_nikolskii (d := d) p hp
  apply exists_continuousEmbedding_of_fourierBlock_bound (zero_lt_one.trans hp) hr hK
  intro k f x
  simpa only [div_eq_mul_inv, mul_comm ((∑ i, k i : ℕ) : ℝ)] using hN k f x

/-- The continuous embedding bounds the uniform norm of a continuous
function itself. -/
theorem exists_continuousMap_eNorm_le_mixedSobolevNorm {d : ℕ} {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : p⁻¹ < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : C(X d, ℂ), InMixedSobolev p r f →
      ‖f‖ₑ ≤ C * mixedSobolevNorm p r f := by
  obtain ⟨C, hC, h⟩ := exists_continuousEmbedding (d := d) hp hr
  refine ⟨C, hC, fun f hf => ?_⟩
  obtain ⟨g, ⟨hg, hnorm⟩, _⟩ := h f hf
  have he : g = f := by
    apply (ContinuousMap.toLp_injective (p := ENNReal.ofReal p) (𝕜 := ℂ) volume)
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp volume g).trans (hg.trans (ContinuousMap.coeFn_toLp volume f).symm)
  simpa only [he] using hnorm

/-- On continuous representatives, convergence in the mixed norm implies
convergence in the uniform norm whenever `r > 1/p`. -/
theorem tendsto_continuousMap_of_mixedSobolevNorm_sub_tendsto_zero
    {ι : Type*} {l : Filter ι} {d : ℕ} {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : p⁻¹ < r) (u : ι → C(X d, ℂ)) (f : C(X d, ℂ))
    (h : Tendsto (fun j => mixedSobolevNorm p r (⇑f - ⇑(u j))) l (𝓝 0)) :
    Tendsto u l (𝓝 f) := by
  obtain ⟨C, hC, hbound⟩ := exists_continuousMap_eNorm_le_mixedSobolevNorm (d := d) hp hr
  have he : Tendsto (fun j => C * mixedSobolevNorm p r (⇑f - ⇑(u j))) l (𝓝 0) := by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul hC).tendsto 0).comp h
  rw [EMetric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds ENNReal.zero_lt_top), he.eventually (gt_mem_nhds hε)]
    with j hfin hsmall
  let v := f - u j
  have hv : InMixedSobolev p r v :=
    ⟨v.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), hfin⟩
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact (hbound v hv).trans_lt hsmall


end SparseGridCertificate
