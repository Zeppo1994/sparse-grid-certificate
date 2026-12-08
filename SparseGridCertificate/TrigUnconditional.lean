import SparseGridCertificate.Theorem20
import SparseGridCertificate.TrigFullSquare
import SparseGridCertificate.TrigSeriesFinite
import SparseGridCertificate.TrigSeriesUniform
import SparseGridCertificate.TrigSquareTails

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private noncomputable def trigPartialSum {d : ℕ} (f : C(X d, ℂ)) (J : Finset (Fin (d + 1) → ℕ)) :
    C(X d, ℂ) :=
  ∑ v ∈ J, trigTensorDifferenceCLM v f

private theorem trigPartialSum_apply {d : ℕ} (f : C(X d, ℂ)) (J : Finset (Fin (d + 1) → ℕ)) (x : X d) :
    trigPartialSum f J x = ∑ v ∈ J, trigTensorDifference v f x := by
  simp only [trigPartialSum, FunLike.coe_sum, Finset.sum_apply, trigTensorDifferenceCLM_apply, ContinuousMap.coe_mk]

private theorem tendsto_recoveryDecay_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (recoveryDecay r) atTop (𝓝 0) := by
  have h : (2 : ℝ≥0∞) ^ (-r) < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr)
  have he (N : ℕ) : recoveryDecay r N = ((2 : ℝ≥0∞) ^ (-r)) ^ N := by
    rw [recoveryDecay, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
      ENNReal.rpow_mul_natCast]
  rw [show recoveryDecay r = (fun N => ((2 : ℝ≥0∞) ^ (-r)) ^ N) from funext he]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h

private theorem tendsto_trigSparsePartialSum_uniform {d : ℕ} {p r : ℝ}
    (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (f : C(X d, ℂ)) (hf : InMixedSobolev p r f) :
    Tendsto (fun N => trigPartialSum f (trigIndexSet (d + 1) N)) atTop (𝓝 f) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  let s := (r + p⁻¹) / 2
  have hpr : p⁻¹ < r := (le_max_left _ _).trans_lt hr
  have hs : p⁻¹ < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hs0 : 0 < s := (inv_pos.mpr (zero_lt_one.trans hp)).trans hs
  obtain ⟨C, hC, hR⟩ := tensorTrigResidual (d := d) hp hr hs0 hsr
  apply tendsto_continuousMap_of_mixedSobolevNorm_sub_tendsto_zero hp hs
  have hbound (N : ℕ) :
      mixedSobolevNorm p s (⇑f - ⇑(trigPartialSum f (trigIndexSet (d + 1) N))) ≤
        C * recoveryDecay (r - s) N * mixedSobolevNorm p r f := by
    have he : ⇑(trigPartialSum f (trigIndexSet (d + 1) N)) = trigSparseGrid N f := by
      funext x
      exact trigPartialSum_apply f _ x
    rw [he]
    exact hR N f hf
  have hD := tendsto_recoveryDecay_zero (sub_pos.mpr hsr)
  have hS : Tendsto (fun N => C * recoveryDecay (r - s) N * mixedSobolevNorm p r f) atTop (𝓝 0) := by
    have h₁ := ((ENNReal.continuous_const_mul hC).tendsto 0).comp hD
    simp only [Function.comp_def, mul_zero] at h₁
    have h₂ := ((ENNReal.continuous_mul_const hf.2.ne).tendsto 0).comp h₁
    simpa only [Function.comp_def, zero_mul] using h₂
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hS ε hε] with N hN
  exact (hbound N).trans hN

set_option maxHeartbeats 900000 in
/-- The selected finite sums of trigonometric differences converge to the
original function in its mixed Sobolev norm. The bound passes from finite
tails to the full residual by lower semicontinuity under uniform convergence. -/
theorem tendsto_trigTensorDifferences_unconditional {d : ℕ} {p r : ℝ}
    (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (f : C(X d, ℂ)) (hf : InMixedSobolev p r f) :
    Tendsto (fun J : Finset (Fin (d + 1) → ℕ) =>
      mixedSobolevNorm p r (⇑f - fun x => ∑ v ∈ J, trigTensorDifference v f x)) atTop (𝓝 0) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr0 : 0 < r := (inv_pos.mpr hp0).trans ((le_max_left _ _).trans_lt hr)
  obtain ⟨m, hm, hpm⟩ := trig_exists_even_exponent (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  obtain ⟨A, hA, hF⟩ := trigGeneralTensorDifference_analysis (d := d) p r hp hr
  let Q (v : Fin (d + 1) → ℕ) := trigTensorDifference v f
  let C := trigSharpSynthesisConstant d p m r
  have hC : C ≠ ∞ := trigSharpSynthesisConstant_ne_top hr0
  have hQ : trigSquareNorm p r Q < ∞ := (hF f hf).trans_lt (ENNReal.mul_lt_top hA.lt_top hf.2)
  have hTail := trigTailSquareNorm_tendsto_zero p r hp0 Q
    (fun v => trigTensorDifference_continuous v f f.continuous) hQ
  have hsmall : Tendsto (fun N => C * trigTailSquareNorm p r N Q) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((ENNReal.continuous_const_mul hC).tendsto 0).comp hTail
  let P (M : ℕ) := trigPartialSum f (trigIndexSet (d + 1) M)
  have hP : Tendsto P atTop (𝓝 f) := tendsto_trigSparsePartialSum_uniform hp hr f hf
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.mp hsmall ε hε)
  apply eventually_atTop.2
  refine ⟨trigIndexSet (d + 1) N, fun J hJ => ?_⟩
  let S := trigPartialSum f J
  have hlim : Tendsto (fun M => P M - S) atTop (𝓝 (f - S)) := hP.sub tendsto_const_nhds
  have hbound : ∀ᶠ M : ℕ in atTop, mixedSobolevNorm p r (P M - S : C(X d, ℂ)) ≤ ε := by
    let L := J.sup (fun v => ∑ i, v i)
    filter_upwards [eventually_ge_atTop L] with M hM
    let K := trigIndexSet (d + 1) M
    have hsub : J ⊆ K := fun v hv => (mem_trigIndexSet v).2 ((Finset.le_sup (f := fun v => ∑ i, v i) hv).trans hM)
    have hdiff : ⇑(P M - S) = ∑ v ∈ K \ J, Q v := by
      funext x
      change P M x - S x = _
      rw [show P M x = ∑ v ∈ K, Q v x from trigPartialSum_apply f K x,
        show S x = ∑ v ∈ J, Q v x from trigPartialSum_apply f J x, Finset.sum_apply]
      exact sub_eq_of_eq_add (Finset.sum_sdiff hsub (f := fun v => Q v x)).symm
    rw [hdiff]
    refine (mixedSobolevNorm_finset_tensorDifferences_le_tail p r hp hr0 m hm hpm N f _ ?_).trans (hN N le_rfl)
    intro v hv
    by_contra! h
    exact (Finset.mem_sdiff.mp hv).2 (hJ ((mem_trigIndexSet v).2 h.le))
  have hresult := mixedSobolevNorm_le_of_tendsto_continuousMap p r hp0 _ _ hlim ε hbound
  have hco : ⇑S = fun x => ∑ v ∈ J, Q v x := funext (trigPartialSum_apply f J)
  simpa only [FunLike.coe_sub, hco] using hresult

/-- The displayed trigonometric residual identity holds pointwise on the
canonical continuous representative throughout the manuscript range. -/
theorem trigSparseGrid_residual_eq_tsum {d : ℕ} {p r : ℝ}
    (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (f : C(X d, ℂ))
    (hf : InMixedSobolev p r f) (N : ℕ) (x : X d) :
    f x - trigSparseGrid N f x =
      ∑' v : {v : Fin (d + 1) → ℕ // N < ∑ i, v i},
        trigTensorDifference v.val f x :=
  trigSparseGrid_residual_eq_tsum_of_hasSum f
    (hasSum_trigTensorDifferenceContinuous_of_tendsto hp ((le_max_left _ _).trans_lt hr) f
      (tendsto_trigTensorDifferences_unconditional hp hr f hf)) N x

set_option maxHeartbeats 1200000 in
/-- The subseries above the interpolation level converges unconditionally to
the residual in the same mixed Sobolev norm. -/
theorem tendsto_trigSparseGrid_tail_mixedSobolevNorm {d : ℕ} {p r : ℝ}
    (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (f : C(X d, ℂ)) (hf : InMixedSobolev p r f) (N : ℕ) :
    Tendsto (fun J : Finset {v : Fin (d + 1) → ℕ // N < ∑ i, v i} =>
      mixedSobolevNorm p r ((⇑f - trigSparseGrid N f) -
        fun x => ∑ v ∈ J, trigTensorDifference v.val f x)) atTop (𝓝 0) := by
  classical
  let V := Fin (d + 1) → ℕ
  let A (v : V) := N < ∑ i, v i
  let E : Subtype A ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let K := trigIndexSet (d + 1) N
  let U (J : Finset (Subtype A)) := K ∪ J.map E
  have hU : Tendsto U atTop atTop := by
    apply tendsto_atTop.2
    intro F
    apply eventually_atTop.2
    refine ⟨F.subtype A, fun J hJ v hv => ?_⟩
    by_cases h : v ∈ K
    · exact Finset.mem_union.mpr (Or.inl h)
    · have hA : A v := lt_of_not_ge (mt (mem_trigIndexSet v).2 h)
      have hF : (⟨v, hA⟩ : Subtype A) ∈ F.subtype A := Finset.mem_subtype.mpr hv
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨v, hA⟩, hJ hF, rfl⟩))
  have he (J : Finset (Subtype A)) :
      (⇑f - trigSparseGrid N f) - (fun x => ∑ v ∈ J, trigTensorDifference v.val f x) =
        ⇑f - (fun x => ∑ v ∈ U J, trigTensorDifference v f x) := by
    have hdis : Disjoint K (J.map E) := by
      apply Finset.disjoint_left.mpr
      intro v hK hJ
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hJ
      exact (not_lt_of_ge ((mem_trigIndexSet w.val).1 hK)) w.property
    funext x
    simp only [Pi.sub_apply, U, Finset.sum_union hdis, Finset.sum_map, E, Function.Embedding.coeFn_mk,
      trigSparseGrid, K]
    abel
  change Tendsto (fun J : Finset (Subtype A) =>
    mixedSobolevNorm p r ((⇑f - trigSparseGrid N f) -
      fun x => ∑ v ∈ J, trigTensorDifference v.val f x)) atTop (𝓝 0)
  simp_rw [he]
  exact (tendsto_trigTensorDifferences_unconditional hp hr f hf).comp hU


end SparseGridCertificate
