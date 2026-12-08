import SparseGridCertificate.TensorErrorBounds
import SparseGridCertificate.SamplingTensorExpansion
import SparseGridCertificate.PlanarRecovery

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private theorem measurable_tensorSamplingPartialSum {d : ℕ} (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) :
    Measurable (tensorSamplingPartialSum s f) := by
  have he : tensorSamplingPartialSum s f = fun x =>
      ∑ v ∈ s, coordinateSamplingPieceList (List.finRange (d + 1)) v f x := by
    funext x
    simp only [tensorSamplingPartialSum, Finset.sum_apply]
  rw [he]
  exact Finset.measurable_sum _ fun v _ => measurable_coordinateSamplingPieceList v f

/-- The generic corrected operator always has a finite table representative
in Lp, for any input data on its sampling sites. -/
theorem memLp_tensorCorrectedSparse {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ)
    (f : X d → ℂ) (p : ℝ≥0∞) : MemLp (tensorCorrectedSparse Q N f) p volume :=
  (memLp_tensorSparseInterpolant N f p).add (memLp_finsetSum _ fun _ hb =>
    memLp_haarBoxOfTable (mem_whitneyBlocks.mp hb) _ p)

/-- Combine the true tensor Haar and quadrature error estimates and pass
to the full continuous input, using exact stabilization of the samples. -/
theorem exists_tensorHaarRecoveryBound_of_pieceEstimate {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hH : TensorHaarWeightedBound d (ENNReal.ofReal p) ENNReal.ofReal_ne_top C)
    (Q : TensorCellQuadrature d) (hnet : ∀ sigma : ℝ, 1 < sigma → ∃ K : ℝ, 0 ≤ K ∧ TensorPieceQuadratureAt Q sigma K)
    (hstable : ∀ N M : ℕ, N ≤ M → ∀ f : X d → ℂ,
      tensorCorrectedSparse Q N (tensorLeftEndpointInterpolant (fun _ => M) f) = tensorCorrectedSparse Q N f) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ HaarRecoveryBoundAt p r B (tensorCorrectedSparse Q) := by
  have hp₀ := zero_lt_one.trans hp
  have hp₁ : 1 ≤ ENNReal.ofReal p := (ofReal_one_lt hp).le
  have hr₂ : (1 / 2 : ℝ) < r := (le_max_right _ _).trans_lt hr
  have hr₀ : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans hr₂
  obtain ⟨sigma, hsigma, hsigmap, hsigma₂, hrsigma⟩ := exists_quadrature_exponent hp hr
  obtain ⟨K, hK, hnet'⟩ := hnet sigma hsigma
  obtain ⟨Cnear, hCnear, hnear⟩ := exists_tensorNearResidual_bound hp hr₀ hC hH
  obtain ⟨Cquad, hCquad, hquad⟩ := exists_tensorProjectedQuadratureError_bound hd hp hr₂ (zero_lt_one.trans hsigma)
    hsigmap hsigma₂ hrsigma hK hC hH hnet'
  obtain ⟨Csq, hCsq, hsq⟩ := exists_tensorSamplingSquare_bound (d := d) hp hr hr₁
  let B := (Cnear + Cquad) * Csq
  refine ⟨B, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hCnear, hCquad⟩) hCsq, ?_⟩
  intro N f hf
  let V (v : Fin (d + 1) → ℕ) := coordinateSamplingPieceList (List.finRange (d + 1)) v f
  let D := B * recoveryDecay r N * mixedSobolevNorm p r f
  have hfinite (sources : Finset (Fin (d + 1) → ℕ)) :
      let g := tensorSamplingPartialSum sources f
      eLpNorm (g - tensorCorrectedSparse Q N g) (ENNReal.ofReal p) volume ≤ D := by
    let g := tensorSamplingPartialSum sources f
    let s := tensorSamplingTailLevels N sources
    let A := tensorNearResidual (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top N s f
    let E := tensorProjectedQuadratureError (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top Q N s f
    change eLpNorm (g - tensorCorrectedSparse Q N g) (ENNReal.ofReal p) volume ≤ D
    rw [eLpNorm_congr_ae (tensorCorrectionError_ae (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top Q N sources f),
      eLpNorm_congr_ae (Lp.coeFn_sub A E)]
    calc
      _ ≤ eLpNorm A (ENNReal.ofReal p) volume + eLpNorm E (ENNReal.ofReal p) volume := eLpNorm_sub_le hp₁
      _ ≤ Cnear * recoveryDecay r N * trigSquareNorm p r V + Cquad * recoveryDecay r N * trigSquareNorm p r V :=
        add_le_add (hnear N s (fun v hv => (Finset.mem_filter.mp hv).2.le) f) (hquad N s f)
      _ = ((Cnear + Cquad) * recoveryDecay r N) * trigSquareNorm p r V := by ring
      _ ≤ _ := (mul_le_mul_right (hsq f hf) _).trans_eq (by dsimp only [D, B]; ac_rfl)
  let U (m : ℕ) := tensorLeftEndpointInterpolant (fun _ : Fin (d + 1) => m + 1) f
  let A (m : ℕ) := U m - tensorCorrectedSparse Q N f
  let S (m : ℕ) := Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range (m + 1 + 1))
  have hU (m : ℕ) : U m = tensorSamplingPartialSum (S m) f :=
    (sum_coordinateSamplingPieceList_piFinset_eq_tensorInterpolant (fun _ : Fin (d + 1) => m + 1) (⇑f)).symm
  have hmeas (m : ℕ) : AEStronglyMeasurable (A m) (volume : Measure (X d)) := by
    change AEStronglyMeasurable (U m - tensorCorrectedSparse Q N f) _
    rw [hU]
    exact (measurable_tensorSamplingPartialSum (S m) f).aestronglyMeasurable.sub
      (memLp_tensorCorrectedSparse Q N f (ENNReal.ofReal p)).aestronglyMeasurable
  have htend : ∀ᵐ x ∂(volume : Measure (X d)), Tendsto (fun m => A m x) atTop (𝓝 ((⇑f - tensorCorrectedSparse Q N f) x)) := by
    apply Eventually.of_forall
    intro x
    exact ((tendstoUniformly_tensorLeftEndpointInterpolant_of_continuous f.continuous).tendsto_at x).sub tendsto_const_nhds
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p) hmeas _
    (f.continuous.aestronglyMeasurable.sub (memLp_tensorCorrectedSparse Q N f (ENNReal.ofReal p)).aestronglyMeasurable) htend
  have htail : ∀ᶠ m : ℕ in atTop, eLpNorm (A m) (ENNReal.ofReal p) volume ≤ D := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have he := hstable N (m + 1) (Nat.le_succ_of_le hm) (⇑f)
    change eLpNorm (U m - tensorCorrectedSparse Q N f) _ _ ≤ D
    rw [← he]
    change eLpNorm (U m - tensorCorrectedSparse Q N (U m)) _ _ ≤ D
    rw [hU]
    exact hfinite (S m)
  exact hlim.trans (liminf_le_of_frequently_le' htail.frequently)

end SparseGridCertificate
