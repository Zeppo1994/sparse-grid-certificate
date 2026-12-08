import SparseGridCertificate.FaureRecoveryOperator
import SparseGridCertificate.SamplingNumberRecovery
import SparseGridCertificate.TrigTensorSampling

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

/-- The higher-dimensional blended algorithm uses its Faure Haar
correction on the actual trigonometric residual. -/
noncomputable def faureBlendedSparseInterpolant {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (N : ℕ) (f : X d → ℂ) : X d → ℂ :=
  trigSparseGrid N f + faureCorrectedSparseInterpolant a ha hd N (f - trigSparseGrid N f)

/-- The blended algorithm is a linear reconstruction on the same samples. -/
noncomputable def faureBlendedSparseLinear {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (N : ℕ) : (X d → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  tensorTrigLinear d N + (faureCorrectedSparseLinear ha hd N).comp (LinearMap.id - tensorTrigLinear d N)

theorem faureBlendedSparseLinear_apply {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (N : ℕ) (f : X d → ℂ) : faureBlendedSparseLinear ha hd N f = faureBlendedSparseInterpolant ha hd N f := by
  unfold faureBlendedSparseLinear faureBlendedSparseInterpolant
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    faureCorrectedSparseLinear_apply]
  rfl

theorem faureBlendedSparseInterpolant_eq_of_eqOn_nodes {d a N : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (f g : X d → ℂ) (h : ∀ x ∈ faureCorrectedGridSites a ha hd N, f x = g x) :
    faureBlendedSparseInterpolant ha hd N f = faureBlendedSparseInterpolant ha hd N g := by
  have ht := trigSparseGrid_congr_tensorSparseGridNodes N f g (fun x hx => h x (Finset.mem_union_left _ hx))
  unfold faureBlendedSparseInterpolant
  rw [ht]
  apply congrArg (trigSparseGrid N g + ·)
  exact faureCorrectedSparseInterpolant_eq_of_eqOn_nodes ha hd _ _ (fun x hx => by simp only [Pi.sub_apply, h x hx])

noncomputable def faureBlendedReconstruction {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) :
    (faureCorrectedGridSites a ha hd N → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  (faureBlendedSparseLinear ha hd N).comp (extendFiniteSamples (faureCorrectedGridSites a ha hd N))

theorem faureBlendedReconstruction_samples {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (N : ℕ) (f : X d → ℂ) :
    faureBlendedReconstruction ha hd N (fun x => f x.val) = faureBlendedSparseInterpolant ha hd N f := by
  unfold faureBlendedReconstruction
  rw [LinearMap.comp_apply, faureBlendedSparseLinear_apply]
  exact faureBlendedSparseInterpolant_eq_of_eqOn_nodes ha hd _ _ (extendFiniteSamples_apply_mem _ f)

theorem memLp_faureBlendedSparseInterpolant {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (N : ℕ) (f : X d → ℂ) (p : ℝ≥0∞) : MemLp (faureBlendedSparseInterpolant ha hd N f) p volume :=
  ((trigSparseGrid_continuous_forall N f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
    (memLp_faureCorrectedSparseInterpolant ha hd N _ p)

/-- A common sample budget for the two higher-dimensional algorithms. -/
theorem exists_faureGridBudget {d a : ℕ} (ha : 0 < a) (hda : d ≤ 2 ^ a) (hd : 2 ≤ d) :
    ∃ C : ℕ, 0 < C ∧ ∀ N, (faureCorrectedGridSites a ha.ne' hda N).card ≤ C * (N + 1) ^ (d - 1) * 2 ^ N := by
  let K := 2 + (2 : ℝ) ^ (d + (d + 1) * (a - 1)) * (d : ℝ) * (2 * d + 2 : ℝ) ^ (d - 1) *
    (d + 2 : ℝ) * faureGlobalCostSeries d
  obtain ⟨C, hC⟩ := exists_nat_gt (max 1 K)
  have hC₀ : 0 < C := by exact_mod_cast ((zero_lt_one.trans_le (le_max_left _ _)).trans hC)
  refine ⟨C, hC₀, fun N => ?_⟩
  have h := faureCorrectedGridSites_card_le (N := N) ha hda hd
  have h' : ((faureCorrectedGridSites a ha.ne' hda N).card : ℝ) ≤ K * (N + 1) ^ (d - 1) * 2 ^ N := by
    refine h.trans_eq ?_
    unfold K
    ring
  have he := h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC.le)
      (by positivity)) (by positivity))
  exact_mod_cast he

private theorem inMixedSobolev_of_unit {d : ℕ} {p r : ℝ} (f : C(X d, ℂ))
    (hf : mixedSobolevNorm p r f ≤ 1) : InMixedSobolev p r f :=
  ⟨f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), hf.trans_lt ENNReal.one_lt_top⟩

/-- A power-logarithmic budget and actual finite reconstruction give the
corresponding upper order for the linear sampling numbers. -/
theorem exists_tensorSamplingNumber_upper {d : ℕ} {p r : ℝ} (hr : 0 ≤ r)
    {C : ℕ} (hC : 0 < C) (nodes : ℕ → Finset (X (d + 1)))
    (hbudget : ∀ N, (nodes N).card ≤ C * (N + 1) ^ d * 2 ^ N)
    (R : ∀ N : ℕ, (nodes N → ℂ) →ₗ[ℂ] (X (d + 1) → ℂ))
    (hR : ∀ N a, MemLp (R N a) (ENNReal.ofReal p) volume)
    {F : ℕ → (X (d + 1) → ℂ) → X (d + 1) → ℂ}
    (hF : ∀ N f, R N (fun x => f x.val) = F N f) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hrec : HaarRecoveryBoundAt p r B F) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ M : ℕ, max C 2 ≤ M →
      linearSamplingNumber (d + 1) M p r ≤ D * samplingRate d r M := by
  apply exists_linearSamplingNumber_upper_of_level_bounds hC hr hB
  intro N M hN
  apply linearSamplingNumber_le_of_finite_reconstruction p r (nodes N) ((hbudget N).trans hN) (R N) (hR N)
  intro f hf
  rw [hF]
  refine (hrec N f (inMixedSobolev_of_unit f hf)).trans ?_
  simpa only [mul_one] using mul_le_mul_right hf (B * recoveryDecay r N)

end SparseGridCertificate
