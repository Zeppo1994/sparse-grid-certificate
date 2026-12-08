import SparseGridCertificate.FaureSharedPieceEstimate
import SparseGridCertificate.TensorCorrectionSampling
import SparseGridCertificate.BlendedRecoveryAssembly
import SparseGridCertificate.Theorem20

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The common grid of the shared Faure correction and the blended rule. -/
noncomputable def faureSharedGridSites {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) (N : ℕ) :
    Finset (X d) :=
  tensorCorrectionGridSites (faureSharedGlobalCorrectionSites ha hd) N

theorem faureSharedGridSites_isDyadic {d a N : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a)
    {x : X d} (hx : x ∈ faureSharedGridSites ha hd N) : ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact tensorSparseGridNodes_isDyadic hx
  · obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.mp hx
    exact faureSharedGlobalCorrectionSites_isDyadic ha hd b (mem_whitneyBlocks.mp hb) hx

/-- The shared Faure correction has the manuscript's sample budget. -/
theorem exists_faureSharedGridBudget {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a) :
    ∃ C : ℕ, 0 < C ∧ ∀ N, (faureSharedGridSites ha.ne' hda N).card ≤ C * (N + 1) ^ d * 2 ^ N := by
  obtain ⟨C, hC, hb⟩ := exists_tensorCorrectionGridBudget hd (faureSharedGlobalCorrectionSites ha.ne' hda)
    (A := 2 ^ ((d + 1) + (d + 1 + 1) * (a - 1))) (fun N b hb => by
      have hv := mem_whitneyBlocks.mp hb
      simpa only [faureSharedGlobalCorrectionSites, dif_pos hv] using
        faureSharedGlobalBlockCorrectionSites_card_le_budget ha hda b hv)
  exact ⟨C, hC, fun N => by simpa only [Nat.add_sub_cancel, faureSharedGridSites, tensorCorrectionGridSites] using hb N⟩

/-- The shared global Faure rule on the original sparse-grid residual. -/
noncomputable def faureSharedHaar {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) (N : ℕ)
    (f : X d → ℂ) : X d → ℂ :=
  tensorCorrectedSparse (faureSharedGlobalCellQuadrature ha hd) N f

/-- The same shared global rule applied after trigonometric interpolation. -/
noncomputable def faureSharedBlended {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) (N : ℕ)
    (f : X d → ℂ) : X d → ℂ :=
  tensorCorrectedBlend (faureSharedGlobalCellQuadrature ha hd) N f

/-- The dimension extension of the Haar recovery theorem, with the
original rule that shares one global digital net at each exactness level. -/
theorem faureSharedHaarRecovery {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a)
    (hda : d + 1 ≤ 2 ^ a) {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C (faureSharedHaar ha.ne' hda) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨(ofReal_one_lt hp).le⟩
  let Q := faureSharedGlobalCellQuadrature ha.ne' hda
  let sites := faureSharedGlobalCorrectionSites ha.ne' hda
  obtain ⟨C, hC, hH⟩ := exists_torusTensorHaarFamily_finset_overlap_constant (d := d)
    (ofReal_one_lt hp) ENNReal.ofReal_ne_top
  have hmean (N : ℕ) (b : WhitneyBlock (d + 1)) (_ : b.Valid N) (f : X d → ℂ) (parent : DyadicIndex (b.shape N)) :
      Q N b f parent = sharedFaureParentMean ha.ne' hda b f parent := by
    change faureSharedGlobalAverageTable ha.ne' hda N b f parent = _
    simp only [faureSharedGlobalAverageTable, sharedFaureParentMean, one_div,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact exists_tensorHaarRecoveryBound_of_pieceEstimate hd hp hr hr₁ hC hH Q
    (fun σ hσ => ⟨_, by positivity, sharedFaurePieceQuadratureAt_of_parentMean ha hda Q hmean hσ⟩)
    (tensorCorrectedSparse_tensorInterpolant_same Q sites (faureSharedGlobalCellQuadrature_stencil ha.ne' hda)
      (fun N x hx => faureSharedGridSites_isDyadic ha.ne' hda hx))

/-- Corollary 22 for the higher-dimensional shared Faure reconstruction. -/
theorem faureSharedBlendedRecovery {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a)
    (hda : d + 1 ≤ 2 ^ a) {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C (faureSharedBlended ha.ne' hda) :=
  exists_blendedRecovery_of_residual hp hr (fun _ hs hs₁ => faureSharedHaarRecovery hd ha hda hp hs hs₁)
    (fun _ hs hsr => tensorTrigResidual hp hr hs hsr)

/-- Linear finite-data reconstruction for the shared Faure Haar rule. -/
noncomputable def faureSharedHaarReconstruction {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) (N : ℕ) :
    (faureSharedGridSites ha hd N → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  (tensorCorrectedSparseLinear (faureSharedGlobalCellQuadrature ha hd) N).comp
    (extendFiniteSamples (faureSharedGridSites ha hd N))

/-- Linear finite-data reconstruction for the shared Faure blended rule. -/
noncomputable def faureSharedBlendedReconstruction {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) (N : ℕ) :
    (faureSharedGridSites ha hd N → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  (tensorCorrectedBlendLinear (faureSharedGlobalCellQuadrature ha hd) N).comp
    (extendFiniteSamples (faureSharedGridSites ha hd N))

theorem faureSharedHaarReconstruction_samples {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) (N : ℕ) (f : X d → ℂ) :
    faureSharedHaarReconstruction ha hd N (fun x => f x.val) = faureSharedHaar ha hd N f := by
  rw [faureSharedHaarReconstruction, LinearMap.comp_apply, tensorCorrectedSparseLinear_apply, faureSharedHaar]
  exact tensorCorrectedSparse_eq_of_eqOn_nodes _ _ (faureSharedGlobalCellQuadrature_stencil ha hd) N _ _
    (extendFiniteSamples_apply_mem _ f)

theorem faureSharedBlendedReconstruction_samples {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) (N : ℕ) (f : X d → ℂ) :
    faureSharedBlendedReconstruction ha hd N (fun x => f x.val) = faureSharedBlended ha hd N f := by
  rw [faureSharedBlendedReconstruction, LinearMap.comp_apply, tensorCorrectedBlendLinear_apply, faureSharedBlended]
  exact tensorCorrectedBlend_eq_of_eqOn_nodes _ _ (faureSharedGlobalCellQuadrature_stencil ha hd) N _ _
    (extendFiniteSamples_apply_mem _ f)

/-- One common dyadic grid and the two linear rules on its sample values. -/
theorem faureSharedAlgorithms_common_dyadic_grid {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a) :
    ∃ C : ℕ, 0 < C ∧ ∀ N,
      (faureSharedGridSites ha.ne' hda N).card ≤ C * (N + 1) ^ d * 2 ^ N ∧
      (∀ x ∈ faureSharedGridSites ha.ne' hda N, ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k) ∧
      (∀ f : X d → ℂ, faureSharedHaarReconstruction ha.ne' hda N (fun x => f x.val) = faureSharedHaar ha.ne' hda N f) ∧
      (∀ f : X d → ℂ, faureSharedBlendedReconstruction ha.ne' hda N (fun x => f x.val) = faureSharedBlended ha.ne' hda N f) := by
  obtain ⟨C, hC, hb⟩ := exists_faureSharedGridBudget hd ha hda
  exact ⟨C, hC, fun N => ⟨hb N, fun _ hx => faureSharedGridSites_isDyadic ha.ne' hda hx,
    faureSharedHaarReconstruction_samples ha.ne' hda N, faureSharedBlendedReconstruction_samples ha.ne' hda N⟩⟩

set_option maxHeartbeats 600000 in
/-- The exact optimal sampling order, achieved by the shared Faure blended
rule over the full admissible range, in every dimension at least two. -/
theorem faureSharedOptimalSamplingRate {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) : TensorOptimalSamplingRate d p r := by
  have ha : 0 < d + 1 := Nat.succ_pos _
  have hda : d + 1 ≤ 2 ^ (d + 1) := (Nat.lt_two_pow_self (n := d + 1)).le
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((le_max_right _ _).trans hr.le)
  obtain ⟨C, hC, hb⟩ := exists_faureSharedGridBudget hd ha hda
  obtain ⟨B, hB, hrec⟩ := faureSharedBlendedRecovery hd ha hda hp hr
  have hR (N : ℕ) (f : faureSharedGridSites ha.ne' hda N → ℂ) :
      MemLp (faureSharedBlendedReconstruction ha.ne' hda N f) (ENNReal.ofReal p) volume := by
    rw [faureSharedBlendedReconstruction, LinearMap.comp_apply, tensorCorrectedBlendLinear_apply]
    exact memLp_tensorCorrectedBlend _ _ _ _
  apply tensorOptimalSamplingRate_of_upper hp.le hr₀
  obtain ⟨D, hD, hupper⟩ := exists_tensorSamplingNumber_upper (d := d) (p := p) (r := r)
    hr₀ hC (faureSharedGridSites ha.ne' hda) hb (faureSharedBlendedReconstruction ha.ne' hda)
    hR (faureSharedBlendedReconstruction_samples ha.ne' hda) hB hrec
  exact ⟨D, hD, max C 2, hupper⟩

end SparseGridCertificate
