import SparseGridCertificate.DigitalCorrectionGlobalCost
import SparseGridCertificate.TensorSamplingOperator

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

theorem faureAverageTable_add {d a N : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (b : WhitneyBlock d)
    (f g : X d → ℂ) : faureAverageTable a ha hd N b (f + g) =
      faureAverageTable a ha hd N b f + faureAverageTable a ha hd N b g := by
  funext k
  simp [faureAverageTable, Finset.sum_add_distrib, mul_add]

theorem faureAverageTable_smul {d a N : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (b : WhitneyBlock d)
    (c : ℂ) (f : X d → ℂ) : faureAverageTable a ha hd N b (c • f) = c • faureAverageTable a ha hd N b f := by
  funext k
  simp [faureAverageTable, ← Finset.mul_sum, mul_left_comm]

private noncomputable def faureWhitneyCorrectionLinear {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (N : ℕ) : (X d → ℂ) →ₗ[ℂ] (X d → ℂ) where
  toFun := faureWhitneyCorrection a ha hd N
  map_add' f g := by
    funext x
    have he (b : WhitneyBlock d) : samplingBoxFilter N b (f + g) =
        samplingBoxFilter N b f + samplingBoxFilter N b g := funext (samplingBoxFilter_add N b f g)
    simp only [faureWhitneyCorrection, Pi.add_apply, he, faureAverageTable_add, haarBoxOfTable_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    have he (b : WhitneyBlock d) : samplingBoxFilter N b (c • f) = c • samplingBoxFilter N b f :=
      funext (samplingBoxFilter_smul N b c f)
    simp only [faureWhitneyCorrection, RingHom.id_apply, he, faureAverageTable_smul,
      haarBoxOfTable_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The higher-dimensional corrected interpolant as a linear operator. -/
noncomputable def faureCorrectedSparseLinear {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) :
    (X d → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  tensorSparseInterpolantLinear d N + (faureWhitneyCorrectionLinear ha hd N).comp
    (LinearMap.id - tensorSparseInterpolantLinear d N)

theorem faureCorrectedSparseLinear_apply {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) (f : X d → ℂ) :
    faureCorrectedSparseLinear ha hd N f = faureCorrectedSparseInterpolant a ha hd N f := by
  unfold faureCorrectedSparseLinear faureCorrectedSparseInterpolant
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    tensorSparseInterpolantLinear_apply]
  rfl

/-- Each corrected reconstruction depends only on the sites in the finite
Faure grid, including the sites used to form its sparse-grid residual. -/
theorem faureCorrectedSparseInterpolant_eq_of_eqOn_nodes {d a N : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (f g : X d → ℂ) (h : ∀ x ∈ faureCorrectedGridSites a ha hd N, f x = g x) :
    faureCorrectedSparseInterpolant a ha hd N f = faureCorrectedSparseInterpolant a ha hd N g := by
  letI : Fintype (FaureField a) := Fintype.ofFinite _
  have hS := tensorSparseInterpolant_eq_of_eqOn_nodes (N := N) f g (fun x hx => h x (Finset.mem_union_left _ hx))
  unfold faureCorrectedSparseInterpolant
  rw [hS]
  apply congrArg (tensorSparseInterpolant d N g + ·)
  funext x
  unfold faureWhitneyCorrection
  apply Finset.sum_congr rfl
  intro b hb
  apply congrArg (fun table => haarBoxOfTable N b table x)
  funext parent
  unfold faureAverageTable
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply samplingBoxFilter_eq_of_eqOn_stencilSites
  intro y hy
  have hym : y ∈ faureCorrectionSites a ha hd N := Finset.mem_biUnion.mpr
    ⟨b, hb, Finset.mem_biUnion.mpr ⟨parent, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hy⟩⟩⟩
  simp [h y (Finset.mem_union_right _ hym)]

/-- Sufficiently fine rectangular interpolation fixes all values read by
the corrected reconstruction. -/
theorem faureCorrectedSparseInterpolant_tensorInterpolant_same {d a N M : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (h : N ≤ M) (f : X d → ℂ) :
    faureCorrectedSparseInterpolant a ha hd N (tensorLeftEndpointInterpolant (fun _ => M) f) =
      faureCorrectedSparseInterpolant a ha hd N f := by
  apply faureCorrectedSparseInterpolant_eq_of_eqOn_nodes ha hd
  intro x hx
  unfold tensorLeftEndpointInterpolant
  congr 1
  funext i
  obtain ⟨k, hk⟩ := faureCorrectedGridSites_isDyadic ha hd hx i
  rw [hk]
  exact dyadicLeftEndpoint_fine_node h k

/-- Linear reconstruction of the corrected interpolant from its finite
data on the actual Faure grid. -/
noncomputable def faureReconstruction {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) :
    (faureCorrectedGridSites a ha hd N → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  (faureCorrectedSparseLinear ha hd N).comp (extendFiniteSamples (faureCorrectedGridSites a ha hd N))

theorem faureReconstruction_samples {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) (f : X d → ℂ) :
    faureReconstruction ha hd N (fun x => f x.val) = faureCorrectedSparseInterpolant a ha hd N f := by
  unfold faureReconstruction
  rw [LinearMap.comp_apply, faureCorrectedSparseLinear_apply]
  exact faureCorrectedSparseInterpolant_eq_of_eqOn_nodes ha hd _ _ (extendFiniteSamples_apply_mem _ f)

theorem memLp_faureCorrectedSparseInterpolant {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (N : ℕ) (f : X d → ℂ) (p : ℝ≥0∞) :
    MemLp (faureCorrectedSparseInterpolant a ha hd N f) p volume :=
  (memLp_tensorSparseInterpolant N f p).add (memLp_finsetSum _ fun _ hb =>
    memLp_haarBoxOfTable (mem_whitneyBlocks.mp hb) _ p)

end SparseGridCertificate
