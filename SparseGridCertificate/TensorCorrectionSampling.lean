import SparseGridCertificate.TensorRecovery
import SparseGridCertificate.TrigTensorSampling
import SparseGridCertificate.TensorCorrectionGridBudget

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The block filter followed by the table rule and the Haar stencil, all
as maps on functions. -/
private noncomputable def tensorCorrectionBlockLinear {d : ℕ} (Q : TensorCellQuadrature d)
    (N : ℕ) (b : WhitneyBlock (d + 1)) : (X d → ℂ) →ₗ[ℂ] (X d → ℂ) := by
  let F : (X d → ℂ) →ₗ[ℂ] (X d → ℂ) :=
    ⟨⟨samplingBoxFilter N b, fun f g => funext (samplingBoxFilter_add N b f g)⟩,
      fun c f => funext (samplingBoxFilter_smul N b c f)⟩
  let H : DyadicTable (b.shape N) →ₗ[ℂ] (X d → ℂ) :=
    ⟨⟨haarBoxOfTable N b, fun f g => funext (haarBoxOfTable_add N b f g)⟩,
      fun c f => funext (haarBoxOfTable_smul N b c f)⟩
  exact H.comp ((Q N b).comp F)

/-- The corrected sparse-grid rule is linear for every linear cell rule. -/
noncomputable def tensorCorrectedSparseLinear {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ) :
    (X d → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  tensorSparseInterpolantLinear (d + 1) N +
    (∑ b ∈ whitneyBlocks (d + 1) N, tensorCorrectionBlockLinear Q N b).comp
      (LinearMap.id - tensorSparseInterpolantLinear (d + 1) N)

theorem tensorCorrectedSparseLinear_apply {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ) (f : X d → ℂ) :
    tensorCorrectedSparseLinear Q N f = tensorCorrectedSparse Q N f := by
  funext x
  simp only [tensorCorrectedSparseLinear, tensorCorrectedSparse, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, tensorSparseInterpolantLinear_apply,
    Pi.add_apply, Finset.sum_apply]
  rfl

/-- The sample set of a tensor correction consists of the common sparse
grid together with the actual stencil evaluation sites. -/
noncomputable def tensorCorrectionGridSites {d : ℕ}
    (sites : ℕ → WhitneyBlock (d + 1) → Finset (X d)) (N : ℕ) : Finset (X d) :=
  tensorSparseGridNodes (d + 1) N ∪ (whitneyBlocks (d + 1) N).biUnion (sites N)

/-- The block stencil uses only the listed sites when evaluating the cell
rule on the filtered input. -/
def TensorQuadratureStencilAt {d : ℕ} (Q : TensorCellQuadrature d)
    (sites : ℕ → WhitneyBlock (d + 1) → Finset (X d)) : Prop :=
  ∀ N b, b ∈ whitneyBlocks (d + 1) N → ∀ f g : X d → ℂ,
    (∀ x ∈ sites N b, f x = g x) →
      Q N b (samplingBoxFilter N b f) = Q N b (samplingBoxFilter N b g)

theorem tensorCorrectedSparse_eq_of_eqOn_nodes {d : ℕ} (Q : TensorCellQuadrature d)
    (sites : ℕ → WhitneyBlock (d + 1) → Finset (X d)) (hQ : TensorQuadratureStencilAt Q sites)
    (N : ℕ) (f g : X d → ℂ) (h : ∀ x ∈ tensorCorrectionGridSites sites N, f x = g x) :
    tensorCorrectedSparse Q N f = tensorCorrectedSparse Q N g := by
  have hS := tensorSparseInterpolant_eq_of_eqOn_nodes (N := N) f g (fun x hx =>
    h x (Finset.mem_union_left _ hx))
  unfold tensorCorrectedSparse
  rw [hS]
  apply congrArg (tensorSparseInterpolant (d + 1) N g + ·)
  funext x
  apply Finset.sum_congr rfl
  intro b hb
  apply congrArg (fun t => haarBoxOfTable N b t x)
  apply hQ N b hb
  intro z hz
  simp only [Pi.sub_apply, h z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hz⟩))]

/-- Fine rectangular left-endpoint interpolation leaves every value
read by a correction on a common dyadic sampling grid unchanged. -/
theorem tensorCorrectedSparse_tensorInterpolant_same {d : ℕ}
    (Q : TensorCellQuadrature d) (sites : ℕ → WhitneyBlock (d + 1) → Finset (X d))
    (hQ : TensorQuadratureStencilAt Q sites)
    (hdyadic : ∀ N x, x ∈ tensorCorrectionGridSites sites N → ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k)
    (N M : ℕ) (hNM : N ≤ M) (f : X d → ℂ) :
    tensorCorrectedSparse Q N (tensorLeftEndpointInterpolant (fun _ => M) f) = tensorCorrectedSparse Q N f := by
  apply tensorCorrectedSparse_eq_of_eqOn_nodes Q sites hQ
  intro x hx
  unfold tensorLeftEndpointInterpolant
  congr 1
  funext i
  obtain ⟨k, hk⟩ := hdyadic N x hx i
  rw [hk]
  exact dyadicLeftEndpoint_fine_node hNM k

/-- The blended reconstruction for a general linear tensor cell rule. -/
noncomputable def tensorCorrectedBlend {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ)
    (f : X d → ℂ) : X d → ℂ :=
  trigSparseGrid N f + tensorCorrectedSparse Q N (f - trigSparseGrid N f)

noncomputable def tensorCorrectedBlendLinear {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ) :
    (X d → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  tensorTrigLinear (d + 1) N + (tensorCorrectedSparseLinear Q N).comp
    (LinearMap.id - tensorTrigLinear (d + 1) N)

theorem tensorCorrectedBlendLinear_apply {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ) (f : X d → ℂ) :
    tensorCorrectedBlendLinear Q N f = tensorCorrectedBlend Q N f := by
  simp only [tensorCorrectedBlendLinear, tensorCorrectedBlend, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, tensorCorrectedSparseLinear_apply]
  rfl

theorem tensorCorrectedBlend_eq_of_eqOn_nodes {d : ℕ} (Q : TensorCellQuadrature d)
    (sites : ℕ → WhitneyBlock (d + 1) → Finset (X d)) (hQ : TensorQuadratureStencilAt Q sites)
    (N : ℕ) (f g : X d → ℂ) (h : ∀ x ∈ tensorCorrectionGridSites sites N, f x = g x) :
    tensorCorrectedBlend Q N f = tensorCorrectedBlend Q N g := by
  have ht := trigSparseGrid_congr_tensorSparseGridNodes N f g (fun x hx => h x (Finset.mem_union_left _ hx))
  unfold tensorCorrectedBlend
  rw [ht]
  apply congrArg (trigSparseGrid N g + ·)
  exact tensorCorrectedSparse_eq_of_eqOn_nodes Q sites hQ N _ _
    (fun x hx => by simp only [Pi.sub_apply, h x hx])

theorem memLp_tensorCorrectedBlend {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ) (f : X d → ℂ) (p : ℝ≥0∞) :
    MemLp (tensorCorrectedBlend Q N f) p volume :=
  ((trigSparseGrid_continuous_forall N f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
    (memLp_tensorCorrectedSparse Q N _ p)

end SparseGridCertificate
