import SparseGridCertificate.SamplingTensorExpansion
import SparseGridCertificate.TensorSamplingOperator
import SparseGridCertificate.TensorHaarSparseProjection

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section

private theorem coordinateSamplingPiece_preserves_dyadicNodeZero {d : ℕ}
    {i q : Fin d} (hiq : i ≠ q) (j w : ℕ)
    (g : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (k : Fin (2 ^ w)) (hx : x q = dyadicNode w k)
    (hg : ∀ y, y q = dyadicNode w k → g y = 0) :
    coordinateSamplingPiece i j g x = 0 := by
  have hz (m : ℕ) : coordinateInterpolant i m g x = 0 := by
    change g (Function.update x i (dyadicLeftEndpoint m (x i))) = 0
    apply hg
    simpa [Function.update_of_ne (Ne.symm hiq)] using hx
  cases j <;> simp [coordinateSamplingPiece, hz]

private theorem coordinateSamplingPieceList_zero_at_node {d : ℕ} (is : List (Fin d))
    (v w : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (q : Fin d) (k : Fin (2 ^ w q)) (x : UnitAddTorus (Fin d))
    (hx : x q = dyadicNode (w q) k) (hq : q ∈ is) (hbad : w q < v q) :
    coordinateSamplingPieceList is v f x = 0 := by
  induction is generalizing x with
  | nil => simp at hq
  | cons i is ih =>
    change coordinateSamplingPiece i (v i) (coordinateSamplingPieceList is v f) x = 0
    by_cases hi : i = q
    · subst i
      exact coordinateSamplingPiece_eq_zero_of_node_lt q hbad _ x k hx
    · have hq' : q ∈ is := by simpa [Ne.symm hi] using hq
      apply coordinateSamplingPiece_preserves_dyadicNodeZero hi (v i) (w q)
        (coordinateSamplingPieceList is v f) x k hx
      intro y hy
      exact ih y hy hq'

/-- The dyadic sparse interpolant reproduces all samples on the sparse grid. -/
theorem tensorSparseInterpolant_apply_node {d N : ℕ}
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (hx : x ∈ tensorSparseGridNodes d N) : tensorSparseInterpolant d N f x = f x := by
  obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
  have hwN : ∑ i, w i ≤ N := (mem_tensorSparseLevels_iff_sum_le w).mp hw
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxw
  let rect := Fintype.piFinset (fun i : Fin d => Finset.range (w i + 1))
  have hrect : rect ⊆ tensorSparseLevels d N := by
    intro v hv
    have hvw : ∀ i, v i ≤ w i := by
      intro i
      have := (Fintype.mem_piFinset.mp hv) i
      simp only [Finset.mem_range] at this
      omega
    apply (mem_tensorSparseLevels_iff_sum_le v).mpr
    exact (Finset.sum_le_sum (fun i _ => hvw i)).trans hwN
  have hsum : (∑ v ∈ tensorSparseLevels d N,
      coordinateSamplingPieceList (List.finRange d) v f (tensorDyadicNode w k)) =
      ∑ v ∈ rect, coordinateSamplingPieceList (List.finRange d) v f (tensorDyadicNode w k) := by
    apply (Finset.sum_subset hrect ?_).symm
    intro v hv hvrect
    have hvw : ¬ ∀ i, v i ≤ w i := by
      intro h
      apply hvrect
      apply Fintype.mem_piFinset.mpr
      intro i
      simp only [Finset.mem_range]
      have hi := h i
      omega
    obtain ⟨q, hq⟩ := not_forall.mp hvw
    apply coordinateSamplingPieceList_zero_at_node (List.finRange d) v w f q (k q)
      (tensorDyadicNode w k) rfl (List.mem_finRange q)
    omega
  change (∑ v ∈ tensorSparseLevels d N, coordinateSamplingPieceList (List.finRange d) v f) (tensorDyadicNode w k) = _
  rw [Finset.sum_apply, hsum]
  have htel := congrFun (sum_coordinateSamplingPieceList_piFinset_eq_tensorInterpolant w f) (tensorDyadicNode w k)
  simp only [Finset.sum_apply] at htel
  rw [htel, tensorLeftEndpointInterpolant_apply_node]

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus Set
open scoped ENNReal TorusHaar Classical
noncomputable section

/-- A dyadic table that vanishes almost everywhere vanishes pointwise, since
every half-open tensor cell has positive measure. -/
theorem dyadicTableFunction_eq_zero_of_ae {d : ℕ} {shape : Fin d → ℕ}
    (a : DyadicTable shape) (h : dyadicTableFunction a =ᵐ[volume] (0 : UnitAddTorus (Fin d) → ℂ)) :
    dyadicTableFunction a = 0 := by
  have hz : (volume : Measure (UnitAddTorus (Fin d))) {x | dyadicTableFunction a x ≠ 0} = 0 := by
    apply ae_iff.mp
    filter_upwards [h] with x hx
    exact hx
  have ha (k : DyadicIndex shape) : a k = 0 := by
    by_contra hk
    let cell := Set.pi Set.univ (fun i => torusDyadicCell (shape i) (k i))
    have hs : cell ⊆ {x | dyadicTableFunction a x ≠ 0} := by
      intro x hx
      have hidx : (fun i => dyadicCellIndex (shape i) (x i)) = k := by
        funext i
        exact (mem_cell_iff shape k x).mp hx i
      simpa only [Set.mem_setOf_eq, dyadicTableFunction, hidx] using hk
    have hm : (volume : Measure (UnitAddTorus (Fin d))) cell = 0 := measure_mono_null hs hz
    rw [volume_tensorDyadicCell] at hm
    exact (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))) hm
  funext x
  exact ha _

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
noncomputable section

/-- A coarse dyadic table is constant on every finer tensor cell. -/
theorem dyadicTableFunction_eq_at_fine_node {d : ℕ} {coarse fine : Fin d → ℕ}
    (hcf : ∀ i, coarse i ≤ fine i) (a : DyadicTable coarse) (x : UnitAddTorus (Fin d)) :
    dyadicTableFunction a x = dyadicTableFunction a
      (tensorDyadicNode fine (fun i => dyadicCellIndex (fine i) (x i))) := by
  unfold dyadicTableFunction
  apply congrArg a
  funext i
  apply Fin.ext
  change dyadicCellNumber (coarse i) (x i) =
    dyadicCellNumber (coarse i) (dyadicNode (fine i) (dyadicCellIndex (fine i) (x i)))
  rw [dyadicCellNumber_coarsen (hcf i), dyadicCellNumber_node_coarsen (hcf i)]
  rfl

/-- Every sparse interpolant is one finite table on the common level-N grid. -/
theorem tensorSparseInterpolant_eq_fine_table {d N : ℕ} (f : UnitAddTorus (Fin d) → ℂ) :
    tensorSparseInterpolant d N f = dyadicTableFunction
      (fun k : DyadicIndex (fun _ : Fin d => N) => tensorSparseInterpolant d N f
        (tensorDyadicNode (fun _ : Fin d => N) k)) := by
  funext x
  change tensorSparseInterpolant d N f x = tensorSparseInterpolant d N f
    (tensorDyadicNode (fun _ : Fin d => N) (fun i => dyadicCellIndex N (x i)))
  simp only [tensorSparseInterpolant, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro v hv
  have hvN : ∑ i, v i ≤ N := (mem_tensorSparseLevels_iff_sum_le v).mp hv
  have hvi (i : Fin d) : v i ≤ N :=
    (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => Nat.zero_le (v j))
      (Finset.mem_univ i)).trans hvN
  rw [tensorSamplingPieceList_eq_dyadicTableFunction]
  exact dyadicTableFunction_eq_at_fine_node hvi _ x

/-- Sparse interpolants are determined pointwise by their Lp equivalence class. -/
theorem tensorSparseInterpolant_eq_zero_of_ae {d N : ℕ} (f : UnitAddTorus (Fin d) → ℂ)
    (h : tensorSparseInterpolant d N f =ᵐ[volume] (0 : UnitAddTorus (Fin d) → ℂ)) :
    tensorSparseInterpolant d N f = 0 := by
  rw [tensorSparseInterpolant_eq_fine_table] at h ⊢
  exact dyadicTableFunction_eq_zero_of_ae _ h

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
noncomputable section

/-- The sparse interpolant, as a linear map from actual grid data into Lp. -/
def tensorSparseSampleReconstruction (d N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (tensorSparseGridNodes (d + 1) N → ℂ) →ₗ[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) where
  toFun a := tensorSparseInterpolantLp N (extendFiniteSamples _ a)
  map_add' a b := by
    apply Lp.ext
    have hf : tensorSparseInterpolant (d + 1) N (extendFiniteSamples _ (a + b)) =
        tensorSparseInterpolant (d + 1) N (extendFiniteSamples _ a) +
          tensorSparseInterpolant (d + 1) N (extendFiniteSamples _ b) := by
      simpa only [LinearMap.comp_apply, tensorSparseInterpolantLinear_apply] using
        map_add ((tensorSparseInterpolantLinear (d + 1) N).comp
          (extendFiniteSamples (tensorSparseGridNodes (d + 1) N))) a b
    filter_upwards [tensorSparseInterpolantLp_ae (p := p) N (extendFiniteSamples _ (a + b)),
      tensorSparseInterpolantLp_ae (p := p) N (extendFiniteSamples _ a),
      tensorSparseInterpolantLp_ae (p := p) N (extendFiniteSamples _ b),
      Lp.coeFn_add (tensorSparseInterpolantLp (p := p) N (extendFiniteSamples _ a))
        (tensorSparseInterpolantLp N (extendFiniteSamples _ b))] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    exact congrFun hf x
  map_smul' c a := by
    apply Lp.ext
    have hf : tensorSparseInterpolant (d + 1) N (extendFiniteSamples _ (c • a)) =
        c • tensorSparseInterpolant (d + 1) N (extendFiniteSamples _ a) := by
      simpa only [LinearMap.comp_apply, tensorSparseInterpolantLinear_apply] using
        map_smul ((tensorSparseInterpolantLinear (d + 1) N).comp
          (extendFiniteSamples (tensorSparseGridNodes (d + 1) N))) c a
    filter_upwards [tensorSparseInterpolantLp_ae (p := p) N (extendFiniteSamples _ (c • a)),
      tensorSparseInterpolantLp_ae (p := p) N (extendFiniteSamples _ a),
      Lp.coeFn_smul c (tensorSparseInterpolantLp (p := p) N (extendFiniteSamples _ a))] with x h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₁, h₃, Pi.smul_apply, h₂]
    exact congrFun hf x

/-- Distinct sparse-grid data give distinct Lp interpolants. -/
theorem tensorSparseSampleReconstruction_injective (d N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (tensorSparseSampleReconstruction d N p) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  have hz : tensorSparseInterpolant (d + 1) N (extendFiniteSamples _ a) =ᵐ[volume]
      (0 : UnitAddTorus (Fin (d + 1)) → ℂ) := by
    have h := (tensorSparseInterpolantLp_ae (p := p) N (extendFiniteSamples _ a)).symm
    change tensorSparseInterpolantLp (p := p) N (extendFiniteSamples _ a) = 0 at ha
    rw [ha] at h
    exact h.trans (Lp.coeFn_zero ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
  have he := tensorSparseInterpolant_eq_zero_of_ae _ hz
  funext z
  have hh := tensorSparseInterpolant_apply_node (extendFiniteSamples (tensorSparseGridNodes (d + 1) N) a) z.val z.property
  rw [he] at hh
  simpa [extendFiniteSamples, z.property] using hh.symm

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
noncomputable section

/-- Independent nodal data embed in the range of the actual hyperbolic Haar
projection. -/
def tensorSparseSampleReconstructionToHaar (d N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) : (tensorSparseGridNodes (d + 1) N → ℂ) →ₗ[ℂ]
      (torusHyperbolicHaarProjection (d := d) hp N).toLinearMap.range :=
  LinearMap.codRestrict _ (tensorSparseSampleReconstruction d N p) (fun a => by
    refine ⟨tensorSparseSampleReconstruction d N p a, ?_⟩
    exact torusHyperbolicHaarProjection_fixes_sparseInterpolant hp N (extendFiniteSamples _ a))

theorem tensorSparseSampleReconstructionToHaar_injective (d N : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Function.Injective (tensorSparseSampleReconstructionToHaar d N p hp) := by
  intro a b hab
  apply tensorSparseSampleReconstruction_injective d N p
  exact congrArg Subtype.val hab

/-- The rank of the hyperbolic Haar projection is at least the number of
sparse-grid nodes. -/
theorem card_tensorSparseGridNodes_le_rank_hyperbolicHaar (d N : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ((tensorSparseGridNodes (d + 1) N).card : Cardinal) ≤
      Module.rank ℂ (torusHyperbolicHaarProjection (d := d) hp N).toLinearMap.range := by
  have h := LinearMap.rank_le_of_injective (tensorSparseSampleReconstructionToHaar d N p hp)
    (tensorSparseSampleReconstructionToHaar_injective d N p hp)
  rw [← Module.finrank_eq_rank ℂ (tensorSparseGridNodes (d + 1) N → ℂ),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  exact h

end
end SparseGridCertificate
