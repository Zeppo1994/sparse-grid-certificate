import SparseGridCertificate.TensorHaarBox
import SparseGridCertificate.FaureRecoveryOperator

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- The table of quadrature values over a block's actual parent cells. -/
abbrev TensorCellQuadrature (d : ℕ) :=
  ∀ (N : ℕ) (b : WhitneyBlock (d + 1)), (X d → ℂ) →ₗ[ℂ] DyadicTable (b.shape N)

/-- The existing Faure net average as a table-valued linear map. -/
noncomputable def faureCellQuadrature {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) : TensorCellQuadrature d :=
  fun N b => ⟨⟨faureAverageTable a ha hd N b, faureAverageTable_add ha hd b⟩, faureAverageTable_smul ha hd b⟩

/-- Correction of the original sparse-grid residual with the specified
finite cell rule. -/
noncomputable def tensorCorrectedSparse {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ) (f : X d → ℂ) : X d → ℂ :=
  tensorSparseInterpolant (d + 1) N f + fun x =>
    ∑ b ∈ whitneyBlocks (d + 1) N, haarBoxOfTable N b
      (Q N b (samplingBoxFilter N b (f - tensorSparseInterpolant (d + 1) N f))) x

theorem tensorCorrectedSparse_faure {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) (N : ℕ) (f : X d → ℂ) :
    tensorCorrectedSparse (faureCellQuadrature ha hd) N f = faureCorrectedSparseInterpolant a ha hd N f := rfl

/-- The finite tensor sampling sum, and its exact truncation at total level N. -/
noncomputable def tensorSamplingPartialSum {d : ℕ} (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) : X d → ℂ :=
  ∑ v ∈ s, coordinateSamplingPieceList (List.finRange (d + 1)) v f

def tensorSamplingTailLevels {d : ℕ} (N : ℕ) (s : Finset (Fin (d + 1) → ℕ)) : Finset (Fin (d + 1) → ℕ) :=
  s.filter (fun v => N < ∑ i, v i)

/-- Exact sparse-grid residual on every finite sampling expansion. -/
theorem tensorSamplingPartialSum_residual_eq {d : ℕ} (N : ℕ) (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) :
    tensorSamplingPartialSum s f - tensorSparseInterpolant (d + 1) N (tensorSamplingPartialSum s f) =
      tensorSamplingPartialSum (tensorSamplingTailLevels N s) f := by
  have h := tensorSparseInterpolant_filter_partialSum (d := d + 1) (N := N) s f
  unfold tensorSamplingPartialSum tensorSamplingTailLevels
  rw [h, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hv' : (∑ i, v i) ≤ N
  · rw [ite_eq_left hv', ite_eq_right (not_lt.mpr hv'), sub_self]
  · rw [ite_eq_right hv', ite_eq_left (lt_of_not_ge hv'), sub_zero]

private theorem tensorSamplingPartialSum_block_residual_eq {d : ℕ} {N : ℕ} {b : WhitneyBlock (d + 1)}
    (hb : b.Valid N) (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) :
    samplingBoxFilter N b (tensorSamplingPartialSum s f - tensorSparseInterpolant (d + 1) N (tensorSamplingPartialSum s f)) =
      tensorSamplingPartialSum ((tensorSamplingTailLevels N s).filter (b.SamplingBoxInterval N)) f := by
  funext x
  have h := samplingBoxFilter_tensorPiecePartialSum_residual hb s f x
  unfold tensorSamplingPartialSum tensorSamplingTailLevels
  rw [h, Finset.filter_filter, Finset.sum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : N < ∑ i, v i <;> by_cases hw : b.SamplingBoxInterval N v <;> simp [hv, hw]

/-- The true normalized integral is subtracted at the same parent cell
as its quadrature estimate. -/
noncomputable def tensorQuadratureErrorTable {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ)
    (b : WhitneyBlock (d + 1)) (f : X d → ℂ) : DyadicTable (b.shape N) :=
  Q N b f - exactTensorDyadicTable (b.shape N) f

noncomputable def tensorQuadratureErrorFunction {d : ℕ} (Q : TensorCellQuadrature d) (N : ℕ)
    (b : WhitneyBlock (d + 1)) (f : X d → ℂ) : X d → ℂ :=
  dyadicTableFunction (tensorQuadratureErrorTable Q N b f)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The canonical Lp representative of the finite step sampling piece. -/
noncomputable def tensorSamplingPieceLp (v : Fin (d + 1) → ℕ) (f : X d → ℂ) : H d p :=
  dyadicTableLp (tensorSamplingPieceTable v f) p

theorem tensorSamplingPieceLp_ae_eq (v : Fin (d + 1) → ℕ) (f : X d → ℂ) :
    tensorSamplingPieceLp (p := p) v f =ᵐ[volume] coordinateSamplingPieceList (List.finRange (d + 1)) v f := by
  rw [tensorSamplingPieceList_eq_dyadicTableFunction]
  exact dyadicTableLp_ae_eq _ _

private theorem integrable_tensorSamplingPiece (v : Fin (d + 1) → ℕ) (f : X d → ℂ) :
    Integrable (coordinateSamplingPieceList (List.finRange (d + 1)) v f) volume := by
  rw [tensorSamplingPieceList_eq_dyadicTableFunction]
  exact memLp_one_iff_integrable.mp (memLp_dyadicTableFunction _ 1)

theorem tensorCellAverage_tensorSamplingPartialSum (j : Fin (d + 1) → ℕ)
    (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) (x : X d) :
    tensorCellAverage j (tensorSamplingPartialSum s f) x =
      ∑ v ∈ s, tensorCellAverage j (coordinateSamplingPieceList (List.finRange (d + 1)) v f) x := by
  unfold tensorCellAverage tensorSamplingPartialSum
  exact average_finsetSum (fun v _ => (integrable_tensorSamplingPiece v f).integrableOn)

/-- The block table of true means gives the same projection as applying
the genuine Haar block to each of the selected sampling pieces. -/
theorem tensor_exact_block_correction_ae (hp : p ≠ ∞) {N : ℕ} {b : WhitneyBlock (d + 1)} (hb : b.Valid N)
    (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) :
    let t := s.filter (b.SamplingBoxInterval N)
    haarBoxOfTable N b (exactTensorDyadicTable (b.shape N) (tensorSamplingPartialSum t f)) =ᵐ[volume]
      ⇑(∑ v ∈ t, ∑ u ∈ tensorHaarLevelBox N b,
        torusTensorHaarProjection hp (List.finRange (d + 1)) u (tensorSamplingPieceLp v f)) := by
  let t := s.filter (b.SamplingBoxInterval N)
  let U := tensorSamplingPartialSum t f
  have hUF : U = fun x => ∑ v ∈ t, coordinateSamplingPieceList (List.finRange (d + 1)) v f x := by
    funext x
    simp only [U, tensorSamplingPartialSum, Finset.sum_apply]
  have hU : Integrable U volume := hUF ▸ integrable_finsetSum _ (fun v _ => integrable_tensorSamplingPiece v f)
  let A := exactTensorDyadicTable (b.shape N) U
  let J (mask : Fin (d + 1) → Bool) (i : Fin (d + 1)) :=
    if mask i then b.haarLower N i - 1 else b.haarUpper N i
  let M (mask : Fin (d + 1) → Bool) := ∀ i, mask i = true → 0 < b.haarLower N i
  have hJ (mask : Fin (d + 1) → Bool) (i : Fin (d + 1)) : J mask i ≤ b.shape N i := by
    have he := b.haarEnd_bounds hb i
    unfold J
    split_ifs
    · exact (Nat.sub_le _ _).trans (he.1.trans he.2)
    · exact he.2
  let P (v : Fin (d + 1) → ℕ) := ∑ u ∈ tensorHaarLevelBox N b,
    torusTensorHaarProjection hp (List.finRange (d + 1)) u (tensorSamplingPieceLp v f)
  have hP (v : Fin (d + 1) → ℕ) (hv : v ∈ t) : (P v : X d → ℂ) =ᵐ[volume]
      fun x => ∑ mask : Fin (d + 1) → Bool, if M mask then
        stencilSign mask * tensorCellAverage (J mask) (coordinateSamplingPieceList (List.finRange (d + 1)) v f) x else 0 := by
    have hs := b.shape_le_of_samplingBoxInterval hb (Finset.mem_filter.mp hv).2
    rw [tensorSamplingPieceList_eq_dyadicTableFunction]
    exact torusTensorHaarProjection_box_table_ae hp hb (fun i => (b.haarEnd_bounds hb i).2.trans (hs i)) _
  have he (x : X d) : haarBoxOfTable N b A x =
      ∑ v ∈ t, ∑ mask : Fin (d + 1) → Bool, if M mask then
        stencilSign mask * tensorCellAverage (J mask) (coordinateSamplingPieceList (List.finRange (d + 1)) v f) x else 0 := by
    unfold haarBoxOfTable
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro mask _
    by_cases hm : M mask
    · rw [ite_eq_left (show ∀ i, mask i = true → 0 < b.haarLower N i from hm)]
      simp only [hm, ite_true]
      change stencilSign mask * averageDyadicTable (J mask) A x = _
      rw [← tensorCellAverage_stepTable _ _ (hJ mask), tensorCellAverage_exactTensorDyadicTable _ _ (hJ mask) _ hU,
        tensorCellAverage_tensorSamplingPartialSum, Finset.mul_sum]
    · rw [ite_eq_right (show ¬ ∀ i, mask i = true → 0 < b.haarLower N i from hm)]
      simp only [hm, ite_false, Finset.sum_const_zero]
  let G (v : Fin (d + 1) → ℕ) (x : X d) :=
    ∑ mask : Fin (d + 1) → Bool, if M mask then
      stencilSign mask * tensorCellAverage (J mask) (coordinateSamplingPieceList (List.finRange (d + 1)) v f) x else 0
  have heq : haarBoxOfTable N b A = ∑ v ∈ t, G v := by
    funext x
    rw [Finset.sum_apply]
    exact he x
  change haarBoxOfTable N b A =ᵐ[volume] ⇑(∑ v ∈ t, P v)
  rw [heq]
  exact (eventuallyEq_sum hP).symm.trans (Lp.coeFn_finsetSum _ _).symm

/-- The implemented finite stencil is precisely the Haar box of the step
table of cell values. -/
theorem tensor_haarBoxOfTable_ae_projection (hp : p ≠ ∞) {N : ℕ} {b : WhitneyBlock (d + 1)}
    (hb : b.Valid N) (a : DyadicTable (b.shape N)) :
    haarBoxOfTable N b a =ᵐ[volume]
      ⇑(∑ u ∈ tensorHaarLevelBox N b,
        torusTensorHaarProjection hp (List.finRange (d + 1)) u (dyadicTableLp a p)) := by
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_)
    (torusTensorHaarProjection_box_table_ae hp hb (fun i => (b.haarEnd_bounds hb i).2) a).symm
  intro x
  unfold haarBoxOfTable
  apply Finset.sum_congr rfl
  intro mask _
  split_ifs with h
  · let J (i : Fin (d + 1)) := if mask i then b.haarLower N i - 1 else b.haarUpper N i
    have hJ (i : Fin (d + 1)) : J i ≤ b.shape N i := by
      have he := b.haarEnd_bounds hb i
      unfold J
      split_ifs
      · exact (Nat.sub_le _ _).trans (he.1.trans he.2)
      · exact he.2
    apply congrArg (stencilSign mask * ·)
    exact averageDyadicTable_eq_setAverage J hJ a x
  · rfl

/-- Sum of selected tensor Haar projections for a finite input family. -/
noncomputable def tensorTorusHaarFamily (hp : p ≠ ∞) {I : Type*} (s : Finset I)
    (U : I → Finset (Fin (d + 1) → ℕ)) (F : I → H d p) : H d p :=
  ∑ i ∈ s, ∑ u ∈ U i, torusTensorHaarProjection hp (List.finRange (d + 1)) u (F i)

/-- The part of the finite residual discarded by the ideal block correction. -/
noncomputable def tensorNearResidual (hp : p ≠ ∞) (N : ℕ) (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) : H d p :=
  tensorTorusHaarFamily hp s (tensorNearHaarLevels N) (fun v => tensorSamplingPieceLp v f)

/-- The projected net error on the actual finite sample tables. -/
noncomputable def tensorProjectedQuadratureError (hp : p ≠ ∞) (Q : TensorCellQuadrature d) (N : ℕ)
    (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) : H d p :=
  tensorTorusHaarFamily hp (whitneyBlocks (d + 1) N) (tensorHaarLevelBox N)
    (fun b => dyadicTableLp (tensorQuadratureErrorTable Q N b
      (tensorSamplingPartialSum (s.filter (b.SamplingBoxInterval N)) f)) p)

/-- The finite residual identity for the actual corrected operator in any
number of variables. -/
theorem tensorCorrectionError_ae (hp : p ≠ ∞) (Q : TensorCellQuadrature d) (N : ℕ)
    (sources : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) :
    let g := tensorSamplingPartialSum sources f
    let s := tensorSamplingTailLevels N sources
    g - tensorCorrectedSparse Q N g =ᵐ[volume]
      ⇑(tensorNearResidual (p := p) hp N s f - tensorProjectedQuadratureError hp Q N s f) := by
  let g := tensorSamplingPartialSum sources f
  let s := tensorSamplingTailLevels N sources
  let W := whitneyBlocks (d + 1) N
  let F (b : WhitneyBlock (d + 1)) := tensorSamplingPartialSum (s.filter (b.SamplingBoxInterval N)) f
  let Net (b : WhitneyBlock (d + 1)) := haarBoxOfTable N b (Q N b (F b))
  let Mean (b : WhitneyBlock (d + 1)) := haarBoxOfTable N b (exactTensorDyadicTable (b.shape N) (F b))
  let Err (b : WhitneyBlock (d + 1)) := haarBoxOfTable N b (tensorQuadratureErrorTable Q N b (F b))
  let Near := tensorNearResidual (p := p) hp N s f
  let Quad := tensorProjectedQuadratureError (p := p) hp Q N s f
  let HJ (u : Fin (d + 1) → ℕ) := torusTensorHaarProjection (p := p) hp (List.finRange (d + 1)) u
  let Far (b : WhitneyBlock (d + 1)) : H d p :=
    ∑ v ∈ s.filter (b.SamplingBoxInterval N), ∑ u ∈ tensorHaarLevelBox N b, HJ u (tensorSamplingPieceLp v f)
  have he (b : WhitneyBlock (d + 1)) (x : X d) : Net b x = Mean b x + Err b x := by
    change Net b x = Mean b x + haarBoxOfTable N b (_ - _) x
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, haarBoxOfTable_add, haarBoxOfTable_smul]
    change Net b x = Mean b x + (Net b x + (-1 : ℂ) * Mean b x)
    ring
  have hQ (b : WhitneyBlock (d + 1)) (hb : b ∈ W) :
      Err b =ᵐ[volume] ⇑(∑ u ∈ tensorHaarLevelBox N b, HJ u (dyadicTableLp (tensorQuadratureErrorTable Q N b (F b)) p)) :=
    tensor_haarBoxOfTable_ae_projection hp (mem_whitneyBlocks.mp hb) _
  have hA (b : WhitneyBlock (d + 1)) (hb : b ∈ W) : Mean b =ᵐ[volume] Far b :=
    tensor_exact_block_correction_ae hp (mem_whitneyBlocks.mp hb) s f
  have hpartition := tensor_residual_partition (N := N) s (fun v hv => (Finset.mem_filter.mp hv).2)
    (fun v u => HJ u (tensorSamplingPieceLp v f))
  have hn : (∑ v ∈ s, tensorSamplingPieceLp (p := p) v f) = Near + ∑ b ∈ W, Far b := by
    have heq (v : Fin (d + 1) → ℕ) : ∑ u ∈ tensorHaarLevelsBelow v, HJ u (tensorSamplingPieceLp (p := p) v f) =
        tensorSamplingPieceLp (p := p) v f := sum_torusTensorHaarProjection_table hp v _
    simpa only [heq, Near, W, Far, tensorNearResidual, tensorTorusHaarFamily] using hpartition
  have hu : tensorSamplingPartialSum s f =ᵐ[volume] ⇑(∑ v ∈ s, tensorSamplingPieceLp (p := p) v f) := by
    exact (eventuallyEq_sum (fun v _ => (tensorSamplingPieceLp_ae_eq (p := p) v f).symm)).trans
      (Lp.coeFn_finsetSum _ _).symm
  rw [← tensorSamplingPartialSum_residual_eq, hn] at hu
  have hG : g - tensorCorrectedSparse Q N g = g - tensorSparseInterpolant (d + 1) N g - ∑ b ∈ W, Net b := by
    funext x
    unfold tensorCorrectedSparse
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
    have heq : (∑ b ∈ W, haarBoxOfTable N b
        (Q N b (samplingBoxFilter N b (g - tensorSparseInterpolant (d + 1) N g))) x) = ∑ b ∈ W, Net b x := by
      exact Finset.sum_congr rfl fun b hb => by
        rw [tensorSamplingPartialSum_block_residual_eq (mem_whitneyBlocks.mp hb)]
    rw [heq]
    abel
  change (g - tensorCorrectedSparse Q N g) =ᵐ[volume] ⇑(Near - Quad)
  rw [hG]
  have hfarsum := eventuallyEq_sum hA
  have hquadsum := eventuallyEq_sum hQ
  have hcoeFar := Lp.coeFn_finsetSum W Far
  have hcoeNear := Lp.coeFn_add Near (∑ b ∈ W, Far b)
  have hcoeQuad := Lp.coeFn_finsetSum W (fun b => ∑ u ∈ tensorHaarLevelBox N b,
    HJ u (dyadicTableLp (tensorQuadratureErrorTable Q N b (F b)) p))
  have hcoeSub := Lp.coeFn_sub Near Quad
  filter_upwards [hu, hfarsum, hquadsum, hcoeFar, hcoeNear, hcoeQuad, hcoeSub] with x hx h1 h2 h3 h4 h5 h6
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hx h1 h2 h3 h4 h5 h6 ⊢
  have hNet : (∑ b ∈ W, Net b x) = (∑ b ∈ W, Mean b x) + (∑ b ∈ W, Err b x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => he b x)
  change Quad x = _ at h5
  rw [hNet, h1, h2, ← h3, ← h5, hx, h4, h6]
  abel

end SparseGridCertificate
