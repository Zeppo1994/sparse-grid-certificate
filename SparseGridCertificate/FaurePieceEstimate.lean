import SparseGridCertificate.TensorQuadratureAnalysis
import SparseGridCertificate.DigitalCorrectionQuadratureActual

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private theorem faureDyadicRefinement_sum {d N : ℕ} (b : WhitneyBlock (d + 1)) (hb : b.Valid N)
    (v : Fin (d + 1) → ℕ) (hv : ∀ i, b.shape N i ≤ v i) :
    ∑ i, v i = (∑ i, b.shape N i) + ∑ i, (v i - b.shape N i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (Nat.add_sub_of_le (hv i)).symm

private theorem exists_faureFineSamplingTable {d N : ℕ} (b : WhitneyBlock (d + 1))
    (v : Fin (d + 1) → ℕ) (hv : ∀ i, b.shape N i ≤ v i) (f : X d → ℂ) :
    ∃ T : DyadicTable (fun i => b.shape N i + (v i - b.shape N i)),
      dyadicTableFunction T = coordinateSamplingPieceList (List.finRange (d + 1)) v f := by
  have he : (fun i => b.shape N i + (v i - b.shape N i)) = v :=
    funext fun i => Nat.add_sub_of_le (hv i)
  rw [he, tensorSamplingPieceList_eq_dyadicTableFunction]
  exact ⟨_, rfl⟩

/-- The actual rounded Faure average has the required finer-cell estimate
for every selected tensor sampling piece, including arbitrarily fine levels. -/
theorem faurePiece_quadrature_fine {d a N : ℕ} (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a)
    (b : WhitneyBlock (d + 1)) (hb : b.Valid N) (v : Fin (d + 1) → ℕ) (hv : b.SamplingBoxInterval N v)
    (hfiner : b.exactnessLevel N < ∑ i, v i) (f : X d → ℂ) (x : X d) {sigma : ℝ} (hsigma : 1 < sigma) :
    ‖tensorQuadratureErrorFunction (faureCellQuadrature ha.ne' hda) N b
      (coordinateSamplingPieceList (List.finRange (d + 1)) v f) x‖ ≤
      2 * ((2 : ℝ) ^ ((∑ i, v i) - b.exactnessLevel N)) ^ sigma⁻¹ *
        (((2 : ℝ) ^ (d + 1 : ℕ)) ^ sigma⁻¹ * dyadicCellPowerMean (b.shape N)
          (coordinateSamplingPieceList (List.finRange (d + 1)) v f) sigma x) := by
  letI : Fintype (FaureField a) := Fintype.ofFinite _
  let shape := b.shape N
  let ell (i : Fin (d + 1)) := v i - shape i
  let n := b.refinement N
  let m := faurePolynomialDegree (d + 1) a n
  let parent : DyadicIndex shape := fun i => dyadicCellIndex (shape i) (x i)
  let y := tensorDyadicNode shape parent
  let g := coordinateSamplingPieceList (List.finRange (d + 1)) v f
  have hshape := b.shape_le_of_samplingBoxInterval hb hv
  have hvsum : (∑ i, v i) = (∑ i, shape i) + (∑ i, ell i) := faureDyadicRefinement_sum b hb v hshape
  have hL : (∑ i, shape i) + n = b.exactnessLevel N := by
    have hl := (b.shape_total_le hb).trans (show N ≤ b.exactnessLevel N from Nat.le_add_right _ _)
    unfold n WhitneyBlock.refinement shape
    omega
  have hq : n < ∑ i, ell i := by omega
  have hgap : (∑ i, ell i) - n = (∑ i, v i) - b.exactnessLevel N := by omega
  obtain ⟨T, hT⟩ := exists_faureFineSamplingTable b v hshape f
  have ht := faurePivotRoundedDyadicTable_finer_quadrature_error_bound ha.ne' hda b parent ell rfl hq
    (faurePolynomialDegree_budget (d := d + 1) (a := a) (n := n) ha).1 T hsigma.le
  have hmean : averageDyadicTable shape T y = tensorCellAverage shape g y := by
    rw [← tensorCellAverage_stepTable _ _ (fun i => Nat.le_add_right (shape i) (ell i)), hT]
  have hpower : dyadicCellPowerMean shape g sigma y = dyadicCellPowerMean shape g sigma x := by
    unfold dyadicCellPowerMean
    simp only [y, tensorDyadicNode, dyadicCellIndex_node, parent]
  change ‖faureAverageTable a ha.ne' hda N b g parent - tensorCellAverage shape g y‖ ≤ _
  simp only [one_div] at ht
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, hmean, hT, hgap, hpower] at ht
  have hbase : 2 * ((2 : ℝ) ^ ((∑ i, v i) - b.exactnessLevel N + (d + 1))) ^ sigma⁻¹ * dyadicCellPowerMean shape g sigma x =
      2 * ((2 : ℝ) ^ ((∑ i, v i) - b.exactnessLevel N)) ^ sigma⁻¹ *
        (((2 : ℝ) ^ (d + 1 : ℕ)) ^ sigma⁻¹ * dyadicCellPowerMean shape g sigma x) := by
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
    ring
  exact ht.trans_eq hbase

/-- The actual rounded Faure average is exact on every selected tensor
sampling piece below the net's total exactness level. -/
theorem faurePiece_quadrature_coarse {d a N : ℕ} (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a)
    (b : WhitneyBlock (d + 1)) (hb : b.Valid N) (v : Fin (d + 1) → ℕ) (hv : b.SamplingBoxInterval N v)
    (hcoarse : (∑ i, v i) ≤ b.exactnessLevel N) (f : X d → ℂ) (x : X d) :
    tensorQuadratureErrorFunction (faureCellQuadrature ha.ne' hda) N b
      (coordinateSamplingPieceList (List.finRange (d + 1)) v f) x = 0 := by
  letI : Fintype (FaureField a) := Fintype.ofFinite _
  let shape := b.shape N
  let ell (i : Fin (d + 1)) := v i - shape i
  let n := b.refinement N
  let m := faurePolynomialDegree (d + 1) a n
  let parent : DyadicIndex shape := fun i => dyadicCellIndex (shape i) (x i)
  let y := tensorDyadicNode shape parent
  let g := coordinateSamplingPieceList (List.finRange (d + 1)) v f
  have hshape := b.shape_le_of_samplingBoxInterval hb hv
  have hvsum : (∑ i, v i) = (∑ i, shape i) + (∑ i, ell i) := faureDyadicRefinement_sum b hb v hshape
  have hL : (∑ i, shape i) + n = b.exactnessLevel N := by
    have hl := (b.shape_total_le hb).trans (show N ≤ b.exactnessLevel N from Nat.le_add_right _ _)
    unfold n WhitneyBlock.refinement shape
    omega
  have hq : (∑ i, ell i) ≤ n := by omega
  obtain ⟨T, hT⟩ := exists_faureFineSamplingTable b v hshape f
  have ht := faurePivotRoundedDyadicTable_coarse_average_exact ha.ne' hda b parent ell rfl hq
    ((Nat.add_le_add_right hq _).trans (faurePolynomialDegree_budget (d := d + 1) (a := a) (n := n) ha).1) T
  have hmean : averageDyadicTable shape T y = tensorCellAverage shape g y := by
    rw [← tensorCellAverage_stepTable _ _ (fun i => Nat.le_add_right (shape i) (ell i)), hT]
  change faureAverageTable a ha.ne' hda N b g parent - tensorCellAverage shape g y = 0
  simp only [one_div] at ht
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, hmean, hT] at ht
  exact sub_eq_zero.mpr ht

/-- The local-parent rounded Faure rule satisfies the verified tensor
quadrature specification for each admissible power. -/
theorem faurePieceQuadratureAt {d a : ℕ} (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a) {sigma : ℝ} (hsigma : 1 < sigma) :
    TensorPieceQuadratureAt (faureCellQuadrature ha.ne' hda) sigma (((2 : ℝ) ^ (d + 1 : ℕ)) ^ sigma⁻¹) := by
  intro N b hb v hv f x
  exact ⟨fun h => faurePiece_quadrature_coarse ha hda b hb v hv h f x,
    fun h => faurePiece_quadrature_fine ha hda b hb v hv h f x hsigma⟩

end SparseGridCertificate
