import SparseGridCertificate.TensorCorrectionError
import SparseGridCertificate.TensorQuadratureWeights
import SparseGridCertificate.TensorSamplingStrongMaximal
import SparseGridCertificate.TensorNearWeights
import SparseGridCertificate.PlanarQuadratureSummation
import SparseGridCertificate.RecoveryBounds

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- Exactness and the finer-cell moment bound for an implemented tensor
quadrature rule on the actual sampling pieces selected by a block. -/
def TensorPieceQuadratureAt {d : ℕ} (Q : TensorCellQuadrature d) (sigma K : ℝ) : Prop :=
  ∀ (N : ℕ) (b : WhitneyBlock (d + 1)), b.Valid N →
    ∀ v : Fin (d + 1) → ℕ, b.SamplingBoxInterval N v → ∀ (f : X d → ℂ) (x : X d),
      let g := coordinateSamplingPieceList (List.finRange (d + 1)) v f
      let E := tensorQuadratureErrorFunction Q N b g x
      ((∑ i, v i) ≤ b.exactnessLevel N → E = 0) ∧
        (b.exactnessLevel N < ∑ i, v i → ‖E‖ ≤
          2 * ((2 : ℝ) ^ ((∑ i, v i) - b.exactnessLevel N)) ^ sigma⁻¹ *
            (K * dyadicCellPowerMean (b.shape N) g sigma x))

/-- The convergence constant for either family's weighted block overlap. -/
noncomputable def tensorOverlapBound (d : ℕ) (r : ℝ) : ℝ :=
  ((2 * d + 2 : ℝ) ^ (d - 1) * (d + 2)) * d *
    ∑' j : ℕ, ((j : ℝ) + 1) ^ (d - 2) * (2 : ℝ) ^ (-r * (overResolutionFor d j : ℝ) + (j : ℝ) / 2)

theorem tensorOverlapBound_nonneg (d : ℕ) (r : ℝ) : 0 ≤ tensorOverlapBound d r := by
  unfold tensorOverlapBound
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

private theorem tensorQuadratureErrorFunction_partialSum {d N : ℕ} (Q : TensorCellQuadrature d)
    (b : WhitneyBlock (d + 1)) (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) (x : X d) :
    tensorQuadratureErrorFunction Q N b (tensorSamplingPartialSum s f) x =
      ∑ v ∈ s, tensorQuadratureErrorFunction Q N b (coordinateSamplingPieceList (List.finRange (d + 1)) v f) x := by
  let k : DyadicIndex (b.shape N) := fun i => dyadicCellIndex (b.shape N i) (x i)
  unfold tensorQuadratureErrorFunction dyadicTableFunction tensorQuadratureErrorTable
  change (Q N b (tensorSamplingPartialSum s f)) k - exactTensorDyadicTable (b.shape N) (tensorSamplingPartialSum s f) k = _
  rw [exactTensorDyadicTable, tensorCellAverage_tensorSamplingPartialSum]
  unfold tensorSamplingPartialSum
  simp only [map_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
  rfl

private theorem tensor_piece_quadrature_error_le_majorant {d N : ℕ} (b : WhitneyBlock (d + 1)) (v : Fin (d + 1) → ℕ)
    {r sigma K : ℝ} (hsigma : 0 < sigma) (hK : 0 ≤ K) (hv : b.exactnessLevel N ≤ ∑ i, v i)
    (f : X d → ℂ) (x : X d) (e : ℂ)
    (he : ‖e‖ ≤ 2 * ((2 : ℝ) ^ ((∑ i, v i) - b.exactnessLevel N)) ^ sigma⁻¹ *
      (K * dyadicCellPowerMean (b.shape N) (coordinateSamplingPieceList (List.finRange (d + 1)) v f) sigma x)) :
    ‖e‖ ≤ 2 * (2 : ℝ) ^ (-r * b.exactnessLevel N) *
      ((2 : ℝ) ^ (-(r - sigma⁻¹))) ^ ((∑ i, v i) - b.exactnessLevel N) *
        (K * (tensorSamplingStrongMajorant r sigma f v x).toReal) := by
  let j := ∑ i, v i
  let L := b.exactnessLevel N
  let k := j - L
  let M := dyadicCellPowerMean (b.shape N) (coordinateSamplingPieceList (List.finRange (d + 1)) v f) sigma x
  let R := (tensorSamplingStrongMajorant r sigma f v x).toReal
  let weight := (2 : ℝ) ^ (r * j)
  have hw : 0 < weight := by dsimp [weight]; positivity
  have hb : weight * M ≤ R := tensorSamplingPiece_cell_power_le_majorant r sigma hsigma (b.shape N) v f x
  have hM : M ≤ R / weight := (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hb)
  have h₀ : (0 : ℝ) < 2 := by norm_num
  calc
    _ ≤ 2 * ((2 : ℝ) ^ k) ^ sigma⁻¹ * (K * M) := he
    _ ≤ 2 * ((2 : ℝ) ^ k) ^ sigma⁻¹ * (K * (R / weight)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hK) (by positivity)
    _ = 2 * ((2 : ℝ) ^ (sigma⁻¹ * k) / weight) * (K * R) := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul h₀.le, mul_comm (k : ℝ)]
      ring
    _ = _ := by
      unfold weight
      rw [← Real.rpow_sub h₀]
      have hj : (j : ℝ) = (L : ℝ) + (k : ℝ) := by exact_mod_cast (show j = L + k by omega)
      have h : sigma⁻¹ * (k : ℝ) - r * j = -r * L + -(r - sigma⁻¹) * k := by rw [hj]; ring
      have hk : (2 : ℝ) ^ (-(r - sigma⁻¹) * (k : ℝ)) = ((2 : ℝ) ^ (-(r - sigma⁻¹))) ^ k := by
        rw [Real.rpow_mul h₀.le, Real.rpow_natCast]
      rw [h, Real.rpow_add h₀, hk]
      ring

private theorem tensor_block_filtered_error_sq_le {d : ℕ} {r sigma K : ℝ}
    (hsigma : 0 < sigma) (hrsigma : sigma⁻¹ < r) (hK : 0 ≤ K)
    {Q : TensorCellQuadrature d} (hnet : TensorPieceQuadratureAt Q sigma K)
    (N : ℕ) (b : WhitneyBlock (d + 1)) (hb : b.Valid N) (s : Finset (Fin (d + 1) → ℕ))
    (f : X d → ℂ) (x : X d) :
    ‖tensorQuadratureErrorFunction Q N b (tensorSamplingPartialSum (s.filter (b.SamplingBoxInterval N)) f) x‖ ^ 2 ≤
      (planarQuadratureSquareConstant r sigma * K ^ 2 * (2 : ℝ) ^ (-2 * r * N)) * tensorBlockWeight r b ^ 2 *
        ∑ v ∈ s.filter (b.SamplingBoxInterval N), (tensorSamplingStrongMajorant r sigma f v x).toReal ^ 2 := by
  let t := s.filter (b.SamplingBoxInterval N)
  let t' := t.filter (fun v => b.exactnessLevel N < ∑ i, v i)
  let B (v : Fin (d + 1) → ℕ) := (tensorSamplingStrongMajorant r sigma f v x).toReal
  let E (v : Fin (d + 1) → ℕ) := tensorQuadratureErrorFunction Q N b
    (coordinateSamplingPieceList (List.finRange (d + 1)) v f) x
  have he : tensorQuadratureErrorFunction Q N b (tensorSamplingPartialSum t f) x = ∑ v ∈ t', E v := by
    rw [tensorQuadratureErrorFunction_partialSum]
    change (∑ v ∈ t, E v) = ∑ v ∈ t', E v
    rw [show (∑ v ∈ t', E v) = ∑ v ∈ t, if b.exactnessLevel N < ∑ i, v i then E v else 0
      from Finset.sum_filter _ _]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : b.exactnessLevel N < ∑ i, v i
    · simp [h, E]
    · rw [ite_eq_right h]
      exact (hnet N b hb v (Finset.mem_filter.mp hv).2 f x).1 (le_of_not_gt h)
  have h := tensor_block_quadrature_sq_le hsigma hrsigma t'
    (fun v hv => (Finset.mem_filter.mp ((Finset.mem_filter.mp hv).1)).2)
    (fun v hv => (Finset.mem_filter.mp hv).2) (fun v => K * B v) E (fun v hv =>
      tensor_piece_quadrature_error_le_majorant b v hsigma hK (Finset.mem_filter.mp hv).2.le f x _
        ((hnet N b hb v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2 f x).2 (Finset.mem_filter.mp hv).2))
  rw [he]
  refine h.trans ?_
  simp_rw [mul_pow, ← Finset.mul_sum]
  unfold planarQuadratureSquareConstant
  calc
    _ = (4 * (1 - ((2 : ℝ) ^ (-(r - sigma⁻¹))) ^ 2)⁻¹) * K ^ 2 * (2 : ℝ) ^ (-2 * r * N) *
      tensorBlockWeight r b ^ 2 * ∑ v ∈ t', B v ^ 2 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun v _ _ => sq_nonneg (B v)))
      exact mul_nonneg (mul_nonneg (mul_nonneg (planarQuadratureSquareConstant_nonneg hrsigma)
        (sq_nonneg K)) (by positivity)) (sq_nonneg _)

/-- The pointwise weighted square of the array of actual block quadrature
errors is controlled by the maximal majorants of the original sampling pieces. -/
theorem tensor_quadrature_sqrt_pointwise {d : ℕ} (hd : 2 ≤ d + 1) {r sigma K : ℝ}
    (hr : 1 / 2 < r) (hsigma : 0 < sigma) (hrsigma : sigma⁻¹ < r) (hK : 0 ≤ K)
    {Q : TensorCellQuadrature d} (hnet : TensorPieceQuadratureAt Q sigma K)
    (N : ℕ) (s : Finset (Fin (d + 1) → ℕ)) (f : X d → ℂ) (x : X d) :
    ENNReal.ofReal (Real.sqrt (∑ b ∈ whitneyBlocks (d + 1) N,
      ‖tensorQuadratureErrorFunction Q N b (tensorSamplingPartialSum (s.filter (b.SamplingBoxInterval N)) f) x‖ ^ 2 /
        tensorBlockWeight r b)) ≤
      ENNReal.ofReal (Real.sqrt (planarQuadratureSquareConstant r sigma * K ^ 2 * tensorOverlapBound (d + 1) r)) *
        recoveryDecay r N * ENNReal.lqNorm 2 (fun v => tensorSamplingStrongMajorant r sigma f v x) := by
  let C := planarQuadratureSquareConstant r sigma * K ^ 2
  let R := tensorOverlapBound (d + 1) r
  let D := (2 : ℝ) ^ (-r * (N : ℝ))
  let B (v : Fin (d + 1) → ℕ) := tensorSamplingStrongMajorant r sigma f v x
  let e (b : WhitneyBlock (d + 1)) := tensorQuadratureErrorFunction Q N b
    (tensorSamplingPartialSum (s.filter (b.SamplingBoxInterval N)) f) x
  have hC : 0 ≤ C := mul_nonneg (planarQuadratureSquareConstant_nonneg hrsigma) (sq_nonneg K)
  have hR : 0 ≤ R := tensorOverlapBound_nonneg _ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he : (∑ b ∈ whitneyBlocks (d + 1) N, ‖e b‖ ^ 2 / tensorBlockWeight r b) ≤
      C * (2 : ℝ) ^ (-2 * r * N) * R * ∑ v ∈ s, (B v).toReal ^ 2 :=
    tensor_quadrature_weighted_sum_le hd hr (mul_nonneg hC (by positivity)) s (fun v => (B v).toReal) e
      (fun b hb => tensor_block_filtered_error_sq_le hsigma hrsigma hK hnet N b (mem_whitneyBlocks.mp hb) s f x)
  have hD2 : (2 : ℝ) ^ (-2 * r * (N : ℝ)) = D ^ 2 := by
    unfold D
    rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hD2, show C * D ^ 2 * R * (∑ v ∈ s, (B v).toReal ^ 2) =
    (C * R) * (D ^ 2 * ∑ v ∈ s, (B v).toReal ^ 2) by ring] at he
  have h := ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt he)
  rw [Real.sqrt_mul (mul_nonneg hC hR), Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD,
    ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
  exact h.trans (mul_le_mul_right (ofReal_sqrt_sum_toReal_sq_le_lqNorm s B (fun v _ =>
    tensorSamplingStrongMajorant_ne_top r sigma hsigma f v x)) _)

end SparseGridCertificate
