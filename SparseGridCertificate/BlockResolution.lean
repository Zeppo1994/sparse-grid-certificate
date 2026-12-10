import SparseGridCertificate.WhitneyBlocks
import SparseGridCertificate.OverResolution

namespace SparseGridCertificate

/-- The total exponent of the product of the nonpivot tile lengths. -/
def WhitneyBlock.scaleTotal {d : ℕ} (block : WhitneyBlock d) : ℕ :=
  ∑ i, (block.tiles i).scale

theorem WhitneyBlock.tile_volume_eq_power {d : ℕ} (block : WhitneyBlock d) :
    (∏ i, (block.tiles i).length) = 2 ^ block.scaleTotal := by
  simp [WhitneyTile.length, WhitneyBlock.scaleTotal, Finset.prod_pow_eq_pow_sum]

/-- The paper's net exactness level. -/
def WhitneyBlock.exactnessLevel {d : ℕ} (N : ℕ) (block : WhitneyBlock d) : ℕ :=
  N + overResolutionDigits d block.scaleTotal

/-- The number of digits refined inside a parent averaging rectangle. -/
def WhitneyBlock.refinement {d : ℕ} (N : ℕ) (block : WhitneyBlock d) : ℕ :=
  block.exactnessLevel N - ∑ i, block.shape N i

private theorem scale_le_leftEnd (tile : WhitneyTile) : tile.scale ≤ tile.leftEnd := by
  have hpow (j : ℕ) : j + 1 ≤ 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      omega
  have hm := Nat.mul_le_mul_right tile.length (show 1 ≤ tile.leftIndex + 1 by omega)
  rw [one_mul] at hm
  have h : tile.scale + 1 ≤ tile.length := hpow _
  unfold WhitneyTile.leftEnd
  omega

theorem WhitneyBlock.scaleTotal_le_leftEndSum {d : ℕ} (block : WhitneyBlock d) :
    block.scaleTotal ≤ block.leftEndSum :=
  Finset.sum_le_sum fun i _ => scale_le_leftEnd (block.tiles i)

theorem WhitneyBlock.extraDigits_le_leftEndSum {d : ℕ} (block : WhitneyBlock d) :
    overResolutionFor d block.scaleTotal ≤ block.leftEndSum :=
  (overResolutionFor_le d _).trans block.scaleTotal_le_leftEndSum

theorem WhitneyBlock.pivot_refined_level_le_of_extra {d N extra : ℕ} {block : WhitneyBlock d}
    (hv : block.Valid N) (he : extra ≤ block.leftEndSum) :
    block.cutoff N + (N + extra - ∑ i, block.shape N i) ≤ N := by
  rw [block.shape_total]
  have hsum := hv.2.1
  unfold WhitneyBlock.cutoff
  omega

/-- The resolution estimate in Remark 15 and Section 4. Rounding in the
pivot coordinate needs at most level `N` even after adding the extra digits. -/
theorem WhitneyBlock.pivot_refined_level_le {d N : ℕ} {block : WhitneyBlock d}
    (hv : block.Valid N) : block.cutoff N + block.refinement N ≤ N := by
  unfold WhitneyBlock.refinement WhitneyBlock.exactnessLevel
  rw [overResolutionDigits_eq]
  exact block.pivot_refined_level_le_of_extra hv block.extraDigits_le_leftEndSum

/-- In a nonpivot coordinate either endpoint of the sampling stencil has level
at most `N`. The higher of the endpoints is the sampling tile's right endpoint. -/
theorem WhitneyBlock.nonpivot_level_le {d N : ℕ} {block : WhitneyBlock d}
    (hv : block.Valid N) (i : OtherCoordinate block.pivot) : (block.tiles i).rightEnd ≤ N :=
  (Finset.single_le_sum (f := fun i => (block.tiles i).rightEnd) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans hv.2.1

/-- The exact rectangle/net count used before stencil coincidences are removed.
There are `2^shape` rectangles and `2^(refinement+t)` points per rectangle. -/
theorem WhitneyBlock.rectangle_net_count {d N : ℕ} {block : WhitneyBlock d}
    (hv : block.Valid N) (t : ℕ) :
    (2 : ℕ) ^ (∑ i, block.shape N i) * 2 ^ (block.refinement N + t) =
      2 ^ (block.exactnessLevel N + t) := by
  have hshape := block.shape_total_le hv
  have he : N ≤ block.exactnessLevel N := Nat.le_add_right _ _
  rw [← pow_add]
  congr 1
  unfold WhitneyBlock.refinement
  have ht := hshape.trans he
  omega

end SparseGridCertificate
