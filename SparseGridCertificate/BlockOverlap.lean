import SparseGridCertificate.BlockBudget
import SparseGridCertificate.BlockStencils

namespace SparseGridCertificate

/-- The nonpivot coordinate checks used in the block-overlap bound. -/
def WhitneyBlock.MatchesLevel {d : ℕ} (block : WhitneyBlock d)
    (level : Fin d → ℕ) (side : WhitneySide) : Prop :=
  ∀ i : OtherCoordinate block.pivot,
    side.tileIndex (block.tiles i) = level i / (block.tiles i).length

private theorem planar_matchingLevels_card {N : ℕ} {s : Finset (WhitneyBlock 2)}
    (hs : s ⊆ whitneyBlocks 2 N) (pivot : Fin 2) (j : ℕ) (level : Fin 2 → ℕ)
    (side : WhitneySide) (hside : ∀ block ∈ s, block.MatchesLevel level side) :
    (s.filter (fun block => block.pivot = pivot ∧ block.scaleTotal = j)).card ≤ 24 := by
  let t := s.filter (fun block => block.pivot = pivot ∧ block.scaleTotal = j)
  have ht : t ⊆ blocksMatchingLevel N pivot (fun _ => j) level side := by
    intro block hm
    obtain ⟨hb, hp, hj⟩ := Finset.mem_filter.mp hm
    have hvalid := mem_whitneyBlocks.mp (hs hb)
    have hmatch := hside block hb
    obtain ⟨p, tiles, start⟩ := block
    change p = pivot at hp
    subst p
    have hscale (i : OtherCoordinate pivot) : (tiles i).scale = j :=
      (scaleTotal_two ⟨pivot, tiles, start⟩ i).symm.trans hj
    have hmem : (⟨pivot, tiles, start⟩ : WhitneyBlock 2) ∈ blocksAtScales N pivot (fun _ => j) :=
      mem_blocksAtScales.mpr ⟨hvalid, hscale⟩
    obtain ⟨ts, ht', himg⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨st, _, he⟩ := Finset.mem_image.mp himg
    cases he
    refine Finset.mem_biUnion.mpr ⟨tiles, Finset.mem_filter.mpr ⟨ht', fun i => ?_⟩, himg⟩
    have hh := hmatch i
    change side.tileIndex (tiles i) = level i / (tiles i).length at hh
    simpa [WhitneyTile.length, hscale i] using hh
  exact (Finset.card_le_card ht).trans (blocksMatchingLevel_card_le N pivot (fun _ => j) level side)

/-- The weight of an individual planar block in the error estimate. -/
noncomputable def planarBlockWeight (r : ℝ) (block : WhitneyBlock 2) : ℝ :=
  (2 : ℝ) ^ (-r * (overResolution block.scaleTotal : ℝ) + (block.scaleTotal : ℝ) / 2)

/-- The uniform weighted overlap of either side of the planar Whitney
decomposition. Positivity and summability follow from the same
over-resolution weight used in the quadrature estimate. -/
theorem planar_block_weight_overlap {N : ℕ} {s : Finset (WhitneyBlock 2)}
    (hs : s ⊆ whitneyBlocks 2 N) {r : ℝ} (hr : 1 / 2 < r)
    (level : Fin 2 → ℕ) (side : WhitneySide)
    (hside : ∀ block ∈ s, block.MatchesLevel level side) :
    ∑ block ∈ s, planarBlockWeight r block ≤
      48 * ∑' j : ℕ, (2 : ℝ) ^ (-r * (overResolution j : ℝ) + (j : ℝ) / 2) := by
  let q (j : ℕ) := (2 : ℝ) ^ (-r * (overResolution j : ℝ) + (j : ℝ) / 2)
  let t : Finset (Fin 2 × ℕ) := Finset.univ ×ˢ Finset.range (N + 1)
  let label (block : WhitneyBlock 2) := (block.pivot, block.scaleTotal)
  have hmaps : ∀ block ∈ s, label block ∈ t := fun block hb =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (scaleTotal_two_le (mem_whitneyBlocks.mp (hs hb))))⟩
  change ∑ block ∈ s, q (label block).2 ≤ 48 * ∑' j, q j
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun p => q p.2)]
  calc
    _ ≤ ∑ p ∈ t, 24 * q p.2 := by
      apply Finset.sum_le_sum
      intro p _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard := planar_matchingLevels_card hs p.1 p.2 level side hside
      have hfilter : s.filter (fun block => label block = p) =
          s.filter (fun block => block.pivot = p.1 ∧ block.scaleTotal = p.2) := by
        ext block
        cases p
        simp [label]
      rw [hfilter]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by dsimp [q]; positivity)
    _ = 48 * ∑ j ∈ Finset.range (N + 1), q j := by
      unfold t
      rw [Finset.sum_product, Fin.sum_univ_two, ← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((summable_overResolution_error r hr).sum_le_tsum _ (fun j _ => by dsimp [q]; positivity))
      (by positivity)

end SparseGridCertificate
