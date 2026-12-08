import SparseGridCertificate.DigitalCorrectionGlobalCost
import SparseGridCertificate.WhitneyBoxGeometry

namespace SparseGridCertificate

/-- The factor used to sum errors over Whitney blocks of each scale. -/
noncomputable def tensorBlockWeight {d : ℕ} (r : ℝ) (b : WhitneyBlock d) : ℝ :=
  (2 : ℝ) ^ (-r * (overResolutionFor d b.scaleTotal : ℝ) + (b.scaleTotal : ℝ) / 2)

theorem tensorBlockWeight_pos {d : ℕ} (r : ℝ) (b : WhitneyBlock d) : 0 < tensorBlockWeight r b := by
  unfold tensorBlockWeight
  positivity

theorem tensorBlockWeight_two (r : ℝ) (b : WhitneyBlock 2) : tensorBlockWeight r b = planarBlockWeight r b := rfl

/-- Counting scale labels bounds any summable nonnegative weight assigned
by total scale. -/
theorem validDigitalScaleTupleLabels_weight_sum_le {d N : ℕ} (hd : 2 ≤ d) (w : ℕ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (d - 2) * w j)) :
    ∑ label ∈ validDigitalScaleTupleLabels d N, w label.2.1.val ≤
      d * ∑' j : ℕ, ((j : ℝ) + 1) ^ (d - 2) * w j := by
  classical
  let S := validDigitalScaleTupleLabels d N
  let T : Finset (Fin d × ℕ) := Finset.univ ×ˢ Finset.range (N + 1)
  let key (label : DigitalScaleTupleLabel d N) := (label.1, label.2.1.val)
  have hmaps : ∀ label ∈ S, key label ∈ T := fun label _ =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr label.2.1.isLt⟩
  change ∑ label ∈ S, w (key label).2 ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun p => w p.2)]
  calc
    _ ≤ ∑ p ∈ T, ((p.2 : ℝ) + 1) ^ (d - 2) * w p.2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hcard := validDigitalScaleTupleLabels_pivotTotal_card_le (N := N) hd p.1 p.2
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).2))
      have he : S.filter (fun label => key label = p) =
          S.filter (fun label => label.1 = p.1 ∧ label.2.1.val = p.2) := by cases p; ext label; simp [key]
      rw [he, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw p.2)
    _ = d * ∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (d - 2) * w j := by
      rw [Finset.sum_product]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => mul_nonneg (by positivity) (hw j))) (by positivity)

private theorem matchingLevel_scale_fiber_card_le {d N : ℕ} (hd : 2 ≤ d) {S : Finset (WhitneyBlock d)}
    (hS : S ⊆ whitneyBlocks d N) (v : Fin d → ℕ) (side : WhitneySide)
    (hS' : ∀ b ∈ S, b.MatchesLevel v side) (label : DigitalScaleTupleLabel d N) :
    (S.filter (fun b => digitalScaleTupleLabelTotal (N := N) (show 0 < d by omega) b = label)).card ≤
      (2 * d + 2) ^ (d - 1) * (d + 2) := by
  classical
  refine (Finset.card_le_card ?_).trans (blocksMatchingLevel_card_le N label.1 (fun i => (label.2.2 i).val) v side)
  intro b hb
  obtain ⟨hb, hl⟩ := Finset.mem_filter.mp hb
  have hv := mem_whitneyBlocks.mp (hS hb)
  have hm := hS' b hb
  change digitalScaleTupleLabelTotal (N := N) (show 0 < d by omega) b = label at hl
  rw [digitalScaleTupleLabelTotal_of_valid _ b hv] at hl
  subst label
  obtain ⟨pivot, bt, bs⟩ := b
  have hB : (⟨pivot, bt, bs⟩ : WhitneyBlock d) ∈ blocksAtScales N pivot (fun i => (bt i).scale) :=
    mem_blocksAtScales.mpr ⟨hv, fun _ => rfl⟩
  obtain ⟨tiles, ht, hB⟩ := Finset.mem_biUnion.mp hB
  obtain ⟨st, _, he⟩ := Finset.mem_image.mp hB
  cases he
  refine Finset.mem_biUnion.mpr ⟨bt, Finset.mem_filter.mpr ⟨ht, fun i => ?_⟩, hB⟩
  change side.tileIndex (bt i) = v i / 2 ^ (bt i).scale
  simpa only [WhitneyTile.length] using hm i

/-- Uniform weighted overlap of either side of the actual Whitney boxes
in every dimension at least two. -/
theorem tensor_block_weight_overlap {d N : ℕ} (hd : 2 ≤ d) {S : Finset (WhitneyBlock d)}
    (hS : S ⊆ whitneyBlocks d N) {r : ℝ} (hr : 1 / 2 < r)
    (v : Fin d → ℕ) (side : WhitneySide) (hS' : ∀ b ∈ S, b.MatchesLevel v side) :
    ∑ b ∈ S, tensorBlockWeight r b ≤
      ((2 * d + 2 : ℝ) ^ (d - 1) * (d + 2)) * d *
        ∑' j : ℕ, ((j : ℝ) + 1) ^ (d - 2) *
          (2 : ℝ) ^ (-r * (overResolutionFor d j : ℝ) + (j : ℝ) / 2) := by
  classical
  let q (j : ℕ) := (2 : ℝ) ^ (-r * (overResolutionFor d j : ℝ) + (j : ℝ) / 2)
  let K := ((2 * d + 2 : ℝ) ^ (d - 1) * (d + 2))
  let L : WhitneyBlock d → DigitalScaleTupleLabel d N := digitalScaleTupleLabelTotal (by omega)
  have he (b : WhitneyBlock d) (hb : b ∈ S) : L b = digitalScaleTupleLabel b (mem_whitneyBlocks.mp (hS hb)) :=
    digitalScaleTupleLabelTotal_of_valid _ _ _
  have hmaps (b : WhitneyBlock d) (hb : b ∈ S) : L b ∈ validDigitalScaleTupleLabels d N := by
    rw [he b hb]
    simp [validDigitalScaleTupleLabels, digitalScaleTupleLabel]
    rfl
  have hs : ∑ b ∈ S, tensorBlockWeight r b = ∑ b ∈ S, q (L b).2.1.val := by
    exact Finset.sum_congr rfl fun b hb => by rw [he b hb]; rfl
  rw [hs, ← Finset.sum_fiberwise_of_maps_to' hmaps (fun label => q label.2.1.val)]
  calc
    _ ≤ ∑ label ∈ validDigitalScaleTupleLabels d N, K * q label.2.1.val := by
      apply Finset.sum_le_sum
      intro label _
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold q; positivity)
      unfold L K
      exact_mod_cast matchingLevel_scale_fiber_card_le hd hS v side hS' label
    _ = K * ∑ label ∈ validDigitalScaleTupleLabels d N, q label.2.1.val := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (validDigitalScaleTupleLabels_weight_sum_le hd q (fun _ => by unfold q; positivity)
        (summable_overResolutionFor_error d r hr)) (by unfold K; positivity)).trans_eq (by simp only [mul_assoc, K, q])

end SparseGridCertificate
