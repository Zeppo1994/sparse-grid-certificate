import SparseGridCertificate.BlockCounting
import SparseGridCertificate.BlockResolution

namespace SparseGridCertificate

private theorem otherCoordinate_two_eq {pivot : Fin 2} (i j : OtherCoordinate pivot) : i = j := by
  apply Subtype.ext
  apply Fin.ext
  have hi : i.val.val ≠ pivot.val := fun h => i.property (Fin.ext h)
  have hj : j.val.val ≠ pivot.val := fun h => j.property (Fin.ext h)
  omega

theorem scaleTotal_two (block : WhitneyBlock 2) (i : OtherCoordinate block.pivot) :
    block.scaleTotal = (block.tiles i).scale := by
  unfold WhitneyBlock.scaleTotal
  refine Finset.sum_eq_single i (fun j _ hj => (hj (otherCoordinate_two_eq j i)).elim) ?_
  simp

/-- At fixed pivot and level exponent, the planar construction has at most
24 blocks per possible nonpivot sampling interval. -/
theorem planar_block_count (N : ℕ) (pivot : Fin 2) (j : ℕ) :
    ((whitneyBlocks 2 N).filter (fun block => block.pivot = pivot ∧ block.scaleTotal = j)).card ≤
      24 * ((N + 1) / 2 ^ j) := by
  let s := (whitneyBlocks 2 N).filter (fun block => block.pivot = pivot ∧ block.scaleTotal = j)
  have hs : s ⊆ blocksAtScales N pivot (fun _ => j) := by
    intro block hm
    obtain ⟨hvalid, hlabel⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, tiles, start⟩ := block
    have hp : p = pivot := hlabel.1
    subst p
    refine mem_blocksAtScales.mpr ⟨mem_whitneyBlocks.mp hvalid, fun i => ?_⟩
    exact (scaleTotal_two ⟨pivot, tiles, start⟩ i).symm.trans hlabel.2
  apply (Finset.card_le_card hs).trans
  apply (blocksAtScales_card_le N pivot (fun _ => j)).trans
  have hcard : Fintype.card (OtherCoordinate pivot) = 1 := by
    unfold OtherCoordinate
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
    have hsingle : ({x : Fin 2 | x = pivot} : Finset (Fin 2)) = {pivot} := by
      ext x
      simp
    rw [hsingle, Finset.card_singleton]
  simpa [hcard, mul_assoc, mul_comm, mul_left_comm]

theorem scaleTotal_two_le {N : ℕ} {block : WhitneyBlock 2} (h : block.Valid N) :
    block.scaleTotal ≤ N := by
  have hstep (i : Fin 2) : i + 1 ≠ i := by
    fin_cases i <;> decide
  have hi : block.pivot + 1 ≠ block.pivot := hstep block.pivot
  let k : OtherCoordinate block.pivot := ⟨block.pivot + 1, hi⟩
  rw [scaleTotal_two block k]
  exact block.scale_le_level h k

/-- The series controlling the total number of planar correction samples. -/
noncomputable def planarCostSeries : ℝ :=
  ∑' j : ℕ, (2 : ℝ) ^ overResolution j / 2 ^ j

/-- Lemma 13's total planar extra-digits budget. -/
theorem planar_extra_digits_budget (N : ℕ) :
    (∑ block ∈ whitneyBlocks 2 N, (2 : ℝ) ^ overResolution block.scaleTotal) ≤
      48 * (N + 1) * planarCostSeries := by
  let levels := (Finset.univ : Finset (Fin 2)).product (Finset.range (N + 1))
  let label (block : WhitneyBlock 2) := (block.pivot, block.scaleTotal)
  have hmaps : ∀ block ∈ whitneyBlocks 2 N, label block ∈ levels := by
    intro block hm
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (scaleTotal_two_le (mem_whitneyBlocks.mp hm)))⟩
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun pair => (2 : ℝ) ^ overResolution pair.2)]
  calc
    _ ≤ ∑ pair ∈ levels, 24 * (N + 1 : ℝ) *
        ((2 : ℝ) ^ overResolution pair.2 / 2 ^ pair.2) := by
      apply Finset.sum_le_sum
      intro pair _
      have hcard : (((whitneyBlocks 2 N).filter (fun block => label block = pair)).card : ℝ) ≤
          24 * (N + 1 : ℝ) / 2 ^ pair.2 := by
        have hn := planar_block_count N pair.1 pair.2
        have hcast : (((whitneyBlocks 2 N).filter (fun block =>
            block.pivot = pair.1 ∧ block.scaleTotal = pair.2)).card : ℝ) ≤
              24 * (((N + 1) / 2 ^ pair.2 : ℕ) : ℝ) := by exact_mod_cast hn
        have hfilter : ((whitneyBlocks 2 N).filter (fun block => label block = pair)) =
            ((whitneyBlocks 2 N).filter (fun block =>
              block.pivot = pair.1 ∧ block.scaleTotal = pair.2)) := by
          ext block
          cases pair
          simp [label]
        rw [hfilter]
        apply hcast.trans
        apply (le_div_iff₀ (by positivity)).mpr
        have hmul := Nat.div_mul_le_self (N + 1) (2 ^ pair.2)
        have hreal : (((N + 1) / 2 ^ pair.2 : ℕ) : ℝ) * 2 ^ pair.2 ≤ N + 1 := by
          exact_mod_cast hmul
        nlinarith
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (24 * (N + 1 : ℝ) / 2 ^ pair.2) * (2 : ℝ) ^ overResolution pair.2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    _ = 48 * (N + 1) * (∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ overResolution j / 2 ^ j) := by
      change ∑ pair ∈ (Finset.univ : Finset (Fin 2)) ×ˢ Finset.range (N + 1),
          24 * (N + 1 : ℝ) * ((2 : ℝ) ^ overResolution pair.2 / 2 ^ pair.2) = _
      rw [Finset.sum_product]
      rw [Fin.sum_univ_two, ← Finset.mul_sum]
      simp only [Prod.snd]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (summable_overResolution_cost.sum_le_tsum _ (fun j _ => by positivity)) (by positivity)

end SparseGridCertificate
