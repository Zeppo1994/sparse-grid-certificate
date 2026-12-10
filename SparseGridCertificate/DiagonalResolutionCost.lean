import SparseGridCertificate.BlockBudget
import SparseGridCertificate.CorrectionCost

namespace SparseGridCertificate

/-- A valid planar block's unique nonpivot tile has dyadic length at most
`N+1`, so its scale is at most `log₂(N+1)`. -/
theorem scaleTotal_two_log_le {N : ℕ} {block : WhitneyBlock 2}
    (hv : block.Valid N) : block.scaleTotal ≤ Nat.log 2 (N + 1) := by
  have hpow : 2 ^ block.scaleTotal ≤ N + 1 := by
    have hcard : Fintype.card (OtherCoordinate block.pivot) = 1 := by
      unfold OtherCoordinate
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
      have hsingle : ({x : Fin 2 | x = block.pivot} : Finset (Fin 2)) =
          {block.pivot} := by ext x; simp
      rw [hsingle, Finset.card_singleton]
    let k : OtherCoordinate block.pivot :=
      Classical.choice (Fintype.card_pos_iff.mp (by rw [hcard]; norm_num))
    have hright := block.nonpivot_level_le hv k
    have hwidth : (block.tiles k).length ≤ N + 1 := by
      have hm : (block.tiles k).length ≤ ((block.tiles k).rightIndex + 1) *
          (block.tiles k).length := Nat.le_mul_of_pos_left _ (by omega)
      unfold WhitneyTile.rightEnd at hright
      omega
    have htile : 2 ^ (block.tiles k).scale ≤ N + 1 := by
      simpa [WhitneyTile.length] using hwidth
    rw [← scaleTotal_two block k] at htile
    exact htile
  exact Nat.le_log_of_pow_le (by decide) hpow

/-- With the diagonal extra resolution `λ(j)=j`, the planar block weights
sum to `O((N+1) log(N+2))`. -/
theorem planar_diagonal_resolution_budget (N : ℕ) :
    (∑ block ∈ whitneyBlocks 2 N, (2 : ℝ) ^ block.scaleTotal) ≤
      48 * (N + 1 : ℝ) * (Nat.log 2 (N + 1) + 1) := by
  classical
  let L := Nat.log 2 (N + 1)
  let levels := (Finset.univ : Finset (Fin 2)) ×ˢ Finset.range (L + 1)
  let label (block : WhitneyBlock 2) := (block.pivot, block.scaleTotal)
  have hmaps : ∀ block ∈ whitneyBlocks 2 N, label block ∈ levels := by
    intro block hm
    have hv := mem_whitneyBlocks.mp hm
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (scaleTotal_two_log_le hv))⟩
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps
    (fun pair : Fin 2 × ℕ => (2 : ℝ) ^ pair.2)]
  calc
    _ ≤ ∑ pair ∈ levels, 24 * (N + 1 : ℝ) := by
      apply Finset.sum_le_sum
      intro pair hp
      have hcard : (((whitneyBlocks 2 N).filter
          (fun block => label block = pair)).card : ℝ) ≤
          24 * ((N + 1 : ℝ) / 2 ^ pair.2) := by
        have hn := planar_block_count N pair.1 pair.2
        have hcast : (((whitneyBlocks 2 N).filter
            (fun block => block.pivot = pair.1 ∧ block.scaleTotal = pair.2)).card : ℝ) ≤
            24 * (((N + 1) / 2 ^ pair.2 : ℕ) : ℝ) := by exact_mod_cast hn
        have hfilter : ((whitneyBlocks 2 N).filter (fun block => label block = pair)) =
            ((whitneyBlocks 2 N).filter
              (fun block => block.pivot = pair.1 ∧ block.scaleTotal = pair.2)) := by
          ext block
          cases pair
          simp [label]
        rw [hfilter]
        apply hcast.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ pair.2)).2
        have hmul := Nat.div_mul_le_self (N + 1) (2 ^ pair.2)
        exact_mod_cast hmul
      have hsum : (∑ block ∈ whitneyBlocks 2 N with label block = pair,
          (2 : ℝ) ^ pair.2) =
          (((whitneyBlocks 2 N).filter (fun block => label block = pair)).card : ℝ) *
            (2 : ℝ) ^ pair.2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      calc
        _ = (((whitneyBlocks 2 N).filter (fun block => label block = pair)).card : ℝ) *
              (2 : ℝ) ^ pair.2 := hsum
        _ ≤ (24 * ((N + 1 : ℝ) / 2 ^ pair.2)) * (2 : ℝ) ^ pair.2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 24 * (N + 1 : ℝ) := by field_simp
    _ = 48 * (N + 1 : ℝ) * (L + 1) := by
      rw [Finset.sum_product]
      simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
      ring
    _ = 48 * (N + 1 : ℝ) * (Nat.log 2 (N + 1) + 1) := by rfl

/-- The diagonal choice makes Lemma 14's error weight a geometric sequence. -/
theorem diagonalResolution_error_eq_geometric (r : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-r * (j : ℝ) + (j : ℝ) / 2) =
      ((2 : ℝ) ^ (-(r - 1 / 2))) ^ j := by
  rw [show -r * (j : ℝ) + (j : ℝ) / 2 = -(r - 1 / 2) * (j : ℝ) by ring,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(r - 1 / 2))) j,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- For `r>1/2`, the diagonal error weights sum to the geometric-series
value `1/(1-2^{1/2-r})`. -/
theorem diagonalResolution_error_tsum (r : ℝ) (hr : 1 / 2 < r) :
    ∑' j : ℕ, (2 : ℝ) ^ (-r * (j : ℝ) + (j : ℝ) / 2) =
      (1 - (2 : ℝ) ^ (-(r - 1 / 2)))⁻¹ := by
  let q : ℝ := (2 : ℝ) ^ (-(r - 1 / 2))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : ∑' j : ℕ, q ^ j = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  calc
    _ = ∑' j : ℕ, q ^ j := by
      apply tsum_congr
      intro j
      exact diagonalResolution_error_eq_geometric r j
    _ = (1 - (2 : ℝ) ^ (-(r - 1 / 2)))⁻¹ := by simpa [q] using hgeom

/-- The over-resolution level prescribed by the diagonal choice `λ(j)=j`. -/
def diagonalExactnessLevel (N : ℕ) (block : WhitneyBlock 2) : ℕ :=
  N + block.scaleTotal

/-- Refinement digits for the diagonal resolution choice. -/
def diagonalRefinement (N : ℕ) (block : WhitneyBlock 2) : ℕ :=
  diagonalExactnessLevel N block - ∑ i, block.shape N i

/-- The four-point stencil sites of a block when its net uses `λ(j)=j`. -/
noncomputable def diagonalBlockCorrectionSites2 (N : ℕ) (block : WhitneyBlock 2) :
    Finset (UnitAddTorus (Fin 2)) := by
  classical
  exact (Finset.univ : Finset (DyadicIndex (block.shape N))).biUnion fun parent =>
    (Finset.univ : Finset (Fin (diagonalRefinement N block) → Bool)).biUnion fun word =>
      stencilSites N block (parentHammersleyPoint (block.shape N) parent word)

/-- All correction sites for the diagonal `λ(j)=j` variant. -/
noncomputable def diagonalCorrectionSites2 (N : ℕ) : Finset (UnitAddTorus (Fin 2)) := by
  classical
  exact (whitneyBlocks 2 N).biUnion (diagonalBlockCorrectionSites2 N)

theorem diagonalBlockCorrectionSites2_card_le {N : ℕ} {block : WhitneyBlock 2}
    (hv : block.Valid N) :
    (diagonalBlockCorrectionSites2 N block).card ≤
      4 * 2 ^ diagonalExactnessLevel N block := by
  classical
  unfold diagonalBlockCorrectionSites2
  calc
    _ ≤ ∑ parent : DyadicIndex (block.shape N),
        ∑ word : Fin (diagonalRefinement N block) → Bool,
          (stencilSites N block
            (parentHammersleyPoint (block.shape N) parent word)).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _ : DyadicIndex (block.shape N),
        ∑ _ : Fin (diagonalRefinement N block) → Bool, 4 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => stencilSites_card_le _ _ _
    _ = _ := by
      have hparent : Fintype.card (DyadicIndex (block.shape N)) =
          2 ^ (∑ i, block.shape N i) := by
        simp [DyadicIndex, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
      have hword : Fintype.card (Fin (diagonalRefinement N block) → Bool) =
          2 ^ diagonalRefinement N block := by simp
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hparent, hword]
      rw [← mul_assoc, mul_comm _ 4]
      congr 1
      have hshape := block.shape_total_le hv
      have hpow : 2 ^ (∑ i, block.shape N i) *
          2 ^ diagonalRefinement N block = 2 ^ diagonalExactnessLevel N block := by
        rw [← pow_add]
        congr 1
        unfold diagonalRefinement diagonalExactnessLevel
        omega
      exact_mod_cast hpow

/-- The diagonal choice `λ(j)=j` uses at most `O(2^N N log N)` distinct
sample sites, by the same four-point stencil count as Lemma 14. -/
theorem diagonalCorrectionSites2_card_le (N : ℕ) :
    ((diagonalCorrectionSites2 N).card : ℝ) ≤
      192 * (N + 1 : ℝ) * (Nat.log 2 (N + 1) + 1) * (2 : ℝ) ^ N := by
  classical
  have hb : (diagonalCorrectionSites2 N).card ≤
      ∑ block ∈ whitneyBlocks 2 N, 4 * 2 ^ diagonalExactnessLevel N block := by
    unfold diagonalCorrectionSites2
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ h => diagonalBlockCorrectionSites2_card_le
        (mem_whitneyBlocks.mp h))
  have hr : ((diagonalCorrectionSites2 N).card : ℝ) ≤
      4 * (2 : ℝ) ^ N *
        (∑ block ∈ whitneyBlocks 2 N, (2 : ℝ) ^ block.scaleTotal) := by
    have hcast : ((diagonalCorrectionSites2 N).card : ℝ) ≤
        ∑ block ∈ whitneyBlocks 2 N, 4 * (2 : ℝ) ^ diagonalExactnessLevel N block :=
      by exact_mod_cast hb
    have heq : (∑ block ∈ whitneyBlocks 2 N,
        4 * (2 : ℝ) ^ diagonalExactnessLevel N block) =
        4 * (2 : ℝ) ^ N *
          (∑ block ∈ whitneyBlocks 2 N, (2 : ℝ) ^ block.scaleTotal) := by
      simp [diagonalExactnessLevel, pow_add, ← Finset.mul_sum, mul_assoc]
    rw [heq] at hcast
    exact hcast
  calc
    _ ≤ 4 * (2 : ℝ) ^ N *
        (48 * (N + 1 : ℝ) * (Nat.log 2 (N + 1) + 1)) := by
      apply hr.trans
      exact mul_le_mul_of_nonneg_left (planar_diagonal_resolution_budget N) (by positivity)
    _ = 192 * (N + 1 : ℝ) * (Nat.log 2 (N + 1) + 1) * (2 : ℝ) ^ N := by ring

/-- The sparse-grid nodes together with the diagonal correction stencils. -/
noncomputable def diagonalCorrectedNodes2 (N : ℕ) : Finset (UnitAddTorus (Fin 2)) :=
  sparseGridNodes2 N ∪ diagonalCorrectionSites2 N

/-- The full diagonal oversampling rule still reads only level-`N` dyadic sites. -/
theorem diagonalCorrectedNodes2_isDyadic {N : ℕ} {x : UnitAddTorus (Fin 2)}
    (hx : x ∈ diagonalCorrectedNodes2 N) : ∀ i, ∃ k, x i = dyadicNode N k := by
  classical
  rcases Finset.mem_union.mp hx with hs | hc
  · exact sparseGridNodes2_isDyadic hs
  · obtain ⟨block, hb, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨parent, _, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨word, _, hc⟩ := Finset.mem_biUnion.mp hc
    have hv := mem_whitneyBlocks.mp hb
    exact stencilSites_parentHammersley_isDyadic hv
      (block.pivot_refined_level_le_of_extra hv block.scaleTotal_le_leftEndSum) parent word hc

/-- Counting the original sparse-grid nodes as well preserves the same
`O(2^N N log N)` sample bound. -/
theorem diagonalCorrectedNodes2_card_le (N : ℕ) :
    ((diagonalCorrectedNodes2 N).card : ℝ) ≤
      (1 + 192 * (Nat.log 2 (N + 1) + 1)) * (N + 1 : ℝ) * (2 : ℝ) ^ N := by
  classical
  have hu : (diagonalCorrectedNodes2 N).card ≤
      (sparseGridNodes2 N).card + (diagonalCorrectionSites2 N).card :=
    Finset.card_union_le _ _
  have hcast : ((diagonalCorrectedNodes2 N).card : ℝ) ≤
      ((sparseGridNodes2 N).card : ℝ) + ((diagonalCorrectionSites2 N).card : ℝ) :=
    by exact_mod_cast hu
  have hs : ((sparseGridNodes2 N).card : ℝ) ≤ (N + 1 : ℝ) * (2 : ℝ) ^ N := by
    exact_mod_cast sparseGridNodes2_card_le N
  have hc := diagonalCorrectionSites2_card_le N
  calc
    _ ≤ (N + 1 : ℝ) * (2 : ℝ) ^ N +
        192 * (N + 1 : ℝ) * (Nat.log 2 (N + 1) + 1) * (2 : ℝ) ^ N :=
      hcast.trans (add_le_add hs hc)
    _ = _ := by ring

end SparseGridCertificate
