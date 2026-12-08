import SparseGridCertificate.WhitneyBoxGeometry
import SparseGridCertificate.BlockError

open scoped Classical

namespace SparseGridCertificate

/-- The nonpivot tile lengths bound the number of sampling levels on
any shell in the sampling interval. -/
theorem WhitneyBlock.samplingBox_shell_card_le {d N L : ℕ} {block : WhitneyBlock d}
    (s : Finset (Fin d → ℕ)) (hs : ∀ v ∈ s, block.SamplingBoxInterval N v)
    (hL : ∀ v ∈ s, (∑ i, v i) = L) : s.card ≤ 2 ^ block.scaleTotal := by
  rw [← block.tile_volume_eq_power]
  apply shell_card_le_product block.pivot (fun i => (block.tiles i).rightIndex * (block.tiles i).length)
    (fun i => (block.tiles i).length) s hL
  intro v hv i
  let tile := block.tiles i
  have h := (hs v hv).2 i
  have hp : 0 < (tile.rightIndex + 1) * tile.length := by dsimp [WhitneyTile.length]; positivity
  change tile.rightIndex * tile.length ≤ v i ∧ v i < tile.rightIndex * tile.length + tile.length
  refine ⟨h.1, ?_⟩
  have hv : v i ≤ (tile.rightIndex + 1) * tile.length - 1 := h.2
  rw [Nat.add_mul, one_mul] at hv hp
  omega

private theorem planarBlockWeight_pos (r : ℝ) (block : WhitneyBlock 2) :
    0 < planarBlockWeight r block := by unfold planarBlockWeight; positivity

/-- The scalar Cauchy–Schwarz estimate for a single Whitney block.  The
hypothesis is the one-piece quadrature error before summing the levels. -/
theorem planar_block_quadrature_sq_le {N : ℕ} {block : WhitneyBlock 2} {r σ : ℝ}
    (hσ : 0 < σ) (hrσ : σ⁻¹ < r) (s : Finset (Fin 2 → ℕ))
    (hs : ∀ v ∈ s, block.SamplingBoxInterval N v)
    (ht : ∀ v ∈ s, block.exactnessLevel N < ∑ i, v i)
    (B : (Fin 2 → ℕ) → ℝ) (e : (Fin 2 → ℕ) → ℂ)
    (he : ∀ v ∈ s, ‖e v‖ ≤ 2 * (2 : ℝ) ^ (-r * block.exactnessLevel N) *
      ((2 : ℝ) ^ (-(r - σ⁻¹))) ^ ((∑ i, v i) - block.exactnessLevel N) * B v) :
    ‖∑ v ∈ s, e v‖ ^ 2 ≤
      (4 * (1 - ((2 : ℝ) ^ (-(r - σ⁻¹))) ^ 2)⁻¹) * (2 : ℝ) ^ (-2 * r * N) *
        planarBlockWeight r block ^ 2 * ∑ v ∈ s, B v ^ 2 := by
  let L := block.exactnessLevel N
  let q := (2 : ℝ) ^ (-(r - σ⁻¹))
  let C := 2 * (2 : ℝ) ^ (-r * L)
  let G := 2 ^ block.scaleTotal
  let gap (v : Fin 2 → ℕ) := (∑ i, v i) - L
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by
    change (2 : ℝ) ^ (-(r - σ⁻¹)) < 1
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (sub_pos.mpr hrσ))
  have hcard (k : ℕ) : (s.filter (fun v => gap v = k)).card ≤ G := by
    apply block.samplingBox_shell_card_le (L := L + k) _ (fun v hv => hs v (Finset.mem_filter.mp hv).1)
    intro v hv
    have heq := (Finset.mem_filter.mp hv).2
    have hlt : L < ∑ i, v i := ht v (Finset.mem_filter.mp hv).1
    unfold gap at heq
    omega
  have herr : |‖∑ v ∈ s, e v‖| ≤ C * ∑ v ∈ s, q ^ gap v * B v := by
    rw [abs_of_nonneg (norm_nonneg _), Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => by simpa only [C, q, gap, mul_assoc] using he v hv)
  have h := block_error_sq_le s gap B G hq hq₁ hcard herr
  refine h.trans_eq ?_
  have hE : C ^ 2 * (G : ℝ) = 4 * (2 : ℝ) ^ (-2 * r * N) * planarBlockWeight r block ^ 2 := by
    let Lextra := overResolution block.scaleTotal
    let J := block.scaleTotal
    have hl : (L : ℝ) = (N : ℝ) + (Lextra : ℝ) := by
      change (↑(N + overResolutionDigits 2 block.scaleTotal) : ℝ) = _
      rw [overResolutionDigits_eq, ← overResolution, Nat.cast_add]
    have hG : (G : ℝ) = (2 : ℝ) ^ (J : ℝ) := by
      dsimp [G, J]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have hc : C ^ 2 = 4 * (2 : ℝ) ^ (-2 * r * ((N : ℝ) + Lextra)) := by
      unfold C
      rw [mul_pow, pow_two ((2 : ℝ) ^ _), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hl]
      norm_num
      congr 2
      ring
    have hw : planarBlockWeight r block ^ 2 = (2 : ℝ) ^ (-2 * r * (Lextra : ℝ) + J) := by
      unfold planarBlockWeight
      rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      change (2 : ℝ) ^ ((-r * (Lextra : ℝ) + J / 2) + (-r * (Lextra : ℝ) + J / 2)) = _
      congr 1
      ring
    rw [hc, hG, hw]
    simp only [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  calc
    _ = (C ^ 2 * (G : ℝ)) * (1 - q ^ 2)⁻¹ * ∑ v ∈ s, B v ^ 2 := by ring
    _ = _ := by rw [hE]; dsimp [q]; ring

/-- Summing the pointwise squared block errors uses the already checked
weighted overlap bound for the actual sampling intervals. -/
theorem planar_quadrature_weighted_sum_le {N : ℕ} {r K : ℝ} (hr : 1 / 2 < r) (hK : 0 ≤ K)
    (sources : Finset (Fin 2 → ℕ)) (B : (Fin 2 → ℕ) → ℝ) (e : WhitneyBlock 2 → ℂ)
    (he : ∀ block ∈ whitneyBlocks 2 N, ‖e block‖ ^ 2 ≤ K * planarBlockWeight r block ^ 2 *
      ∑ v ∈ sources.filter (block.SamplingBoxInterval N), B v ^ 2) :
    (∑ block ∈ whitneyBlocks 2 N, ‖e block‖ ^ 2 / planarBlockWeight r block) ≤
      K * (48 * ∑' j : ℕ, (2 : ℝ) ^ (-r * (overResolution j : ℝ) + (j : ℝ) / 2)) *
        ∑ v ∈ sources, B v ^ 2 := by
  classical
  let W := whitneyBlocks 2 N
  let w := planarBlockWeight r
  let R := 48 * ∑' j : ℕ, (2 : ℝ) ^ (-r * (overResolution j : ℝ) + (j : ℝ) / 2)
  have hoverlap (v : Fin 2 → ℕ) : (∑ block ∈ W.filter (fun b => b.SamplingBoxInterval N v), w block) ≤ R :=
    planar_block_weight_overlap (Finset.filter_subset _ _) hr v .sampling
      (fun b hb => (Finset.mem_filter.mp hb).2 |> WhitneyBlock.samplingBoxInterval_matchesLevel)
  calc
    _ ≤ ∑ block ∈ W, K * w block * (∑ v ∈ sources.filter (block.SamplingBoxInterval N), B v ^ 2) := by
      apply Finset.sum_le_sum
      intro b hb
      have hw := planarBlockWeight_pos r b
      apply (div_le_iff₀ hw).mpr
      convert he b hb using 1
      ring
    _ = K * ∑ v ∈ sources, B v ^ 2 * ∑ b ∈ W.filter (fun b => b.SamplingBoxInterval N v), w b := by
      simp only [Finset.sum_filter, Finset.mul_sum]
      simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> ring
    _ ≤ _ := by
      change _ ≤ K * R * ∑ v ∈ sources, B v ^ 2
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK
      have heq : R * (∑ v ∈ sources, B v ^ 2) = ∑ v ∈ sources, R * B v ^ 2 := Finset.mul_sum _ _ _
      rw [heq]
      exact Finset.sum_le_sum fun v _ => (mul_le_mul_of_nonneg_left (hoverlap v) (sq_nonneg _)).trans_eq (mul_comm _ _)

end SparseGridCertificate
