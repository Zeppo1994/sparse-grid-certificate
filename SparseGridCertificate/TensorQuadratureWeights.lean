import SparseGridCertificate.WhitneyQuadratureWeights
import SparseGridCertificate.TensorBlockOverlap

open scoped Classical

namespace SparseGridCertificate

/-- The scalar Cauchy–Schwarz estimate for a single Whitney block.  The
hypothesis is the one-piece quadrature error before summing the levels. -/
theorem tensor_block_quadrature_sq_le {d N : ℕ} {block : WhitneyBlock d} {r σ : ℝ}
    (hσ : 0 < σ) (hrσ : σ⁻¹ < r) (s : Finset (Fin d → ℕ))
    (hs : ∀ v ∈ s, block.SamplingBoxInterval N v)
    (ht : ∀ v ∈ s, block.exactnessLevel N < ∑ i, v i)
    (B : (Fin d → ℕ) → ℝ) (e : (Fin d → ℕ) → ℂ)
    (he : ∀ v ∈ s, ‖e v‖ ≤ 2 * (2 : ℝ) ^ (-r * block.exactnessLevel N) *
      ((2 : ℝ) ^ (-(r - σ⁻¹))) ^ ((∑ i, v i) - block.exactnessLevel N) * B v) :
    ‖∑ v ∈ s, e v‖ ^ 2 ≤
      (4 * (1 - ((2 : ℝ) ^ (-(r - σ⁻¹))) ^ 2)⁻¹) * (2 : ℝ) ^ (-2 * r * N) *
        tensorBlockWeight r block ^ 2 * ∑ v ∈ s, B v ^ 2 := by
  let L := block.exactnessLevel N
  let q := (2 : ℝ) ^ (-(r - σ⁻¹))
  let C := 2 * (2 : ℝ) ^ (-r * L)
  let G := 2 ^ block.scaleTotal
  let gap (v : Fin d → ℕ) := (∑ i, v i) - L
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
  have hE : C ^ 2 * (G : ℝ) = 4 * (2 : ℝ) ^ (-2 * r * N) * tensorBlockWeight r block ^ 2 := by
    let Lextra := overResolutionFor d block.scaleTotal
    let J := block.scaleTotal
    have hl : (L : ℝ) = (N : ℝ) + (Lextra : ℝ) := by
      change (↑(N + overResolutionDigits d block.scaleTotal) : ℝ) = _
      rw [overResolutionDigits_eq, Nat.cast_add]
    have hG : (G : ℝ) = (2 : ℝ) ^ (J : ℝ) := by
      dsimp [G, J]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have hc : C ^ 2 = 4 * (2 : ℝ) ^ (-2 * r * ((N : ℝ) + Lextra)) := by
      unfold C
      rw [mul_pow, pow_two ((2 : ℝ) ^ _), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hl]
      norm_num
      congr 2
      ring
    have hw : tensorBlockWeight r block ^ 2 = (2 : ℝ) ^ (-2 * r * (Lextra : ℝ) + J) := by
      unfold tensorBlockWeight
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
theorem tensor_quadrature_weighted_sum_le {d N : ℕ} {r K : ℝ} (hd : 2 ≤ d) (hr : 1 / 2 < r) (hK : 0 ≤ K)
    (sources : Finset (Fin d → ℕ)) (B : (Fin d → ℕ) → ℝ) (e : WhitneyBlock d → ℂ)
    (he : ∀ block ∈ whitneyBlocks d N, ‖e block‖ ^ 2 ≤ K * tensorBlockWeight r block ^ 2 *
      ∑ v ∈ sources.filter (block.SamplingBoxInterval N), B v ^ 2) :
    (∑ block ∈ whitneyBlocks d N, ‖e block‖ ^ 2 / tensorBlockWeight r block) ≤
      K * (((2 * d + 2 : ℝ) ^ (d - 1) * (d + 2)) * d *
        ∑' j : ℕ, ((j : ℝ) + 1) ^ (d - 2) *
          (2 : ℝ) ^ (-r * (overResolutionFor d j : ℝ) + (j : ℝ) / 2)) *
        ∑ v ∈ sources, B v ^ 2 := by
  classical
  let W := whitneyBlocks d N
  let w := tensorBlockWeight (d := d) r
  let R := ((2 * d + 2 : ℝ) ^ (d - 1) * (d + 2)) * d *
        ∑' j : ℕ, ((j : ℝ) + 1) ^ (d - 2) *
          (2 : ℝ) ^ (-r * (overResolutionFor d j : ℝ) + (j : ℝ) / 2)
  have hoverlap (v : Fin d → ℕ) : (∑ block ∈ W.filter (fun b => b.SamplingBoxInterval N v), w block) ≤ R :=
    tensor_block_weight_overlap hd (Finset.filter_subset _ _) hr v .sampling
      (fun b hb => (Finset.mem_filter.mp hb).2 |> WhitneyBlock.samplingBoxInterval_matchesLevel)
  calc
    _ ≤ ∑ block ∈ W, K * w block * (∑ v ∈ sources.filter (block.SamplingBoxInterval N), B v ^ 2) := by
      apply Finset.sum_le_sum
      intro b hb
      have hw := tensorBlockWeight_pos r b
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
