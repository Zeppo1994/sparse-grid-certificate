import SparseGridCertificate.RecoveryBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped ENNReal

namespace SparseGridCertificate

private def samplingBudget (C d N : ℕ) : ℕ := C * (N + 1) ^ d * 2 ^ N

/-- A level with a prescribed sample budget can be chosen with reciprocal
bandwidth of order `(log M)^d/M`. -/
theorem exists_sampling_level_under_budget (C d M : ℕ) (hC : 0 < C) (hCM : C ≤ M) (hM : 2 ≤ M) :
    ∃ N : ℕ, C * (N + 1) ^ d * 2 ^ N ≤ M ∧ ((2 : ℝ) ^ N)⁻¹ ≤
      (2 * C * (3 * Real.log M / Real.log 2) ^ d) / M := by
  let P (n : ℕ) := M < samplingBudget C d n
  have hex : ∃ n, P n := by
    refine ⟨M, (Nat.lt_two_pow_self (n := M)).trans_le ?_⟩
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hC (Nat.pow_pos (Nat.succ_pos M)))
  let t := Nat.find hex
  have ht := Nat.find_spec hex
  have ht₀ : 0 < t := by
    by_contra! h
    have he : t = 0 := by omega
    change M < samplingBudget C d t at ht
    rw [he] at ht
    simp [samplingBudget] at ht
    exact (not_lt_of_ge hCM) ht
  let N := t - 1
  have hN : samplingBudget C d N ≤ M := by
    apply Nat.le_of_not_gt
    exact Nat.find_min hex (show N < t by dsimp [N]; omega)
  have htN : t = N + 1 := by dsimp [N]; omega
  refine ⟨N, hN, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMreal : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMlarge : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have hpow : (2 : ℝ) ^ N ≤ M := by
    exact_mod_cast (Nat.le_mul_of_pos_left (2 ^ N) (Nat.mul_pos hC (Nat.pow_pos (Nat.succ_pos N)))).trans hN
  have hNlog : (N : ℝ) * Real.log 2 ≤ Real.log M := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hNlog' : (N : ℝ) + 2 ≤ 3 * Real.log M / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    nlinarith [hMlarge, hNlog]
  have hbig : (M : ℝ) < (C : ℝ) * ((N : ℝ) + 2) ^ d * ((2 : ℝ) ^ N * 2) := by
    change M < samplingBudget C d t at ht
    rw [htN, samplingBudget, pow_succ] at ht
    exact_mod_cast ht
  have hbase : 0 < (2 : ℝ) ^ N := by positivity
  apply (le_div_iff₀ hMreal).mpr
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hbase).mpr
  calc
    _ ≤ (2 * (C : ℝ) * ((N : ℝ) + 2) ^ d) * (2 : ℝ) ^ N := by
      refine hbig.le.trans_eq ?_
      ring
    _ ≤ _ := by
      gcongr

/-- The order bound at a sample budget, raised to the smoothness exponent. -/
theorem recoveryDecay_le_samplingRate {r : ℝ} (hr : 0 ≤ r) {C d M N : ℕ} (hM : 0 < M)
    (h : ((2 : ℝ) ^ N)⁻¹ ≤ (2 * C * (3 * Real.log M / Real.log 2) ^ d) / M) :
    recoveryDecay r N ≤ ENNReal.ofReal (((2 * C * (3 * Real.log M / Real.log 2) ^ d) / M) ^ r) := by
  unfold recoveryDecay
  apply ENNReal.ofReal_le_ofReal
  have he : ((2 : ℝ) ^ (-r * N)) = (((2 : ℝ) ^ N)⁻¹) ^ r := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [he]
  exact Real.rpow_le_rpow (by positivity) h hr

end SparseGridCertificate
