import FunctionSpaces.Analysis.Maximal.HardyLittlewoodMaximal
import Mathlib.Tactic

open MeasureTheory Metric Set
open scoped ENNReal

namespace SparseGridCertificate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem shell_decay_le {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : 0 ≤ s)
    {i : ℕ} {y : V} (hy : y ∈ Rd.dyadicShell ρ i) :
    ENNReal.ofReal (1 + ‖y‖ / ρ) ^ (-s) ≤ ((2 : ℝ≥0∞) ^ (-s)) ^ i := by
  have hscale : (2 : ℝ) ^ i ≤ 1 + ‖y‖ / ρ := by
    rcases hy.2 with hi | hi
    · simp [hi, div_nonneg (norm_nonneg y) hρ.le]
    · have h := (le_div_iff₀ hρ).mpr hi
      linarith
  have hpow : (2 : ℝ≥0∞) ^ i ≤ ENNReal.ofReal (1 + ‖y‖ / ρ) := by
    exact_mod_cast (show ENNReal.ofReal ((2 : ℝ) ^ i) ≤ ENNReal.ofReal (1 + ‖y‖ / ρ)
      from ENNReal.ofReal_le_ofReal hscale)
  have he : (((2 : ℝ≥0∞) ^ i) ^ (-s)) = ((2 : ℝ≥0∞) ^ (-s)) ^ i := by
    rw [← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]
  rw [← he]
  simp only [ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hpow hs)

private theorem shell_geometric_weight (i n : ℕ) (s : ℝ) :
    (((2 : ℝ≥0∞) ^ (-s)) ^ i) * 2 ^ ((i + 1) * n) =
      2 ^ n * ((2 : ℝ≥0∞) ^ ((n : ℝ) - s)) ^ i := by
  rw [Nat.add_mul, one_mul, pow_add, pow_mul]
  have h : (2 : ℝ≥0∞) ^ ((n : ℝ) - s) = 2 ^ n * (2 : ℝ≥0∞) ^ (-s) := by
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.rpow_natCast]
  rw [h, mul_pow, ← pow_mul, Nat.mul_comm i n, pow_mul]
  ring

/-- Ullrich's dyadic-shell argument for the real decay exponents used by the
Peetre inequality. The prefactor can incorporate the scale of the kernel. -/
theorem lintegral_mul_le_maximal_of_real_decay {K : V → ℝ≥0∞}
    {A : ℝ≥0∞} (hA : A ≠ ∞) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs : (Module.finrank ℝ V : ℝ) < s)
    (hK : ∀ y, K y ≤ A * ENNReal.ofReal (1 + ‖y‖ / ρ) ^ (-s))
    (g : V → ℝ≥0∞) (x : V) :
    (∫⁻ y, K y * g (x - y)) ≤
      (A * volume (ball (0 : V) ρ) * 2 ^ Module.finrank ℝ V *
        (1 - (2 : ℝ≥0∞) ^ (Module.finrank ℝ V - s))⁻¹) * Rd.maximalFunction g x := by
  let n := Module.finrank ℝ V
  let rate := (2 : ℝ≥0∞) ^ ((n : ℝ) - s)
  let C := A * volume (ball (0 : V) ρ) * 2 ^ n * Rd.maximalFunction g x
  have hs0 : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
  have hrw (i : ℕ) :
      ∫⁻ y in Rd.dyadicShell ρ i, K y * g (x - y) ≤ C * rate ^ i := by
    let B := A * ((2 : ℝ≥0∞) ^ (-s)) ^ i
    have hB : B ≠ ∞ :=
      ENNReal.mul_ne_top hA (ENNReal.pow_ne_top
        (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top))
    rw [← lintegral_indicator (Rd.measurableSet_dyadicShell ρ i)]
    have he (y : V) : (Rd.dyadicShell ρ i).indicator (fun z => K z * g (x - z)) y =
        (Rd.dyadicShell ρ i).indicator K y * g (x - y) := by
      by_cases hy : y ∈ Rd.dyadicShell ρ i <;> simp [hy]
    simp_rw [he]
    calc
      _ ≤ B * volume (ball (0 : V) (2 ^ (i + 1) * ρ)) * Rd.maximalFunction g x := by
        apply Rd.lintegral_mul_le_maximalFunction_of_ball hB _ (by positivity)
        intro y
        by_cases hy : y ∈ Rd.dyadicShell ρ i
        · rw [indicator_of_mem hy, indicator_of_mem (mem_ball_zero_iff.mpr hy.1),
            Pi.one_apply, mul_one]
          exact (hK y).trans (mul_le_mul_right (shell_decay_le hρ hs0 hy) A)
        · simp [hy]
      _ = C * rate ^ i := by
        rw [Rd.volume_ball_two_pow_mul]
        change A * (((2 : ℝ≥0∞) ^ (-s)) ^ i) *
            (2 ^ ((i + 1) * n) * volume (ball (0 : V) ρ)) * Rd.maximalFunction g x = _
        calc
          _ = A * volume (ball (0 : V) ρ) * Rd.maximalFunction g x *
              ((((2 : ℝ≥0∞) ^ (-s)) ^ i) * 2 ^ ((i + 1) * n)) := by ac_rfl
          _ = _ := by
            rw [shell_geometric_weight]
            dsimp [C, rate]
            ac_rfl
  calc
    _ = ∫⁻ y in ⋃ i, Rd.dyadicShell ρ i, K y * g (x - y) := by
      rw [Rd.iUnion_dyadicShell hρ, Measure.restrict_univ]
    _ ≤ ∑' i, ∫⁻ y in Rd.dyadicShell ρ i, K y * g (x - y) := lintegral_iUnion_le _ _
    _ ≤ ∑' i, C * rate ^ i := tsum_le_tsum hrw
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      dsimp [C, rate]
      ac_rfl

/-- The constant in the real-decay maximal estimate is finite above the
dimension, the threshold for the geometric series. -/
theorem real_decay_maximal_const_ne_top {ρ s : ℝ}
    (hs : (Module.finrank ℝ V : ℝ) < s) {A : ℝ≥0∞} (hA : A ≠ ∞) :
    A * volume (ball (0 : V) ρ) * 2 ^ Module.finrank ℝ V *
      (1 - (2 : ℝ≥0∞) ^ (Module.finrank ℝ V - s))⁻¹ ≠ ∞ := by
  have hr : (2 : ℝ≥0∞) ^ ((Module.finrank ℝ V : ℝ) - s) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg ENNReal.one_lt_two (sub_neg.mpr hs)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hA measure_ball_ne_top) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr).ne')

end SparseGridCertificate
