import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace SparseGridCertificate

/-- The extra digits at scale `j`, with the logarithmic correction of the
manuscript in dimension `d`. -/
noncomputable def overResolutionFor (d j : ℕ) : ℕ :=
  ⌊(j : ℝ) - (d : ℝ) * Real.logb 2 ((j : ℝ) + 1)⌋₊

/-- The extra digits, computed entirely with exact natural arithmetic. -/
def overResolutionDigits (d j : ℕ) : ℕ :=
  Nat.log 2 (2 ^ j / (j + 1) ^ d)

private theorem resolution_threshold_iff (d j k : ℕ) :
    (2 : ℕ) ^ k * (j + 1) ^ d ≤ 2 ^ j ↔
      (k : ℝ) ≤ (j : ℝ) - (d : ℝ) * Real.logb 2 ((j : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hlog : (2 : ℝ) ^ Real.logb 2 ((j : ℝ) + 1) = (j : ℝ) + 1 :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  have hxpow : ((j : ℝ) + 1) ^ d =
      (2 : ℝ) ^ (Real.logb 2 ((j : ℝ) + 1) * (d : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), hlog, Real.rpow_natCast]
  have hcalc : (2 : ℝ) ^ k * ((j : ℝ) + 1) ^ d =
      (2 : ℝ) ^ ((k : ℝ) + Real.logb 2 ((j : ℝ) + 1) * (d : ℝ)) := by
    rw [hxpow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num)]
  have hcast : ((2 : ℕ) ^ k * (j + 1) ^ d ≤ 2 ^ j) ↔
      ((2 : ℝ) ^ k * ((j : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ j) := by exact_mod_cast Iff.rfl
  rw [hcast, hcalc, ← Real.rpow_natCast (2 : ℝ) j,
    Real.rpow_le_rpow_left_iff (by norm_num), mul_comm (d : ℝ) (Real.logb 2 ((j : ℝ) + 1))]
  exact le_sub_iff_add_le.symm

/-- The integer computation agrees exactly with the paper's truncated floor. -/
theorem overResolutionDigits_eq (d j : ℕ) : overResolutionDigits d j = overResolutionFor d j := by
  let t := (j : ℝ) - (d : ℝ) * Real.logb 2 ((j : ℝ) + 1)
  let m := (2 : ℕ) ^ j / (j + 1) ^ d
  have hdenom : 0 < (j + 1) ^ d := pow_pos (by omega) _
  change Nat.log 2 m = ⌊t⌋₊
  apply le_antisymm
  · by_cases hm : m = 0
    · simp [hm]
    · apply Nat.le_floor
      exact (resolution_threshold_iff d j _).mp
        ((Nat.le_div_iff_mul_le hdenom).mp (Nat.pow_log_le_self 2 hm))
  · by_cases hfloor : ⌊t⌋₊ = 0
    · simp [hfloor]
    · apply Nat.le_log_of_pow_le (by decide)
      apply (Nat.le_div_iff_mul_le hdenom).mpr
      exact (resolution_threshold_iff d j _).mpr ((Nat.le_floor_iff' hfloor).mp le_rfl)

/-- Definition 13 in two dimensions. -/
noncomputable def overResolution (j : ℕ) : ℕ := overResolutionFor 2 j

/-- The extra digits never raise the resolution above the total tile exponent. -/
theorem overResolutionFor_le (d j : ℕ) : overResolutionFor d j ≤ j := by
  apply Nat.floor_le_of_le
  have h : 0 ≤ Real.logb 2 ((j : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h]

theorem overResolution_le (j : ℕ) : overResolution j ≤ j :=
  overResolutionFor_le 2 j

/-- The per-scale bound used in the sampling-node count in Lemma 14. -/
theorem overResolutionFor_cost_le (d j : ℕ) :
    (2 : ℝ) ^ overResolutionFor d j / 2 ^ j ≤ (1 / 2 : ℝ) ^ j + 1 / ((j : ℝ) + 1) ^ d := by
  let x : ℝ := (j : ℝ) + 1
  let t : ℝ := (j : ℝ) - (d : ℝ) * Real.logb 2 x
  have hx : 0 < x := by dsimp [x]; positivity
  have hpow : (0 : ℝ) < 2 ^ j := by positivity
  change (2 : ℝ) ^ ⌊t⌋₊ / 2 ^ j ≤ (1 / 2 : ℝ) ^ j + 1 / x ^ d
  by_cases ht : 0 ≤ t
  · have hft := Nat.floor_le ht
    have hexp : (2 : ℝ) ^ ⌊t⌋₊ ≤ (2 : ℝ) ^ t := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hft
    have hform : (2 : ℝ) ^ t = (2 : ℝ) ^ j / x ^ d := by
      dsimp [t]
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
        mul_comm (d : ℝ) (Real.logb 2 x), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx,
        Real.rpow_natCast]
    rw [hform] at hexp
    calc
      _ ≤ ((2 : ℝ) ^ j / x ^ d) / 2 ^ j := div_le_div_of_nonneg_right hexp hpow.le
      _ = 1 / x ^ d := by field_simp
      _ ≤ (1 / 2 : ℝ) ^ j + 1 / x ^ d := le_add_of_nonneg_left (by positivity)
  · have hfloor : ⌊t⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge ht)
    rw [hfloor, pow_zero, div_pow, one_pow]
    have hn : (0 : ℝ) ≤ 1 / x ^ d := by positivity
    linarith

theorem overResolution_cost_le (j : ℕ) :
    (2 : ℝ) ^ overResolution j / 2 ^ j ≤ (1 / 2 : ℝ) ^ j + 1 / ((j : ℝ) + 1) ^ 2 :=
  overResolutionFor_cost_le 2 j

private theorem summable_shifted_power_geometric {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (k : ℕ) : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ k * q ^ j) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ k * q ^ j) := by
    refine (summable_norm_pow_mul_geometric_of_norm_lt_one k
      (r := q) (by simpa [Real.norm_eq_abs, abs_of_pos hq] using hq₁)).congr (fun j => ?_)
    exact Real.norm_of_nonneg (by positivity)
  have hshift : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ k * q ^ (j + 1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
  refine (hshift.mul_right q⁻¹).congr (fun j => ?_)
  rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]

/-- The sample budget series in the higher-dimensional extension, including
the polynomial majorant on the number of scale tuples. -/
theorem summable_overResolutionFor_cost (d : ℕ) (hd : 2 ≤ d) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (d - 2) * ((2 : ℝ) ^ overResolutionFor d j / 2 ^ j)) := by
  have hgeom := summable_shifted_power_geometric (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (d - 2)
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    have hs' := (Real.summable_one_div_nat_add_rpow (1 : ℝ) 2).2 (by norm_num)
    refine hs'.congr (fun j => ?_)
    rw [abs_of_nonneg (by positivity), Real.rpow_two]
  apply (hgeom.add hs).of_nonneg_of_le (fun _ => by positivity)
  intro j
  let x : ℝ := (j : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  change x ^ (d - 2) * _ ≤ x ^ (d - 2) * (1 / 2 : ℝ) ^ j + 1 / x ^ 2
  calc
    _ ≤ x ^ (d - 2) * ((1 / 2 : ℝ) ^ j + 1 / x ^ d) :=
      mul_le_mul_of_nonneg_left (overResolutionFor_cost_le d j) (by positivity)
    _ = _ := by
      rw [mul_add]
      congr 1
      have he : x ^ d = x ^ (d - 2) * x ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hd]
      rw [he]
      field_simp [hx.ne']

/-- The per-scale cost estimate in two dimensions. -/
theorem summable_overResolution_cost :
    Summable (fun j : ℕ => (2 : ℝ) ^ overResolution j / 2 ^ j) := by
  simpa [overResolution] using summable_overResolutionFor_cost 2 (by decide)

private theorem overResolutionFor_error_le (d j : ℕ) {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (-r * (overResolutionFor d j : ℝ) + (j : ℝ) / 2) ≤
      (2 : ℝ) ^ r * (((j : ℝ) + 1) ^ ⌈(d : ℝ) * r⌉₊ *
        ((2 : ℝ) ^ (-(r - 1 / 2))) ^ j) := by
  let q : ℝ := (2 : ℝ) ^ (-(r - 1 / 2))
  let k := ⌈(d : ℝ) * r⌉₊
  let x : ℝ := (j : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hxpos : 0 < x := by linarith
  have hfloor :
      (j : ℝ) - (d : ℝ) * Real.logb 2 x < (overResolutionFor d j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have he : -r * (overResolutionFor d j : ℝ) + (j : ℝ) / 2 ≤
      r + Real.logb 2 x * ((d : ℝ) * r) + (-(r - 1 / 2)) * (j : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hfloor.le hr.le]
  have hpow : (0 : ℝ) < 2 := by norm_num
  have hlog : (2 : ℝ) ^ Real.logb 2 x = x :=
    Real.rpow_logb hpow (by norm_num) hxpos
  have hk : (d : ℝ) * r ≤ (k : ℝ) := Nat.le_ceil _
  calc
    _ ≤ (2 : ℝ) ^ (r + Real.logb 2 x * ((d : ℝ) * r) + (-(r - 1 / 2)) * (j : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = (2 : ℝ) ^ r * (x ^ ((d : ℝ) * r) * q ^ j) := by
      rw [Real.rpow_add hpow, Real.rpow_add hpow, Real.rpow_mul hpow.le, hlog,
        Real.rpow_mul_natCast hpow.le]
      simp only [q, mul_assoc]
    _ ≤ (2 : ℝ) ^ r * (x ^ k * q ^ j) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx hk
      rw [Real.rpow_natCast] at h
      gcongr

/-- The higher-dimensional overlap series converges for `r > 1/2`. -/
theorem summable_overResolutionFor_error (d : ℕ) (r : ℝ) (hr : 1 / 2 < r) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (d - 2) *
      (2 : ℝ) ^ (-r * (overResolutionFor d j : ℝ) + (j : ℝ) / 2)) := by
  let q := (2 : ℝ) ^ (-(r - 1 / 2))
  let k := ⌈(d : ℝ) * r⌉₊
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 := by
    dsimp [q]
    convert Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -(r - 1 / 2) < 0 by linarith) using 1
    simp
  have hsum := (summable_shifted_power_geometric hq hq₁ (d - 2 + k)).mul_left ((2 : ℝ) ^ r)
  apply hsum.of_nonneg_of_le (fun _ => by positivity)
  intro j
  have he := overResolutionFor_error_le d j (show 0 < r by linarith)
  calc
    _ ≤ ((j : ℝ) + 1) ^ (d - 2) * ((2 : ℝ) ^ r * (((j : ℝ) + 1) ^ k * q ^ j)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- The two-dimensional error-weight series in Lemma 14. -/
theorem summable_overResolution_error (r : ℝ) (hr : 1 / 2 < r) :
    Summable (fun j : ℕ => (2 : ℝ) ^ (-r * (overResolution j : ℝ) + (j : ℝ) / 2)) := by
  simpa [overResolution] using summable_overResolutionFor_error 2 r hr

end SparseGridCertificate
