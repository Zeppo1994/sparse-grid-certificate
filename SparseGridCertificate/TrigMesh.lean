import TauCeti.Analysis.PSeries.Shifted
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Filter

namespace SparseGridCertificate

/-- The fixed comparison sequence for uniform translates of the integer
mesh has finite total mass. -/
theorem trig_mesh_reference_summable :
    Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have h := TauCeti.summable_one_add_abs_int_rpow (r := -2) (by norm_num)
  apply h.congr
  intro n
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]

/-- A translated inverse-square weight is bounded by four times a fixed
integer-lattice weight after shifting by the integer part of the translate. -/
theorem trig_mesh_inverse_square_pointwise (x : ℝ) (n : ℤ) :
    ((1 + |x - n|) ^ 2)⁻¹ ≤
      4 * ((1 + |((⌊x⌋ - n : ℤ) : ℝ)|) ^ 2)⁻¹ := by
  have hfrac : |x - (⌊x⌋ : ℝ)| ≤ 1 := by
    rw [abs_le]
    have h₁ := Int.floor_le x
    have h₂ := Int.lt_floor_add_one x
    constructor <;> linarith
  have htri := abs_sub_le (⌊x⌋ : ℝ) x (n : ℝ)
  have hbase : 1 + |((⌊x⌋ - n : ℤ) : ℝ)| ≤ 2 * (1 + |x - n|) := by
    push_cast
    rw [abs_sub_comm (⌊x⌋ : ℝ) x] at htri
    linarith [abs_nonneg (x - n)]
  have hsq : (1 + |((⌊x⌋ - n : ℤ) : ℝ)|) ^ 2 ≤ 4 * (1 + |x - n|) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + |((⌊x⌋ - n : ℤ) : ℝ)| by positivity) hbase 2
    nlinarith
  have ha : 0 < (1 + |x - n|) ^ 2 := by positivity
  have hb : 0 < (1 + |((⌊x⌋ - n : ℤ) : ℝ)|) ^ 2 := by positivity
  calc
    _ = 1 / (1 + |x - n|) ^ 2 := by rw [one_div]
    _ ≤ 4 / (1 + |((⌊x⌋ - n : ℤ) : ℝ)|) ^ 2 := (div_le_div_iff₀ ha hb).2 (by nlinarith)
    _ = _ := by rw [div_eq_mul_inv]

/-- A uniform inverse-square bound for a shifted one-dimensional integer
mesh, with an explicit finite constant independent of the shift. -/
theorem trig_mesh_inverse_square_sum_le (x : ℝ) :
    ∑' n : ℤ, ((1 + |x - n|) ^ 2)⁻¹ ≤
      4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  let w : ℤ → ℝ := fun n => ((1 + |(n : ℝ)|) ^ 2)⁻¹
  let e : ℤ ≃ ℤ := Equiv.subLeft ⌊x⌋
  have hcomp : Summable (fun n : ℤ => 4 * w (e n)) :=
    (e.summable_iff.2 trig_mesh_reference_summable).mul_left 4
  have hs : Summable (fun n : ℤ => ((1 + |x - n|) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (trig_mesh_inverse_square_pointwise x) hcomp
  calc
    _ ≤ ∑' n : ℤ, 4 * w (e n) := hs.tsum_le_tsum (trig_mesh_inverse_square_pointwise x) hcomp
    _ = 4 * ∑' n : ℤ, w (e n) := tsum_mul_left
    _ = _ := by rw [e.tsum_eq w]

/-- Every inverse power of order at least two has the same uniform
shifted-mesh majorant. -/
theorem trig_mesh_inverse_rpow_pointwise (b : ℝ) (hb : 2 ≤ b) (x : ℝ) (n : ℤ) :
    (1 + |x - n|) ^ (-b) ≤ ((1 + |x - n|) ^ 2)⁻¹ := by
  calc
    _ ≤ (1 + |x - n|) ^ (-(2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (x - n)])
      linarith
    _ = _ := by rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]

/-- The periodized decay weights of every order at least two are summable
and uniformly bounded over all real shifts. -/
theorem trig_mesh_inverse_rpow_sum_le (b : ℝ) (hb : 2 ≤ b) (x : ℝ) :
    ∑' n : ℤ, (1 + |x - n|) ^ (-b) ≤
      4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  let w : ℤ → ℝ := fun n => ((1 + |(n : ℝ)|) ^ 2)⁻¹
  let e : ℤ ≃ ℤ := Equiv.subLeft ⌊x⌋
  have hcomp : Summable (fun n : ℤ => 4 * w (e n)) :=
    (e.summable_iff.2 trig_mesh_reference_summable).mul_left 4
  have hbound (n : ℤ) : (1 + |x - n|) ^ (-b) ≤ 4 * w (e n) :=
    (trig_mesh_inverse_rpow_pointwise b hb x n).trans (trig_mesh_inverse_square_pointwise x n)
  have hs : Summable (fun n : ℤ => (1 + |x - n|) ^ (-b)) :=
    Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) hbound hcomp
  calc
    _ ≤ ∑' n : ℤ, 4 * w (e n) := hs.tsum_le_tsum hbound hcomp
    _ = 4 * ∑' n : ℤ, w (e n) := tsum_mul_left
    _ = _ := by rw [e.tsum_eq w]

/-- The shifted inverse-power mesh weights are summable for every b≥2. -/
theorem trig_mesh_inverse_rpow_summable (b : ℝ) (hb : 2 ≤ b) (x : ℝ) :
    Summable (fun n : ℤ => (1 + |x - n|) ^ (-b)) := by
  let w : ℤ → ℝ := fun n => ((1 + |(n : ℝ)|) ^ 2)⁻¹
  let e : ℤ ≃ ℤ := Equiv.subLeft ⌊x⌋
  have hcomp : Summable (fun n : ℤ => 4 * w (e n)) :=
    (e.summable_iff.2 trig_mesh_reference_summable).mul_left 4
  have hbound (n : ℤ) : (1 + |x - n|) ^ (-b) ≤ 4 * w (e n) :=
    (trig_mesh_inverse_rpow_pointwise b hb x n).trans (trig_mesh_inverse_square_pointwise x n)
  exact Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) hbound hcomp

/-- The Peetre weight at frequency k is bounded by the sample-scale weight,
with the expected growth factor at coarse sampling levels. -/
theorem trig_mesh_weight_scale_le (j k : ℕ) (a t : ℝ) (ha : 0 ≤ a) :
    (1 + (2 : ℝ) ^ k * |t|) ^ a ≤
      ((2 : ℝ) ^ (k - j)) ^ a * (1 + (2 : ℝ) ^ j * |t|) ^ a := by
  have hB : (1 : ℝ) ≤ 2 ^ (k - j) := one_le_pow₀ (by norm_num)
  have hp : (2 : ℝ) ^ k ≤ 2 ^ (k - j) * 2 ^ j := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  have hw : 1 + (2 : ℝ) ^ k * |t| ≤ 2 ^ (k - j) * (1 + (2 : ℝ) ^ j * |t|) := by
    have ht := mul_le_mul_of_nonneg_right hp (abs_nonneg t)
    nlinarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (k - j)) (abs_nonneg t)]
  calc
    _ ≤ ((2 : ℝ) ^ (k - j) * (1 + (2 : ℝ) ^ j * |t|)) ^ a :=
      Real.rpow_le_rpow (by positivity) hw ha
    _ = _ := Real.mul_rpow (by positivity) (by positivity)

/-- After multiplying by a rapidly decaying kernel, the remaining mesh
weight has order `M-a`. -/
theorem trig_mesh_weight_times_decay (j k M : ℕ) (a t : ℝ) (ha : 0 ≤ a) :
    (1 + (2 : ℝ) ^ k * |t|) ^ a * (1 + (2 : ℝ) ^ j * |t|) ^ (-(M : ℝ)) ≤
      ((2 : ℝ) ^ (k - j)) ^ a * (1 + (2 : ℝ) ^ j * |t|) ^ (-((M : ℝ) - a)) := by
  have hw := trig_mesh_weight_scale_le j k a t ha
  calc
    _ ≤ (((2 : ℝ) ^ (k - j)) ^ a * (1 + (2 : ℝ) ^ j * |t|) ^ a) *
        (1 + (2 : ℝ) ^ j * |t|) ^ (-(M : ℝ)) :=
      mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add (by positivity)]
      congr 1
      ring

end SparseGridCertificate
