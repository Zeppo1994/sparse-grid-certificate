import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace SparseGridCertificate

/-- The pointwise, weighted Cauchy–Schwarz step in the proof of the Haar recovery estimate. -/
theorem weighted_sum_norm_sq_le {ι M : Type*} [SeminormedAddCommGroup M]
    (s : Finset ι) (w : ι → ℝ) (f : ι → M) (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, ‖f i‖ ^ 2 / w i := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => ‖f i‖) (f := w) (g := fun i => ‖f i‖ ^ 2 / w i)
    (fun i hi => (hw i hi).le) (fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le)
    (fun i hi => by rw [mul_div_cancel₀ _ (hw i hi).ne'])
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hc

/-- Summing geometric coefficients over a finite sampling block, using the
number of indices on each shell. -/
theorem sum_shell_weights_sq_le {ι : Type*} (s : Finset ι) (gap : ι → ℕ)
    (G : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hcard : ∀ k, (s.filter (fun i => gap i = k)).card ≤ G) :
    (∑ i ∈ s, (q ^ gap i) ^ 2) ≤ (G : ℝ) * (1 - q ^ 2)⁻¹ := by
  classical
  let t := s.image gap
  have hq₂ : q ^ 2 < 1 := by nlinarith
  have hsum := summable_geometric_of_lt_one (show 0 ≤ q ^ 2 by positivity) hq₂
  rw [← Finset.sum_fiberwise_of_maps_to' (s := s) (t := t)
    (g := gap) (fun i hi => Finset.mem_image_of_mem gap hi) (fun k => (q ^ k) ^ 2)]
  calc
    _ ≤ ∑ k ∈ t, (G : ℝ) * (q ^ 2) ^ k := by
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.sum_const, nsmul_eq_mul, ← pow_mul, Nat.mul_comm k, pow_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) (by positivity)
    _ = (G : ℝ) * ∑ k ∈ t, (q ^ 2) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (G : ℝ) * (∑' k : ℕ, (q ^ 2) ^ k) :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum t (fun _ _ => by positivity)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one (by positivity) hq₂]

/-- The finite pointwise bound on a block correction, obtained from the shell
cardinality estimate and the Cauchy–Schwarz inequality in the paper. -/
theorem block_error_sq_le {ι : Type*} (s : Finset ι) (gap : ι → ℕ) (B : ι → ℝ)
    (G : ℕ) {q C error : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hcard : ∀ k, (s.filter (fun i => gap i = k)).card ≤ G)
    (herr : |error| ≤ C * ∑ i ∈ s, q ^ gap i * B i) :
    error ^ 2 ≤ C ^ 2 * ((G : ℝ) * (1 - q ^ 2)⁻¹) * ∑ i ∈ s, B i ^ 2 := by
  have habs : error ^ 2 = |error| ^ 2 := (sq_abs error).symm
  have hsq := pow_le_pow_left₀ (abs_nonneg error) herr 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => q ^ gap i) B
  have hshell := sum_shell_weights_sq_le s gap G hq hq₁ hcard
  have hs : (∑ i ∈ s, (q ^ gap i * B i)) ^ 2 ≤
      ((G : ℝ) * (1 - q ^ 2)⁻¹) * ∑ i ∈ s, B i ^ 2 :=
    hc.trans (mul_le_mul_of_nonneg_right hshell (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [habs, mul_assoc]
  exact hsq.trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _))

end SparseGridCertificate
