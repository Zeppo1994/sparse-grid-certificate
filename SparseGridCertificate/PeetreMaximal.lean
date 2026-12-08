import SparseGridCertificate.MaximalKernelDecay
import SparseGridCertificate.WeightedIntegral
import FunctionSpaces.Rd.LocalMeans.KernelMajorants

open MeasureTheory Metric
open scoped ENNReal

namespace SparseGridCertificate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The spatial weight at radius `ρ` in the Peetre maximal inequality. -/
noncomputable def peetreWeight (ρ : ℝ) (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + ‖x‖ / ρ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem peetreWeight_positive {ρ : ℝ} (hρ : 0 < ρ) (x : V) : 0 < peetreWeight ρ x :=
  ENNReal.ofReal_pos.mpr (by positivity)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem peetreWeight_le_mul {ρ : ℝ} (hρ : 0 < ρ) (u v : V) :
    peetreWeight ρ (u + v) ≤ peetreWeight ρ u * peetreWeight ρ v := by
  unfold peetreWeight
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 1 + (‖u‖ / ρ + ‖v‖ / ρ) := by
      rw [← add_div]
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by
      nlinarith [mul_nonneg (div_nonneg (norm_nonneg u) hρ.le) (div_nonneg (norm_nonneg v) hρ.le)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem peetreWeight_mul_inv_rpow_le {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : 0 ≤ s)
    (u v : V) :
    ((peetreWeight ρ u) ^ s)⁻¹ * ((peetreWeight ρ v) ^ s)⁻¹ ≤
      (peetreWeight ρ (u + v)) ^ (-s) := by
  rw [ENNReal.rpow_neg, ← ENNReal.mul_inv
      (Or.inl (ENNReal.rpow_pos_of_nonneg (peetreWeight_positive hρ u) hs).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top)),
    ← ENNReal.mul_rpow_of_nonneg _ _ hs]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (peetreWeight_le_mul hρ u v) hs)

/-- A reproducing convolution gives the Peetre maximal estimate at any
displacement. The range `s > dim V` gives a finite constant. -/
theorem reproducing_peetre_le_maximal {ρ s σ : ℝ} (hρ : 0 < ρ)
    (hs : (Module.finrank ℝ V : ℝ) < s) (hσ : 1 < σ)
    (K g : V → ℂ) (hK : Measurable K) (hg : Measurable g)
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hdecay : ∀ t, ‖K t‖ₑ ≤ A * (peetreWeight ρ t ^ s)⁻¹)
    (hreproduce : ∀ y, g y = ∫ t, K t * g (y - t)) (x y : V) :
    ‖g y‖ₑ ^ σ * (peetreWeight ρ (x - y) ^ s)⁻¹ ≤
      ((∫⁻ t, ‖K t‖ₑ) ^ (σ - 1) *
        (A * volume (ball (0 : V) ρ) * 2 ^ Module.finrank ℝ V *
          (1 - (2 : ℝ≥0∞) ^ (Module.finrank ℝ V - s))⁻¹)) *
        Rd.maximalFunction (fun z => ‖g z‖ₑ ^ σ) x := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
  let D := A * volume (ball (0 : V) ρ) * 2 ^ Module.finrank ℝ V *
    (1 - (2 : ℝ≥0∞) ^ (Module.finrank ℝ V - s))⁻¹
  let mass := (∫⁻ t, ‖K t‖ₑ) ^ (σ - 1)
  have hnorm := eNorm_integral_mul_rpow_le (μ := volume) hσ (K := K) (g := fun t => g (y - t))
    hK.aemeasurable (hg.comp (measurable_const.sub measurable_id)).aemeasurable
  rw [← hreproduce y] at hnorm
  have hweight : (peetreWeight ρ (x - y) ^ s)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos_of_nonneg (peetreWeight_positive hρ _) hs0).ne'
  let H := fun v : V => peetreWeight ρ v ^ (-s)
  calc
    _ ≤ (mass * ∫⁻ t, ‖K t‖ₑ * ‖g (y - t)‖ₑ ^ σ) * (peetreWeight ρ (x - y) ^ s)⁻¹ :=
      mul_le_mul_left hnorm _
    _ = mass * ∫⁻ t, (peetreWeight ρ (x - y) ^ s)⁻¹ * (‖K t‖ₑ * ‖g (y - t)‖ₑ ^ σ) := by
      rw [lintegral_const_mul' _ _ hweight]
      ac_rfl
    _ ≤ mass * ∫⁻ t, (A * H (t + (x - y))) * ‖g (y - t)‖ₑ ^ σ := by
      refine mul_le_mul_right (lintegral_mono fun t => ?_) _
      calc
        _ ≤ (peetreWeight ρ (x - y) ^ s)⁻¹ * ((A * (peetreWeight ρ t ^ s)⁻¹) *
            ‖g (y - t)‖ₑ ^ σ) := by
          exact mul_le_mul_right (mul_le_mul_left (hdecay t) _) _
        _ = (A * ((peetreWeight ρ t ^ s)⁻¹ *
            (peetreWeight ρ (x - y) ^ s)⁻¹)) * ‖g (y - t)‖ₑ ^ σ := by ac_rfl
        _ ≤ _ :=
          mul_le_mul_left (mul_le_mul_right (peetreWeight_mul_inv_rpow_le hρ hs0 _ _) _) _
    _ = mass * ∫⁻ v, (A * H v) * ‖g (x - v)‖ₑ ^ σ := by
      rw [← lintegral_add_right_eq_self (fun v => (A * H v) * ‖g (x - v)‖ₑ ^ σ) (x - y)]
      apply congrArg (mass * ·)
      apply lintegral_congr
      intro t
      rw [show x - (t + (x - y)) = y - t by abel]
    _ ≤ mass * (D * Rd.maximalFunction (fun z => ‖g z‖ₑ ^ σ) x) := by
      apply mul_le_mul_right
      exact lintegral_mul_le_maximal_of_real_decay hA hρ hs (fun _ => le_rfl)
        (fun z => ‖g z‖ₑ ^ σ) x
    _ = _ := by
      change mass * (D * _) = (mass * D) * _
      exact (mul_assoc _ _ _).symm

end SparseGridCertificate
