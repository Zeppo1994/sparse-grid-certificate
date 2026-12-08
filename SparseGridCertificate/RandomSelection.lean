import SparseGridCertificate.HaarAnalysisMoments
import TauCeti.MeasureTheory.Function.Lp.Iterated

open MeasureTheory
open scoped ENNReal

namespace SparseGridCertificate

/-- A lower bound on the mean of one quantity and an upper bound on the
(L^q) norm of another give a sample with a comparable pointwise ratio. -/
theorem exists_mul_lt_of_lintegral_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : Ω → ℝ≥0∞} (hb : AEMeasurable b μ)
    {q C : ℝ≥0∞} (hq : 1 ≤ q) (h : C * eLpNorm b q μ < ∫⁻ ω, a ω ∂μ) :
    ∃ ω, C * b ω < a ω := by
  by_contra! hle
  have hnorm : (∫⁻ ω, b ω ∂μ) ≤ eLpNorm b q μ := by
    have he : eLpNorm b 1 μ = ∫⁻ ω, b ω ∂μ := by
      simpa only [eNorm_eq_self] using eLpNorm_one_eq_lintegral_eNorm hb.aestronglyMeasurable
    rw [← he]
    exact eLpNorm_le_eLpNorm_of_exponent_le hq
  apply h.not_ge
  calc
    _ ≤ ∫⁻ ω, C * b ω ∂μ := lintegral_mono hle
    _ = _ := lintegral_const_mul'' C hb
    _ ≤ _ := mul_le_mul_right hnorm _

/-- Integrating the even Khintchine bound over a second variable gives an
(L^{2m}) bound on the randomized Hilbert-valued section norms. -/
theorem eLpNorm_signSection_le {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n m : ℕ} (hm : 0 < m)
    (v : Fin n → X → E) (hv : ∀ i, Measurable (v i))
    {D : ℝ} (hD : 0 ≤ D) (henergy : ∀ x, ∑ i, ‖v i x‖ ^ 2 ≤ D) :
    let q : ℝ≥0∞ := ((2 * m : ℕ) : ℝ≥0∞)
    let B (ω : Fin n → ℝ) := eLpNorm (fun x => ∑ i, ω i • v i x) q ν
    eLpNorm B q (signCubeMeasure n) ≤ ENNReal.ofReal (Real.sqrt ((m : ℝ) * D)) := by
  let μ := signCubeMeasure n
  let q : ℝ≥0∞ := ((2 * m : ℕ) : ℝ≥0∞)
  let V (w : (Fin n → ℝ) × X) := ∑ i, w.1 i • v i w.2
  have hV : Measurable V := Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_fst).smul ((hv i).comp measurable_snd)
  have hq0 : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast (show 2 * m ≠ 0 by omega)
  have hqt : q ≠ ∞ := ENNReal.natCast_ne_top _
  have hqreal : q.toReal = (2 * m : ℕ) := by simp [q]
  have hQ : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  change eLpNorm (fun ω => eLpNorm (fun x => V (ω, x)) q ν) q μ ≤ _
  rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hV.aestronglyMeasurable]
  rw [← ENNReal.rpow_le_rpow_iff hQ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hV.aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hQ.ne', ENNReal.rpow_one]
  have hM : Measurable (fun w => ‖V w‖ₑ ^ q.toReal) := hV.eNorm.pow_const _
  rw [lintegral_prod_symm' _ hM]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (((m : ℝ) * D) ^ m) ∂ν := by
      apply lintegral_mono
      intro x
      simp only [hqreal, ENNReal.rpow_natCast]
      have hI : Integrable (fun ω : Fin n → ℝ => ‖V (ω, x)‖ ^ (2 * m)) μ :=
        (signCube_sum_memLp n (fun i => v i x) q).integrable_norm_pow'
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact (signCube_even_moment n m (fun i => v i x)).trans (by
        rw [mul_pow]
        gcongr
        exact henergy x)
    _ = _ := by
      rw [lintegral_const, measure_univ, mul_one, hqreal,
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by positivity),
        Real.rpow_natCast, pow_mul, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hD)]

/-- The expected norm of the sign sum from below, using the total energy
and a uniform bound on the pointwise energy. -/
theorem lintegral_sign_sum_ge_energy {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {n : ℕ} (u : Fin n → X → ℂ) (hu : ∀ i, Measurable (u i))
    {D : ℝ} (hD : 0 < D) (hs : ∀ x, ∑ i, ‖u i x‖ ^ 2 ≤ D)
    (hi : Integrable (fun x => ∑ i, ‖u i x‖ ^ 2) ν) :
    ENNReal.ofReal ((∫ x, ∑ i, ‖u i x‖ ^ 2 ∂ν) / (3 * Real.sqrt D)) ≤
      ∫⁻ ω, ∫⁻ x, ‖∑ i, ω i • u i x‖ₑ ∂ν ∂signCubeMeasure n := by
  let μ := signCubeMeasure n
  let V (w : (Fin n → ℝ) × X) := ∑ i, w.1 i • u i w.2
  have hV : Measurable V := Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_fst).smul ((hu i).comp measurable_snd)
  have hD' : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsI (x : X) : (∑ i, ‖u i x‖ ^ 2) / (3 * Real.sqrt D) ≤
      ∫ ω, ‖V (ω, x)‖ ∂μ := by
    have hu0 : 0 ≤ ∑ i, ‖u i x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht := Real.sqrt_le_sqrt (hs x)
    have hK := signCube_sqrt_energy_le_three_integral n (fun i => u i x)
    change Real.sqrt (∑ i, ‖u i x‖ ^ 2) ≤ 3 * ∫ ω, ‖V (ω, x)‖ ∂μ at hK
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ = Real.sqrt (∑ i, ‖u i x‖ ^ 2) * Real.sqrt (∑ i, ‖u i x‖ ^ 2) := by
        rw [← pow_two, Real.sq_sqrt hu0]
      _ ≤ Real.sqrt (∑ i, ‖u i x‖ ^ 2) * Real.sqrt D :=
        mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)
      _ ≤ _ := by
        have hK' := mul_le_mul_of_nonneg_right hK hD'.le
        linarith
  have he : (∫ x, ∑ i, ‖u i x‖ ^ 2 ∂ν) / (3 * Real.sqrt D) =
      ∫ x, (∑ i, ‖u i x‖ ^ 2) / (3 * Real.sqrt D) ∂ν :=
    (integral_div (3 * Real.sqrt D) (fun x => ∑ i, ‖u i x‖ ^ 2)).symm
  rw [he, ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
    (Filter.Eventually.of_forall fun x => div_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))]
  change _ ≤ ∫⁻ ω, ∫⁻ x, ‖V (ω, x)‖ₑ ∂ν ∂μ
  rw [← lintegral_prod _ hV.eNorm.aemeasurable, lintegral_prod_symm' _ hV.eNorm]
  apply lintegral_mono
  intro x
  have hi' : Integrable (fun ω : Fin n → ℝ => V (ω, x)) μ :=
    (signCube_sum_memLp n (fun i => u i x) 1).integrable le_rfl
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hi'.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hsI x)

end SparseGridCertificate
