import SparseGridCertificate.HaarAnalysisMoments
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.Lp.SquareFunction

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SparseGridCertificate
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A finite family of complex Lp functions with uniformly bounded signed
sums has a bounded square function, uniformly in the family size. -/
theorem trig_vector_square_le_signed_bound (hp : p ≠ ∞) (n : ℕ)
    (u : Fin n → Lp ℂ p μ) (B : ℝ)
    (hbound : ∀ᵐ ω ∂signCubeMeasure n,
      ‖∑ i, (ω i : ℂ) • u i‖ ≤ B) :
    eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ ≤ 3 * ENNReal.ofReal B := by
  let F : α → (Fin n → ℝ) → ℝ := fun x ω => ‖∑ i, ω i • u i x‖
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod (signCubeMeasure n)) := by
    have hb (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => u i z.1) :=
      (Lp.stronglyMeasurable _).comp_measurable measurable_fst
    have he (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => z.2 i) :=
      ((measurable_pi_apply i).comp measurable_snd).stronglyMeasurable
    exact (Finset.stronglyMeasurable_fun_sum _ (fun i _ => (he i).smul (hb i))).norm.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) μ := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ (fun i _ => (Lp.stronglyMeasurable _).measurable.norm.pow_const 2)
  have hpoint (x : α) : Real.sqrt (∑ i, ‖u i x‖ ^ 2) ≤ 3 * ∫ ω, F x ω ∂signCubeMeasure n := by
    exact signCube_sqrt_energy_le_three_integral n (fun i => u i x)
  have hmono : eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ ≤
      eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure n) p μ := by
    apply eLpNorm_mono hm
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))]
    exact hpoint x
  have hconst : eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure n) p μ =
      3 * eLpNorm (fun x => ∫ ω, F x ω ∂signCubeMeasure n) p μ := by
    simpa [Pi.smul_def, smul_eq_mul, ← ofReal_norm] using
      eLpNorm_const_smul (3 : ℝ) (fun x => ∫ ω, F x ω ∂signCubeMeasure n) p μ
  have hclass (ω : Fin n → ℝ) :
      (∑ i, (ω i : ℂ) • u i : Lp ℂ p μ) =ᵐ[μ] fun x => ∑ i, ω i • u i x := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (ω i : ℂ) • u i),
      ae_all_iff.2 (fun i => Lp.coeFn_smul (ω i : ℂ) (u i))] with x hsum hsmul
    rw [hsum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsmul i]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (ω i) _).symm
  have hrandom (ω : Fin n → ℝ) : eLpNorm (fun x => F x ω) p μ =
      ENNReal.ofReal ‖∑ i, (ω i : ℂ) • u i‖ := by
    have hae := hclass ω
    have hmeas : AEStronglyMeasurable (fun x => ∑ i, ω i • u i x) μ :=
      (Lp.aestronglyMeasurable _).congr hae
    rw [eLpNorm_norm _ hmeas, ← eLpNorm_congr_ae hae, ← Lp.eNorm_def, ofReal_norm]
  calc
    _ ≤ eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure n) p μ := hmono
    _ = 3 * eLpNorm (fun x => ∫ ω, F x ω ∂signCubeMeasure n) p μ := hconst
    _ ≤ 3 * ∫⁻ ω, eLpNorm (fun x => F x ω) p μ ∂signCubeMeasure n := by
      gcongr
      exact TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF Fact.out hp
    _ ≤ 3 * ENNReal.ofReal B := by
      gcongr
      have h : ∀ᵐ ω ∂signCubeMeasure n, eLpNorm (fun x => F x ω) p μ ≤ ENNReal.ofReal B := by
        filter_upwards [hbound] with ω hω
        rw [hrandom]
        exact ENNReal.ofReal_le_ofReal hω
      have h' := lintegral_mono_ae h
      simpa only [lintegral_const, measure_univ, mul_one] using h'

/-- A finite square function is bounded by the mean Lp norm of its
random signed sums, uniformly in the family size. -/
theorem trig_vector_square_le_signed_mean (hp : p ≠ ∞) (n : ℕ)
    (u : Fin n → Lp ℂ p μ) :
    eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ ≤
      3 * ∫⁻ ω, ‖∑ i, (ω i : ℂ) • u i‖ₑ ∂signCubeMeasure n := by
  let F : α → (Fin n → ℝ) → ℝ := fun x ω => ‖∑ i, ω i • u i x‖
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod (signCubeMeasure n)) := by
    have hb (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => u i z.1) :=
      (Lp.stronglyMeasurable _).comp_measurable measurable_fst
    have he (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => z.2 i) :=
      ((measurable_pi_apply i).comp measurable_snd).stronglyMeasurable
    exact (Finset.stronglyMeasurable_fun_sum _ (fun i _ => (he i).smul (hb i))).norm.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) μ := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ (fun i _ => (Lp.stronglyMeasurable _).measurable.norm.pow_const 2)
  have hpoint (x : α) : Real.sqrt (∑ i, ‖u i x‖ ^ 2) ≤ 3 * ∫ ω, F x ω ∂signCubeMeasure n := by
    exact signCube_sqrt_energy_le_three_integral n (fun i => u i x)
  have hmono : eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ ≤
      eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure n) p μ := by
    apply eLpNorm_mono hm
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))]
    exact hpoint x
  have hconst : eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure n) p μ =
      3 * eLpNorm (fun x => ∫ ω, F x ω ∂signCubeMeasure n) p μ := by
    simpa [Pi.smul_def, smul_eq_mul, ← ofReal_norm] using
      eLpNorm_const_smul (3 : ℝ) (fun x => ∫ ω, F x ω ∂signCubeMeasure n) p μ
  have hclass (ω : Fin n → ℝ) :
      (∑ i, (ω i : ℂ) • u i : Lp ℂ p μ) =ᵐ[μ] fun x => ∑ i, ω i • u i x := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (ω i : ℂ) • u i),
      ae_all_iff.2 (fun i => Lp.coeFn_smul (ω i : ℂ) (u i))] with x hsum hsmul
    rw [hsum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsmul i]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (ω i) _).symm
  have hrandom (ω : Fin n → ℝ) : eLpNorm (fun x => F x ω) p μ =
      ENNReal.ofReal ‖∑ i, (ω i : ℂ) • u i‖ := by
    have hae := hclass ω
    have hmeas : AEStronglyMeasurable (fun x => ∑ i, ω i • u i x) μ :=
      (Lp.aestronglyMeasurable _).congr hae
    rw [eLpNorm_norm _ hmeas, ← eLpNorm_congr_ae hae, ← Lp.eNorm_def, ofReal_norm]
  calc
    _ ≤ eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure n) p μ := hmono
    _ = 3 * eLpNorm (fun x => ∫ ω, F x ω ∂signCubeMeasure n) p μ := hconst
    _ ≤ 3 * ∫⁻ ω, eLpNorm (fun x => F x ω) p μ ∂signCubeMeasure n := by
      gcongr
      exact TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF Fact.out hp
    _ = _ := by simp_rw [hrandom, ofReal_norm]

/-- On a probability sign cube, the Lp norm of a sign sum is bounded by
its square energy for every 0 < p ≤ 2. -/
theorem trig_signCube_upper_two (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) {q : ℝ≥0∞} (hq : q ≤ 2) :
    eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) q (signCubeMeasure n) ≤
      ENNReal.ofReal (Real.sqrt (∑ i, ‖z i‖ ^ 2)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (signCube_sum_memLp n z 2).aestronglyMeasurable
  simpa only [measure_univ, ENNReal.one_rpow, mul_one, signCube_eLpNorm_two] using h

/-- For 1 ≤ p ≤ 2, the mean Lp norm of signed sums is at most the
Lp norm of the pointwise square function. -/
theorem trig_vector_signed_mean_le_square (hp : p ≠ ∞) (hp2 : p ≤ 2)
    (n : ℕ) (u : Fin n → Lp ℂ p μ) :
    ∫⁻ ω, ‖∑ i, (ω i : ℂ) • u i‖ₑ ∂signCubeMeasure n ≤
      eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ := by
  let G : α × (Fin n → ℝ) → ℂ := fun z => ∑ i, z.2 i • u i z.1
  have hG : AEStronglyMeasurable G (μ.prod (signCubeMeasure n)) := by
    have hb (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => u i z.1) :=
      (Lp.stronglyMeasurable _).comp_measurable measurable_fst
    have he (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => z.2 i) :=
      ((measurable_pi_apply i).comp measurable_snd).stronglyMeasurable
    exact (Finset.stronglyMeasurable_fun_sum _ (fun i _ => (he i).smul (hb i))).aestronglyMeasurable
  have hclass (ω : Fin n → ℝ) :
      (∑ i, (ω i : ℂ) • u i : Lp ℂ p μ) =ᵐ[μ] fun x => G (x, ω) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (ω i : ℂ) • u i),
      ae_all_iff.2 (fun i => Lp.coeFn_smul (ω i : ℂ) (u i))] with x hsum hsmul
    rw [hsum]
    simp only [Finset.sum_apply, G]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsmul i]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (ω i) _).symm
  have hsect (ω : Fin n → ℝ) :
      eLpNorm (fun x => G (x, ω)) p μ = ‖∑ i, (ω i : ℂ) • u i‖ₑ := by
    rw [← eLpNorm_congr_ae (hclass ω), ← Lp.eNorm_def]
  have hcont : Continuous (fun ω : Fin n → ℝ => ∑ i, (ω i : ℂ) • u i) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun ω : Fin n → ℝ => ‖∑ i, (ω i : ℂ) • u i‖ₑ)
      (signCubeMeasure n) := (continuous_eNorm.comp hcont).aestronglyMeasurable
  calc
    _ = eLpNorm (fun ω : Fin n → ℝ => ‖∑ i, (ω i : ℂ) • u i‖ₑ) 1 (signCubeMeasure n) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
      simp
    _ ≤ eLpNorm (fun ω : Fin n → ℝ => ‖∑ i, (ω i : ℂ) • u i‖ₑ) p (signCubeMeasure n) :=
      eLpNorm_le_eLpNorm_of_exponent_le Fact.out
    _ = eLpNorm (fun ω => eLpNorm (fun x => G (x, ω)) p μ) p (signCubeMeasure n) := by
      simp_rw [hsect]
    _ ≤ eLpNorm (fun x => eLpNorm (fun ω => G (x, ω)) p (signCubeMeasure n)) p μ :=
      TauCeti.eLpNorm_eLpNorm_swap_le hG le_rfl hp
    _ ≤ eLpNorm (fun x => ENNReal.ofReal (Real.sqrt (∑ i, ‖u i x‖ ^ 2))) p μ := by
      apply eLpNorm_mono_eNorm hG.eLpNorm_prod_right
      intro x
      simpa only [eNorm_eq_self, G] using trig_signCube_upper_two n (fun i => u i x) hp2
    _ = _ := by
      rw [show (fun x => ENNReal.ofReal (Real.sqrt (∑ i, ‖u i x‖ ^ 2))) =
        ENNReal.ofReal ∘ (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) from rfl]
      exact eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)

/-- Marcinkiewicz–Zygmund square-function extension for arbitrary bounded
complex Lp operators in the range 1 ≤ p ≤ 2, with dimension-free constant 3. -/
theorem trig_vector_operator_le {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    (hp : p ≠ ∞) (hp2 : p ≤ 2) (n : ℕ)
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ p ν) (u : Fin n → Lp ℂ p μ) :
    eLpNorm (fun y => Real.sqrt (∑ i, ‖T (u i) y‖ ^ 2)) p ν ≤
      3 * ‖T‖ₑ * eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ := by
  calc
    _ ≤ 3 * ∫⁻ ω, ‖∑ i, (ω i : ℂ) • T (u i)‖ₑ ∂signCubeMeasure n :=
      trig_vector_square_le_signed_mean hp n (fun i => T (u i))
    _ ≤ 3 * ∫⁻ ω, ‖T‖ₑ * ‖∑ i, (ω i : ℂ) • u i‖ₑ ∂signCubeMeasure n := by
      gcongr with ω
      simpa only [map_sum, map_smul] using T.le_opENorm (∑ i, (ω i : ℂ) • u i)
    _ = 3 * (‖T‖ₑ * ∫⁻ ω, ‖∑ i, (ω i : ℂ) • u i‖ₑ ∂signCubeMeasure n) := by
      rw [lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ 3 * (‖T‖ₑ * eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ) := by
      gcongr
      exact trig_vector_signed_mean_le_square hp hp2 n u
    _ = _ := by ring

/-- Even sign moments yield a dimension-free L^(2m) upper Khintchine
bound, with the simple constant m. -/
theorem trig_signCube_upper_even (n m : ℕ) (hm : 1 ≤ m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : Fin n → E) :
    eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) (2 * m : ℕ) (signCubeMeasure n) ≤
      ENNReal.ofReal ((m : ℝ) * Real.sqrt (∑ i, ‖z i‖ ^ 2)) := by
  let E₀ : ℝ := ∑ i, ‖z i‖ ^ 2
  have hE : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (show 0 < 2 * m by omega)
  apply (ENNReal.rpow_le_rpow_iff hq).mp
  have hmoment := (signCube_sum_memLp n z (2 * m : ℕ)).eLpNorm_rpow_toReal_eq_enorm_integral
    (𝕜 := ℝ) (by exact_mod_cast (show 2 * m ≠ 0 by omega)) (by finiteness)
  norm_num only [ENNReal.toReal_natCast, RCLike.ofReal_real_eq_id, id_eq] at hmoment
  have hmoment' : eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) (2 * m : ℕ)
      (signCubeMeasure n) ^ ((2 * m : ℕ) : ℝ) ≤ ENNReal.ofReal ((m : ℝ) ^ m * E₀ ^ m) := by
    rw [hmoment]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg (fun _ => by positivity))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using signCube_even_moment n m z
  calc
    _ ≤ ENNReal.ofReal ((m : ℝ) ^ m * E₀ ^ m) := hmoment'
    _ ≤ ENNReal.ofReal (((m : ℝ) * Real.sqrt E₀) ^ (2 * m)) := by
      apply ENNReal.ofReal_le_ofReal
      have hm2 : (m : ℝ) ^ m ≤ ((m : ℝ) ^ 2) ^ m := by
        gcongr
        nlinarith
      have hs : (Real.sqrt E₀) ^ (2 * m) = E₀ ^ m := by
        rw [pow_mul, Real.sq_sqrt hE]
      rw [mul_pow, pow_mul, hs]
      exact mul_le_mul_of_nonneg_right hm2 (pow_nonneg hE _)
    _ = _ := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]

/-- The mean Lp norm of signed sums has a dimension-free upper bound
in terms of the square function for every finite p. -/
theorem trig_vector_signed_mean_le_square_even (hp : p ≠ ∞) (m : ℕ) (hm : 1 ≤ m)
    (hpm : p ≤ (2 * m : ℕ)) (n : ℕ) (u : Fin n → Lp ℂ p μ) :
    ∫⁻ ω, ‖∑ i, (ω i : ℂ) • u i‖ₑ ∂signCubeMeasure n ≤
      (m : ℝ≥0∞) * eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ := by
  let G : α × (Fin n → ℝ) → ℂ := fun z => ∑ i, z.2 i • u i z.1
  have hG : AEStronglyMeasurable G (μ.prod (signCubeMeasure n)) := by
    have hb (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => u i z.1) :=
      (Lp.stronglyMeasurable _).comp_measurable measurable_fst
    have he (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => z.2 i) :=
      ((measurable_pi_apply i).comp measurable_snd).stronglyMeasurable
    exact (Finset.stronglyMeasurable_fun_sum _ (fun i _ => (he i).smul (hb i))).aestronglyMeasurable
  have hclass (ω : Fin n → ℝ) :
      (∑ i, (ω i : ℂ) • u i : Lp ℂ p μ) =ᵐ[μ] fun x => G (x, ω) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (ω i : ℂ) • u i),
      ae_all_iff.2 (fun i => Lp.coeFn_smul (ω i : ℂ) (u i))] with x hsum hsmul
    rw [hsum]
    simp only [Finset.sum_apply, G]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsmul i]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (ω i) _).symm
  have hsect (ω : Fin n → ℝ) :
      eLpNorm (fun x => G (x, ω)) p μ = ‖∑ i, (ω i : ℂ) • u i‖ₑ := by
    rw [← eLpNorm_congr_ae (hclass ω), ← Lp.eNorm_def]
  have hcont : Continuous (fun ω : Fin n → ℝ => ∑ i, (ω i : ℂ) • u i) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun ω : Fin n → ℝ => ‖∑ i, (ω i : ℂ) • u i‖ₑ)
      (signCubeMeasure n) := (continuous_eNorm.comp hcont).aestronglyMeasurable
  calc
    _ = eLpNorm (fun ω : Fin n → ℝ => ‖∑ i, (ω i : ℂ) • u i‖ₑ) 1 (signCubeMeasure n) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
      simp
    _ ≤ eLpNorm (fun ω : Fin n → ℝ => ‖∑ i, (ω i : ℂ) • u i‖ₑ) p (signCubeMeasure n) :=
      eLpNorm_le_eLpNorm_of_exponent_le Fact.out
    _ = eLpNorm (fun ω => eLpNorm (fun x => G (x, ω)) p μ) p (signCubeMeasure n) := by
      simp_rw [hsect]
    _ ≤ eLpNorm (fun x => eLpNorm (fun ω => G (x, ω)) p (signCubeMeasure n)) p μ :=
      TauCeti.eLpNorm_eLpNorm_swap_le hG le_rfl hp
    _ ≤ eLpNorm (fun x => (m : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (∑ i, ‖u i x‖ ^ 2))) p μ := by
      apply eLpNorm_mono_eNorm hG.eLpNorm_prod_right
      intro x
      have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := signCubeMeasure n) (f := fun ω : Fin n → ℝ => ∑ i, ω i • u i x) hpm
      have h' := trig_signCube_upper_even n m hm (fun i => u i x)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast] at h'
      simpa only [eNorm_eq_self, G] using h.trans h'
    _ = _ := by
      rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)]
      congr 1
      rw [show (fun x => ENNReal.ofReal (Real.sqrt (∑ i, ‖u i x‖ ^ 2))) =
        ENNReal.ofReal ∘ (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) from rfl]
      exact eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)

/-- Marcinkiewicz–Zygmund square-function extension for every bounded complex Lp operator,
with dimension-free constant 3m whenever p ≤ 2m. -/
theorem trig_vector_operator_le_all_p {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    (hp : p ≠ ∞) (m : ℕ) (hm : 1 ≤ m) (hpm : p ≤ (2 * m : ℕ)) (n : ℕ)
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ p ν) (u : Fin n → Lp ℂ p μ) :
    eLpNorm (fun y => Real.sqrt (∑ i, ‖T (u i) y‖ ^ 2)) p ν ≤
      3 * ‖T‖ₑ * (m : ℝ≥0∞) * eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ := by
  calc
    _ ≤ 3 * ∫⁻ ω, ‖∑ i, (ω i : ℂ) • T (u i)‖ₑ ∂signCubeMeasure n :=
      trig_vector_square_le_signed_mean hp n (fun i => T (u i))
    _ ≤ 3 * ∫⁻ ω, ‖T‖ₑ * ‖∑ i, (ω i : ℂ) • u i‖ₑ ∂signCubeMeasure n := by
      gcongr with ω
      simpa only [map_sum, map_smul] using T.le_opENorm (∑ i, (ω i : ℂ) • u i)
    _ = 3 * (‖T‖ₑ * ∫⁻ ω, ‖∑ i, (ω i : ℂ) • u i‖ₑ ∂signCubeMeasure n) := by
      rw [lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ 3 * (‖T‖ₑ * ((m : ℝ≥0∞) * eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ)) := by
      gcongr
      exact trig_vector_signed_mean_le_square_even hp m hm hpm n u
    _ = _ := by ring

omit [Fact (1 ≤ p)] in
/-- Every finite exponent admits a finite even moment that dominates it. -/
theorem trig_exists_even_exponent (hp : p ≠ ∞) : ∃ m : ℕ, 1 ≤ m ∧ p ≤ (2 * m : ℕ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt p.toReal
  refine ⟨m + 1, by omega, ?_⟩
  apply (ENNReal.toReal_le_toReal hp (by finiteness)).mp
  norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num only [ENNReal.toReal_natCast, ENNReal.toReal_one]
  have hnon : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  linarith

/-- Every bounded complex Lp operator, for 1 ≤ p < ∞, has a finite
universal square-function constant independent of the family size. -/
theorem trig_vector_operator_exists_const {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] (hp : p ≠ ∞)
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ p ν) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : ℕ) (u : Fin n → Lp ℂ p μ),
      eLpNorm (fun y => Real.sqrt (∑ i, ‖T (u i) y‖ ^ 2)) p ν ≤
        C * ‖T‖ₑ * eLpNorm (fun x => Real.sqrt (∑ i, ‖u i x‖ ^ 2)) p μ := by
  obtain ⟨m, hm, hpm⟩ := trig_exists_even_exponent (p := p) hp
  refine ⟨3 * m, ENNReal.mul_ne_top (by norm_num) (by finiteness), ?_⟩
  intro n u
  have h := trig_vector_operator_le_all_p hp m hm hpm n T u
  convert h using 1; ring

/-- The nonnegative and ordinary square-function truncations agree. -/
theorem trig_vector_square_trunc_eq_ofReal (n : ℕ) (u : ℕ → ℂ) :
    (∑ i ∈ Finset.range n, ‖u i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ Finset.range n, ‖u i‖ ^ 2)) := by
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
  simp [Real.sqrt_eq_rpow, one_div]

omit [SFinite μ] [Fact (1 ≤ p)] in
/-- The Lp seminorm of a truncated nonnegative square function is the
ordinary square-function seminorm. -/
theorem trig_vector_trunc_eLpNorm_eq (n : ℕ) (u : ℕ → Lp ℂ p μ) :
    eLpNorm (fun x => (∑ i ∈ Finset.range n, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ =
      eLpNorm (fun x => Real.sqrt (∑ i ∈ Finset.range n, ‖u i x‖ ^ 2)) p μ := by
  simp_rw [trig_vector_square_trunc_eq_ofReal]
  rw [show (fun x => ENNReal.ofReal (Real.sqrt (∑ i ∈ Finset.range n, ‖u i x‖ ^ 2))) =
    ENNReal.ofReal ∘ (fun x => Real.sqrt (∑ i ∈ Finset.range n, ‖u i x‖ ^ 2)) from rfl]
  exact eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)

/-- The vector operator estimate for finite initial segments, in the
nonnegative square-function representation. -/
theorem trig_vector_operator_trunc_le {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] (hp : p ≠ ∞)
    (m : ℕ) (hm : 1 ≤ m) (hpm : p ≤ (2 * m : ℕ)) (n : ℕ)
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ p ν) (u : ℕ → Lp ℂ p μ) :
    eLpNorm (fun y => (∑ i ∈ Finset.range n, ‖T (u i) y‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p ν ≤
      3 * ‖T‖ₑ * (m : ℝ≥0∞) *
        eLpNorm (fun x => (∑ i ∈ Finset.range n, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  rw [trig_vector_trunc_eLpNorm_eq n (fun i => T (u i)), trig_vector_trunc_eLpNorm_eq n u]
  have h := trig_vector_operator_le_all_p hp m hm hpm n T (fun i => u i.val)
  simp only [Finset.sum_fin_eq_sum_range] at h
  have hs₁ (y : β) : (∑ i ∈ Finset.range n, if i < n then ‖T (u i) y‖ ^ 2 else 0) =
      ∑ i ∈ Finset.range n, ‖T (u i) y‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  have hs₂ (x : α) : (∑ i ∈ Finset.range n, if i < n then ‖u i x‖ ^ 2 else 0) =
      ∑ i ∈ Finset.range n, ‖u i x‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  have h₁ : (fun y : β => Real.sqrt (∑ i ∈ Finset.range n,
      if hi : i < n then ‖T (u (⟨i, hi⟩ : Fin n).val) y‖ ^ 2 else 0)) =
      (fun y => Real.sqrt (∑ i ∈ Finset.range n, ‖T (u i) y‖ ^ 2)) := by
    funext y
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  have h₂ : (fun x : α => Real.sqrt (∑ i ∈ Finset.range n,
      if hi : i < n then ‖u (⟨i, hi⟩ : Fin n).val x‖ ^ 2 else 0)) =
      (fun x => Real.sqrt (∑ i ∈ Finset.range n, ‖u i x‖ ^ 2)) := by
    funext x
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  rw [h₁, h₂] at h
  exact h

/-- The vector-valued Lp operator inequality extends to infinite sequences,
with the same finite constant independent of the number of components. -/
theorem trig_vector_operator_tsum_le {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] (hp : p ≠ ∞)
    (m : ℕ) (hm : 1 ≤ m) (hpm : p ≤ (2 * m : ℕ))
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ p ν) (u : ℕ → Lp ℂ p μ) :
    eLpNorm (fun y => (∑' i, ‖T (u i) y‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p ν ≤
      3 * ‖T‖ₑ * (m : ℝ≥0∞) *
        eLpNorm (fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  rw [TauCeti.eLpNorm_tsum_enorm_sq_rpow_eq_iSup (μ := ν) (p := p)
    (g := fun i y => T (u i) y) (fun i => Lp.aestronglyMeasurable (T (u i)))]
  apply iSup_le
  intro n
  calc
    _ ≤ 3 * ‖T‖ₑ * (m : ℝ≥0∞) *
        eLpNorm (fun x => (∑ i ∈ Finset.range n, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ :=
      trig_vector_operator_trunc_le hp m hm hpm n T u
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      rw [TauCeti.eLpNorm_tsum_enorm_sq_rpow_eq_iSup (μ := μ) (p := p)
        (g := fun i x => u i x) (fun i => Lp.aestronglyMeasurable (u i))]
      exact le_iSup (fun q : ℕ => eLpNorm
        (fun x => (∑ i ∈ Finset.range q, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ) n

/-- The infinite-family vector constant depends only on p and is uniform
across all bounded scalar operators and all component sequences. -/
theorem trig_vector_operator_tsum_exists_uniform_const {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (T : Lp ℂ p μ →L[ℂ] Lp ℂ p ν) (u : ℕ → Lp ℂ p μ),
      eLpNorm (fun y => (∑' i, ‖T (u i) y‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p ν ≤
        C * ‖T‖ₑ * eLpNorm (fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  obtain ⟨m, hm, hpm⟩ := trig_exists_even_exponent (p := p) hp
  refine ⟨3 * m, ENNReal.mul_ne_top (by norm_num) (by finiteness), ?_⟩
  intro T u
  have h := trig_vector_operator_tsum_le hp m hm hpm T u
  convert h using 1; ring

/-- The all-p vector operator estimate is stable under coordinatewise
unimodular changes of the input and output representatives. This is the
form needed when shifted interval projections are obtained by modulation. -/
theorem trig_vector_operator_tsum_modulated {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] (hp : p ≠ ∞)
    (m : ℕ) (hm : 1 ≤ m) (hpm : p ≤ (2 * m : ℕ))
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ p ν)
    (u v : ℕ → Lp ℂ p μ) (w : ℕ → Lp ℂ p ν)
    (hin : ∀ i, ∀ᵐ x ∂μ, ‖v i x‖ = ‖u i x‖)
    (hout : ∀ i, ∀ᵐ y ∂ν, ‖w i y‖ = ‖T (v i) y‖) :
    eLpNorm (fun y => (∑' i, ‖w i y‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p ν ≤
      3 * ‖T‖ₑ * (m : ℝ≥0∞) *
        eLpNorm (fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  have hin' : (fun x => (∑' i, ‖v i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[μ]
      (fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) := by
    filter_upwards [ae_all_iff.2 hin] with x hx
    congr 1
    apply tsum_congr
    intro i
    rw [← ofReal_norm, ← ofReal_norm, hx i]
  have hout' : (fun y => (∑' i, ‖w i y‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[ν]
      (fun y => (∑' i, ‖T (v i) y‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) := by
    filter_upwards [ae_all_iff.2 hout] with y hy
    congr 1
    apply tsum_congr
    intro i
    rw [← ofReal_norm, ← ofReal_norm, hy i]
  rw [eLpNorm_congr_ae hout', ← eLpNorm_congr_ae hin']
  exact trig_vector_operator_tsum_le hp m hm hpm T v

end
end SparseGridCertificate
