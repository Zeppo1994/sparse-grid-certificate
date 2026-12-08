import TauCeti.Probability.Distributions.Rademacher.SecondMoment
import TauCeti.Probability.Distributions.Rademacher.Khintchine
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SparseGridCertificate
noncomputable section

/-- The second and fourth moments of finite independent signs, with the
fourth-moment constant three. These bounds apply to real or complex Haar
coefficients, viewed as vectors in a real Hilbert space. -/
theorem rademacher_second_and_fourth_moments
    {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ι → Ω → ℝ} (hindep : iIndepFun ε μ) (s : Finset ι)
    (hlaw : ∀ i ∈ s, HasLaw (ε i) TauCeti.Probability.rademacherMeasure μ) (z : ι → E) :
    (∫ ω, ‖∑ i ∈ s, ε i ω • z i‖ ^ 2 ∂μ) = ∑ i ∈ s, ‖z i‖ ^ 2 ∧
    (∫ ω, ‖∑ i ∈ s, ε i ω • z i‖ ^ 4 ∂μ) ≤ 3 * (∑ i ∈ s, ‖z i‖ ^ 2) ^ 2 := by
  constructor
  · apply TauCeti.Probability.integral_norm_sum_smul_sq_eq_sum_norm_sq _ hlaw z
    intro i hi j hj hij
    exact hindep.indepFun hij
  · have h := TauCeti.Probability.integral_norm_sum_smul_pow_le_doubleFactorial_mul
      hindep s hlaw z 2
    norm_num at h ⊢
    exact h

/-- The probability law of independent Rademacher signs on a finite cube. -/
def signCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => TauCeti.Probability.rademacherMeasure)

instance (n : ℕ) : IsProbabilityMeasure (signCubeMeasure n) := by
  unfold signCubeMeasure
  infer_instance

/-- The coordinates of the sign cube are independent. -/
theorem signCube_independent (n : ℕ) :
    iIndepFun (fun i (ω : Fin n → ℝ) => ω i) (signCubeMeasure n) := by
  simpa [signCubeMeasure] using
    (iIndepFun_pi (μ := fun _ : Fin n => TauCeti.Probability.rademacherMeasure)
      (X := fun _ => id) (fun _ => aemeasurable_id))

/-- Every sign-cube coordinate has the Rademacher law. -/
theorem signCube_hasLaw (n : ℕ) (i : Fin n) :
    HasLaw (fun ω : Fin n → ℝ => ω i) TauCeti.Probability.rademacherMeasure
      (signCubeMeasure n) := by
  exact (measurePreserving_eval (fun _ : Fin n => TauCeti.Probability.rademacherMeasure) i).hasLaw

/-- Every coordinate is a sign, simultaneously almost surely. -/
theorem signCube_ae_signs (n : ℕ) :
    ∀ᵐ ω ∂signCubeMeasure n, ∀ i : Fin n, |ω i| = 1 := by
  apply ae_all_iff.2
  intro i
  simpa [Real.norm_eq_abs] using (signCube_hasLaw n i).ae_norm_eq_one_of_rademacherMeasure

/-- Pointwise finite sign sums have exactly their square energy as second
moment and at most three times its square as fourth moment. -/
theorem signCube_second_and_fourth (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) :
    (∫ ω, ‖∑ i, ω i • z i‖ ^ 2 ∂signCubeMeasure n) = ∑ i, ‖z i‖ ^ 2 ∧
    (∫ ω, ‖∑ i, ω i • z i‖ ^ 4 ∂signCubeMeasure n) ≤ 3 * (∑ i, ‖z i‖ ^ 2) ^ 2 := by
  simpa using rademacher_second_and_fourth_moments (signCube_independent n) Finset.univ
    (fun i _ => signCube_hasLaw n i) z

/-- Every finite sign sum belongs to each Lp space of the sign cube. -/
theorem signCube_sum_memLp (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : Fin n → E) (p : ℝ≥0∞) :
    MemLp (fun ω : Fin n → ℝ => ∑ i, ω i • z i) p (signCubeMeasure n) := by
  refine MemLp.of_bound ?_ (∑ i, ‖z i‖) ?_
  · exact (by fun_prop : Continuous (fun ω : Fin n → ℝ => ∑ i, ω i • z i)).aestronglyMeasurable
  · filter_upwards [signCube_ae_signs n] with ω hω
    calc
      ‖∑ i, ω i • z i‖ ≤ ∑ i, ‖ω i • z i‖ := norm_sum_le _ _
      _ = ∑ i, ‖z i‖ := by simp [norm_smul, Real.norm_eq_abs, hω]

/-- The L² norm of a finite sign sum is the square root of its square energy. -/
theorem signCube_eLpNorm_two (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) :
    eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) 2 (signCubeMeasure n) =
      ENNReal.ofReal (Real.sqrt (∑ i, ‖z i‖ ^ 2)) := by
  rw [(signCube_sum_memLp n z 2).eLpNorm_two_eq_ofReal_sqrt_integral]
  rw [(signCube_second_and_fourth n z).1]

/-- All positive even sign moments obey the uniform Khintchine upper bound. -/
theorem signCube_even_moment (n m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) :
    (∫ ω, ‖∑ i, ω i • z i‖ ^ (2 * m) ∂signCubeMeasure n) ≤
      (m : ℝ) ^ m * (∑ i, ‖z i‖ ^ 2) ^ m := by
  simpa using TauCeti.Probability.integral_norm_sum_smul_pow_le_pow_mul
    (signCube_independent n) Finset.univ (fun i _ => signCube_hasLaw n i) z m

/-- The fourth power of the sign-sum L⁴ norm is bounded by three times the
square of its square energy. -/
theorem signCube_eLpNorm_four_pow_le (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) :
    eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) 4 (signCubeMeasure n) ^ (4 : ℝ) ≤
      ENNReal.ofReal (3 * (∑ i, ‖z i‖ ^ 2) ^ 2) := by
  have h := (signCube_sum_memLp n z 4).eLpNorm_rpow_toReal_eq_enorm_integral
    (𝕜 := ℝ) (by norm_num) (by norm_num)
  norm_num only [ENNReal.toReal_ofNat, RCLike.ofReal_real_eq_id, id_eq] at h
  rw [h, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg (fun _ => by positivity))]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.rpow_ofNat] using (signCube_second_and_fourth n z).2

/-- The fourth moment is controlled by three times the square of the
second moment, expressed directly as Lp seminorms. -/
theorem signCube_four_vs_two (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) :
    eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) 4 (signCubeMeasure n) ^ (4 : ℝ) ≤
      3 * eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) 2 (signCubeMeasure n) ^ (4 : ℝ) := by
  have hB : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [signCube_eLpNorm_two, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
  have hs : Real.sqrt (∑ i, ‖z i‖ ^ 2) ^ (4 : ℝ) = (∑ i, ‖z i‖ ^ 2) ^ 2 := by
    rw [Real.rpow_ofNat]
    nlinarith [Real.sq_sqrt hB]
  rw [hs, ← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
  exact signCube_eLpNorm_four_pow_le n z

/-- The L² norm of a sign sum interpolates between its L¹ and L⁴ norms. -/
theorem signCube_norm_interpolation (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) :
    eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) 2 (signCubeMeasure n) ≤
      eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) 1 (signCubeMeasure n) ^ (1 / 3 : ℝ) *
      eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) 4 (signCubeMeasure n) ^ (2 / 3 : ℝ) := by
  have h := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (μ := signCubeMeasure n) (f := fun ω : Fin n → ℝ => ∑ i, ω i • z i)
    (p₀ := 1) (p₁ := 4) (p := 2) (θ := (2 / 3 : ℝ)) (by norm_num) (by
      apply le_antisymm
      all_goals apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      all_goals rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_mul, ENNReal.toReal_inv]
      all_goals norm_num [ENNReal.toReal_ofReal])
  norm_num at h ⊢
  exact h

/-- A dimension-free lower Khintchine bound: square energy is at most three
times the mean norm of a finite sign sum. -/
theorem signCube_sqrt_energy_le_three_eLpNorm_one (n : ℕ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : Fin n → E) :
    Real.sqrt (∑ i, ‖z i‖ ^ 2) ≤
      3 * (eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) 1 (signCubeMeasure n)).toReal := by
  let X : (Fin n → ℝ) → E := fun ω => ∑ i, ω i • z i
  let a := (eLpNorm X 2 (signCubeMeasure n)).toReal
  let b := (eLpNorm X 1 (signCubeMeasure n)).toReal
  let d := (eLpNorm X 4 (signCubeMeasure n)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have h1 := (signCube_sum_memLp n z 1).eLpNorm_ne_top
  have h2 := (signCube_sum_memLp n z 2).eLpNorm_ne_top
  have h4 := (signCube_sum_memLp n z 4).eLpNorm_ne_top
  have hi : a ≤ b ^ (1 / 3 : ℝ) * d ^ (2 / 3 : ℝ) := by
    have h := ENNReal.toReal_mono (by finiteness [h1, h4]) (signCube_norm_interpolation n z)
    simpa [a, b, d, X, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using h
  have hfour : d ^ 4 ≤ 3 * a ^ 4 := by
    have h := ENNReal.toReal_mono (by finiteness [h2]) (signCube_four_vs_two n z)
    simpa [a, d, X, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.rpow_ofNat] using h
  have hi3 : a ^ 3 ≤ b * d ^ 2 := by
    have h := pow_le_pow_left₀ ha hi 3
    rw [mul_pow] at h
    simp only [← Real.rpow_natCast] at h
    rw [← Real.rpow_mul hb, ← Real.rpow_mul hd] at h
    norm_num [Real.rpow_ofNat] at h
    exact h
  have hab : a ≤ 3 * b := by
    by_cases hz : a = 0
    · simp [hz, hb]
    · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      have hmul := mul_le_mul_of_nonneg_left hfour (sq_nonneg b)
      have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ a ^ 3) hi3 2
      have hcancel : a ^ 4 * (a ^ 2) ≤ a ^ 4 * (3 * b ^ 2) := by nlinarith
      have hs : a ^ 2 ≤ 3 * b ^ 2 := le_of_mul_le_mul_left hcancel (pow_pos hpos 4)
      nlinarith [sq_nonneg (a - 3 * b)]
  have heq : a = Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
    dsimp [a, X]
    rw [signCube_eLpNorm_two, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  simpa [heq, b, X] using hab

/-- Integral form of the lower Khintchine bound. -/
theorem signCube_sqrt_energy_le_three_integral (n : ℕ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : Fin n → E) :
    Real.sqrt (∑ i, ‖z i‖ ^ 2) ≤
      3 * ∫ ω, ‖∑ i, ω i • z i‖ ∂signCubeMeasure n := by
  have h := signCube_sqrt_energy_le_three_eLpNorm_one n z
  have hi := (signCube_sum_memLp n z 1).integrable le_rfl
  rw [hi.eLpNorm_one_eq_ofReal_integral_norm,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at h
  exact h

end
end SparseGridCertificate
