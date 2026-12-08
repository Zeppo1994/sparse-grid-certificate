import SparseGridCertificate.HaarAnalysisMoments
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SparseGridCertificate
noncomputable section

/-- Randomising the first index of a finite matrix controls its square
energy by the expected square energy of the resulting columns. -/
theorem signCube_matrix_first (n m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : Fin n → Fin m → E) :
    Real.sqrt (∑ i, ∑ j, ‖a i j‖ ^ 2) ≤
      3 * ∫ ω, Real.sqrt (∑ j, ‖∑ i, ω i • a i j‖ ^ 2) ∂signCubeMeasure n := by
  let z : Fin n → WithLp 2 (Fin m → E) := fun i => (WithLp.equiv 2 _).symm (a i)
  have h := signCube_sqrt_energy_le_three_integral n z
  have hz (i : Fin n) : ‖z i‖ ^ 2 = ∑ j, ‖a i j‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  simp_rw [hz] at h
  have hpoint (ω : Fin n → ℝ) :
      ‖∑ i, ω i • z i‖ = Real.sqrt (∑ j, ‖∑ i, ω i • a i j‖ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
    rw [PiLp.norm_sq_eq_of_L2]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    simp [z]
  simp_rw [hpoint] at h
  exact h

/-- The two-index random sign sum has an integrable norm on the product
of the two finite sign spaces. -/
theorem signCube_matrix_integrable (n m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : Fin n → Fin m → E) :
    Integrable (fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
      ‖∑ j, z.2 j • (∑ i, z.1 i • a i j)‖)
      ((signCubeMeasure n).prod (signCubeMeasure m)) := by
  have hm : Continuous (fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
      ‖∑ j, z.2 j • (∑ i, z.1 i • a i j)‖) := by fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ j, ∑ i, ‖a i j‖) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (signCube_ae_signs n),
    measurePreserving_snd.quasiMeasurePreserving.ae (signCube_ae_signs m)] with z h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc
    ‖∑ j, z.2 j • (∑ i, z.1 i • a i j)‖ ≤ ∑ j, ‖z.2 j • (∑ i, z.1 i • a i j)‖ := norm_sum_le _ _
    _ = ∑ j, ‖∑ i, z.1 i • a i j‖ := by simp [norm_smul, Real.norm_eq_abs, h2]
    _ ≤ ∑ j, ∑ i, ‖z.1 i • a i j‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ j, ∑ i, ‖a i j‖ := by simp [norm_smul, Real.norm_eq_abs, h1]

/-- A two-parameter Khintchine lower bound for tensor signs. -/
theorem signCube_matrix_sqrt_le_double_integral (n m : ℕ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Fin n → Fin m → E) :
    Real.sqrt (∑ i, ∑ j, ‖a i j‖ ^ 2) ≤
      9 * ∫ ω, ∫ η, ‖∑ j, η j • (∑ i, ω i • a i j)‖ ∂signCubeMeasure m ∂signCubeMeasure n := by
  let z : Fin n → WithLp 2 (Fin m → E) := fun i => (WithLp.equiv 2 _).symm (a i)
  have heq (ω : Fin n → ℝ) :
      ‖∑ i, ω i • z i‖ = Real.sqrt (∑ j, ‖∑ i, ω i • a i j‖ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
    rw [PiLp.norm_sq_eq_of_L2]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    simp [z]
  have hleft : Integrable (fun ω : Fin n → ℝ =>
      Real.sqrt (∑ j, ‖∑ i, ω i • a i j‖ ^ 2)) (signCubeMeasure n) := by
    have h := ((signCube_sum_memLp n z 1).integrable le_rfl).norm
    simp_rw [heq] at h
    exact h
  have hright := (signCube_matrix_integrable n m a).integral_prod_left.const_mul 3
  calc
    _ ≤ 3 * ∫ ω, Real.sqrt (∑ j, ‖∑ i, ω i • a i j‖ ^ 2) ∂signCubeMeasure n :=
      signCube_matrix_first n m a
    _ ≤ 3 * ∫ ω, 3 * ∫ η, ‖∑ j, η j • (∑ i, ω i • a i j)‖ ∂signCubeMeasure m
        ∂signCubeMeasure n := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact integral_mono hleft hright fun ω =>
        signCube_sqrt_energy_le_three_integral m (fun j => ∑ i, ω i • a i j)
    _ = _ := by rw [integral_const_mul]; ring

end
end SparseGridCertificate
