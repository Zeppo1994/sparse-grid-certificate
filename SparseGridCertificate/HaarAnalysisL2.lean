import SparseGridCertificate.HaarAnalysis
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

open MeasureTheory
open scoped ENNReal unitInterval InnerProductSpace

namespace SparseGridCertificate
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The dyadic averaging operator on L² agrees with orthogonal conditional
expectation. -/
theorem dyadicAverage_eq_condExpL2 (j : ℕ) (f : Lp 𝕜 2 (volume : Measure I)) :
    dyadicAverage j f =
      (condExpL2 𝕜 𝕜 (TauCeti.unitInterval.dyadicFiltration.le (2 ^ j)) f :
        Lp 𝕜 2 (volume : Measure I)) := by
  apply Lp.ext
  have h₁ := TauCeti.unitInterval.dyadicProj_ae_eq (𝕜 := 𝕜) (p := 2)
    (N := 2 ^ j) (by positivity) f
  have h₂ := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := 𝕜)
    (TauCeti.unitInterval.dyadicFiltration.le (2 ^ j))
  simpa [dyadicAverage] using h₁.trans h₂.symm

/-- Dyadic conditional averages are self-adjoint on L². -/
theorem inner_dyadicAverage_left_eq_right (j : ℕ)
    (f g : Lp 𝕜 2 (volume : Measure I)) :
    ⟪dyadicAverage j f, g⟫_𝕜 = ⟪f, dyadicAverage j g⟫_𝕜 := by
  rw [dyadicAverage_eq_condExpL2, dyadicAverage_eq_condExpL2]
  exact inner_condExpL2_left_eq_right (TauCeti.unitInterval.dyadicFiltration.le (2 ^ j))

/-- Each Haar level is self-adjoint on L². -/
theorem inner_haarBlock_left_eq_right (j : ℕ)
    (f g : Lp 𝕜 2 (volume : Measure I)) :
    ⟪haarBlock j f, g⟫_𝕜 = ⟪f, haarBlock j g⟫_𝕜 := by
  cases j with
  | zero => exact inner_dyadicAverage_left_eq_right 0 f g
  | succ j =>
    change ⟪dyadicAverage (j + 1) f - dyadicAverage j f, g⟫_𝕜 =
      ⟪f, dyadicAverage (j + 1) g - dyadicAverage j g⟫_𝕜
    rw [inner_sub_left, inner_sub_right]
    rw [inner_dyadicAverage_left_eq_right, inner_dyadicAverage_left_eq_right]

/-- Distinct Haar levels are orthogonal in L². -/
theorem inner_haarBlock_eq_zero_of_ne {j k : ℕ} (h : j ≠ k)
    (f g : Lp 𝕜 2 (volume : Measure I)) :
    ⟪haarBlock j f, haarBlock k g⟫_𝕜 = 0 := by
  rw [inner_haarBlock_left_eq_right, haarBlock_apply_haarBlock]
  simp [h]

/-- Pythagoras for an arbitrary finite collection of Haar levels. -/
theorem haarBlock_finset_norm_sq (s : Finset ℕ)
    (f : Lp 𝕜 2 (volume : Measure I)) :
    ‖∑ j ∈ s, haarBlock j f‖ ^ 2 = ∑ j ∈ s, ‖haarBlock j f‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have horth : ⟪haarBlock j f, ∑ k ∈ s, haarBlock k f⟫_𝕜 = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro k hk
      exact inner_haarBlock_eq_zero_of_ne (by intro h; subst k; exact hj hk) f f
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
      (haarBlock j f) (∑ k ∈ s, haarBlock k f) horth
    nlinarith [ih]

/-- Finite one-coordinate Haar square energy is bounded by the L² energy. -/
theorem sum_haarBlock_norm_sq_le (j : ℕ) (f : Lp 𝕜 2 (volume : Measure I)) :
    (∑ k ∈ Finset.range (j + 1), ‖haarBlock k f‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  rw [← haarBlock_finset_norm_sq, sum_haarBlock_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_dyadicAverage_apply_le j f) 2

/-- The integral of the finite Haar square function is the squared norm of
the corresponding finite Haar projection. -/
theorem integral_haarBlock_square_eq_norm_sq (s : Finset ℕ)
    (f : Lp 𝕜 2 (volume : Measure I)) :
    ∫ x, ∑ j ∈ s, ‖haarBlock j f x‖ ^ 2 = ‖∑ j ∈ s, haarBlock j f‖ ^ 2 := by
  rw [integral_finsetSum _ (fun j _ =>
    (Lp.memLp (haarBlock j f)).integrable_norm_pow two_ne_zero)]
  rw [haarBlock_finset_norm_sq]
  apply Finset.sum_congr rfl
  intro j hj
  exact Lp.integral_norm_sq_eq_norm_sq (haarBlock j f)

/-- The finite 1D Haar square function has its exact L² bound. -/
theorem integral_haarBlock_square_le_norm_sq (J : ℕ)
    (f : Lp 𝕜 2 (volume : Measure I)) :
    ∫ x, ∑ j ∈ Finset.range (J + 1), ‖haarBlock j f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [integral_haarBlock_square_eq_norm_sq, sum_haarBlock_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_dyadicAverage_apply_le J f) 2

/-- Parseval for the one-dimensional Haar level energies in L². -/
theorem hasSum_haarBlock_norm_sq (f : Lp 𝕜 2 (volume : Measure I)) :
    HasSum (fun j => ‖haarBlock j f‖ ^ 2) (‖f‖ ^ 2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _).2
  apply (Filter.tendsto_add_atTop_iff_nat 1).1
  have h := (tendsto_sum_haarBlock (p := (2 : ℝ≥0∞)) (by norm_num) f).norm.pow 2
  simpa only [haarBlock_finset_norm_sq] using h

end
end SparseGridCertificate
