import SparseGridCertificate.FourierParseval

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- A shell with more frequencies than sampled sites contains a vanishing
polynomial in the unit mixed Sobolev ball with exact `L²` norm `2^(-r*N)`. -/
theorem exists_unit_shell_polynomial_vanishing_two {d N : ℕ} (r : ℝ)
    (nodes : Finset (UnitAddTorus (Fin d))) (hcard : nodes.card < (fourierShell d N).card) :
    ∃ f : C(UnitAddTorus (Fin d), ℂ),
      (∀ x ∈ nodes, f x = 0) ∧ mixedSobolevNorm 2 r f = 1 ∧
        eLpNorm f 2 volume = ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) := by
  obtain ⟨coeff, hcoeff, hzero⟩ := exists_nonzero_synthesizeFourier_vanishing (fourierShell d N) nodes hcard
  let u := synthesizeFourier (fourierShell d N) coeff
  let w := ENNReal.ofReal ((2 : ℝ) ^ (r * (N : ℝ)))
  let e := eLpNorm u 2 volume
  have hfin : e ≠ ∞ :=
    (u.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have hzero_e : e ≠ 0 := by
    intro he
    have hu : (u : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff two_ne_zero).mp he
    apply hcoeff
    ext x
    exact congrFun ((Continuous.ae_eq_iff_eq volume u.continuous continuous_zero).mp hu) x
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let c : ℂ := ((w * e).toReal⁻¹ : ℝ)
  let f := synthesizeFourier (fourierShell d N) (c • coeff)
  have hec : ‖c‖ₑ = (w * e)⁻¹ := by
    have hc : (0 : ℝ) < (w * e).toReal :=
      ENNReal.toReal_pos (mul_ne_zero hw0 hzero_e) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    rw [← ofReal_norm]
    dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc.le),
      ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)]
  have heq : eLpNorm f 2 volume = w⁻¹ := by
    have hf : (f : UnitAddTorus (Fin d) → ℂ) = c • (u : UnitAddTorus (Fin d) → ℂ) := by
      exact congrArg (fun z : C(UnitAddTorus (Fin d), ℂ) => (z : UnitAddTorus (Fin d) → ℂ))
        (map_smul (synthesizeFourier (fourierShell d N)) c coeff)
    rw [hf, eLpNorm_const_smul, hec]
    change (w * e)⁻¹ * e = w⁻¹
    rw [ENNReal.mul_inv (Or.inl hw0) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel hzero_e hfin, mul_one]
  refine ⟨f, fun x hx => ?_, ?_, ?_⟩
  · simp [f, map_smul, hzero x hx]
  · change mixedSobolevNorm 2 r (synthesizeFourier (fourierShell d N) (c • coeff)) = 1
    rw [mixedSobolevNorm_shell 2 r (by norm_num), mixedSobolevNorm_two_zero_continuous]
    change w * eLpNorm f 2 volume = 1
    rw [heq, ENNReal.mul_inv_cancel hw0 ENNReal.ofReal_ne_top]
  · rw [heq]
    dsimp [w]
    rw [neg_mul, Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity)]

/-- The levelwise lower bound for any linear sampling algorithm based on
fewer sites than the dimension of that Fourier shell. -/
theorem linear_sampling_error_lower_two {d N : ℕ} (r : ℝ)
    (nodes : Finset (UnitAddTorus (Fin d))) (hcard : nodes.card < (fourierShell d N).card)
    (A : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] (UnitAddTorus (Fin d) → ℂ))
    (huses : ∀ f g : C(UnitAddTorus (Fin d), ℂ), (∀ x ∈ nodes, f x = g x) → A f = A g) :
    ∃ f : C(UnitAddTorus (Fin d), ℂ), mixedSobolevNorm 2 r f = 1 ∧
      ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) ≤
        eLpNorm ((f : UnitAddTorus (Fin d) → ℂ) - A f) 2 volume := by
  obtain ⟨f, hf, hunit, hnorm⟩ := exists_unit_shell_polynomial_vanishing_two r nodes hcard
  have hA : A f = 0 := (huses f 0 (fun x hx => hf x hx)).trans A.map_zero
  exact ⟨f, hunit, by rw [hA, sub_zero, hnorm]⟩

end SparseGridCertificate
