import SparseGridCertificate.TrigPeriodicRiesz
import SparseGridCertificate.TensorDirectionalMaximal

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- A finite torus Fourier polynomial, with an explicit frequency domain. -/
noncomputable def torusFinitePolynomial {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ := ∑ n ∈ S, c n * UnitAddTorus.mFourier n x

theorem continuous_torusFinitePolynomial {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    Continuous (torusFinitePolynomial S c) := by unfold torusFinitePolynomial; fun_prop

/-- The frequency domain obtained by retaining a half-open interval along
one coordinate of a finite torus Fourier polynomial. -/
def axisIntervalFrequencies {d : ℕ} (i : Fin d) (a b : ℤ) (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  S.filter (fun n => a ≤ n i ∧ n i < b)

private theorem torusFinitePolynomial_axis_section {d : ℕ} (i : Fin (d + 1))
    (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ)
    (x : UnitAddTorus (Fin d)) (t : UnitAddCircle) :
    torusFinitePolynomial S c ((MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) i).symm (t, x)) =
      ∑ n ∈ S, (c n * ∏ j : Fin d, AddCircle.fourier (n (i.succAbove j)) (x j)) * AddCircle.fourier (n i) t := by
  unfold torusFinitePolynomial
  apply Finset.sum_congr rfl
  intro n _
  let y := (MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) i).symm (t, x)
  have he : UnitAddTorus.mFourier n y = AddCircle.fourier (n i) t *
      ∏ j : Fin d, AddCircle.fourier (n (i.succAbove j)) (x j) := by
    change (∏ j, AddCircle.fourier (n j) (y j)) = _
    rw [i.prod_univ_succAbove]
    simp [y, Fin.insertNthEquiv_apply]
  rw [he]
  ring

private noncomputable def circleSectionLp {d : ℕ} (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (i : Fin (d + 1))
    (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  ∑ n ∈ S, (c n * ∏ j : Fin d, AddCircle.fourier (n (i.succAbove j)) (x j)) • AddCircle.fourierLp (ENNReal.ofReal p) (n i)

private theorem circleSectionLp_ae {d : ℕ} (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (i : Fin (d + 1))
    (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    circleSectionLp p i S c x =ᵐ[(AddCircle.haarAddCircle : Measure UnitAddCircle)] fun t =>
      torusFinitePolynomial S c ((MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) i).symm (t, x)) := by
  unfold circleSectionLp
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  let v (n : Fin (d + 1) → ℤ) := c n * ∏ j : Fin d, AddCircle.fourier (n (i.succAbove j)) (x j)
  have he (n : Fin (d + 1) → ℤ) (_ : n ∈ S) :
      ⇑(v n • AddCircle.fourierLp (ENNReal.ofReal p) (n i)) =ᵐ[(AddCircle.haarAddCircle : Measure UnitAddCircle)]
        fun t => v n * AddCircle.fourier (n i) t := (Lp.coeFn_smul _ _).trans
    ((AddCircle.coeFn_fourierLp (ENNReal.ofReal p) (n i)).const_smul (v n))
  refine (eventuallyEq_sum he).trans (Filter.Eventually.of_forall fun t => ?_)
  simp only [Finset.sum_apply, torusFinitePolynomial_axis_section, v]

private theorem trigLpInterval_circleSectionLp {d : ℕ} (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (i : Fin (d + 1)) {a b : ℤ} (hab : a ≤ b) (S : Finset (Fin (d + 1) → ℤ))
    (c : (Fin (d + 1) → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    trigLpInterval p a b (circleSectionLp p i S c x) = circleSectionLp p i (axisIntervalFrequencies i a b S) c x := by
  simp only [circleSectionLp, axisIntervalFrequencies, map_sum, map_smul,
    trigLpInterval_fourier p hp a b _ hab, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

noncomputable def axisIntervalVectorConstant (p : ℝ) (m : ℕ) [Fact (1 ≤ ENNReal.ofReal p)] : ℝ≥0∞ :=
  2 * (3 * ‖trigRieszLp p‖ₑ * (m : ℝ≥0∞))

theorem axisIntervalVectorConstant_ne_top (p : ℝ) (m : ℕ) [Fact (1 ≤ ENNReal.ofReal p)] :
    axisIntervalVectorConstant p m ≠ ∞ := by
  unfold axisIntervalVectorConstant
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top eNorm_ne_top) (ENNReal.natCast_ne_top _))

/-- Sharp half-open interval selection along any torus axis is bounded on
vector Lp uniformly in every component's endpoints and frequency domain. -/
theorem torusAxisInterval_vector_le {d : ℕ} (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) (i : Fin (d + 1))
    (a b : ℕ → ℤ) (hab : ∀ l, a l ≤ b l) (S : ℕ → Finset (Fin (d + 1) → ℤ))
    (c : ℕ → ((Fin (d + 1) → ℤ) → ℂ)) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (axisIntervalFrequencies i (a l) (b l) (S l)) (c l) x‖ₑ))
        (ENNReal.ofReal p) volume ≤ axisIntervalVectorConstant p m *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (ENNReal.ofReal p) volume := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) i
  let ν : Measure UnitAddCircle := AddCircle.haarAddCircle
  let η : Measure (UnitAddTorus (Fin d)) := volume
  let X' := UnitAddCircle × UnitAddTorus (Fin d)
  let G (l : ℕ) (x : X d) := torusFinitePolynomial (S l) (c l) x
  let F (l : ℕ) (x : X d) := torusFinitePolynomial (axisIntervalFrequencies i (a l) (b l) (S l)) (c l) x
  let V (l : ℕ) (x : UnitAddTorus (Fin d)) := circleSectionLp p i (S l) (c l) x
  let A (x : X') := ENNReal.lqNorm 2 (fun l => ‖F l (E.symm x)‖ₑ)
  let B (x : X') := ENNReal.lqNorm 2 (fun l => ‖G l (E.symm x)‖ₑ)
  have hmp : MeasurePreserving E (volume : Measure (X d)) (ν.prod η) := by
    change MeasurePreserving E (Measure.pi (fun _ : Fin (d + 1) => (volume : Measure UnitAddCircle)))
      (ν.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
    rw [show ν = (volume : Measure UnitAddCircle) from TorusHaar.volume_eq_haarAddCircle.symm]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure UnitAddCircle)) i
  have hA : Measurable A := measurable_lqNorm_comp (fun l => ((continuous_torusFinitePolynomial _ _).measurable.comp E.symm.measurable).eNorm) 2
  have hB : Measurable B := measurable_lqNorm_comp (fun l => ((continuous_torusFinitePolynomial _ _).measurable.comp E.symm.measurable).eNorm) 2
  have hsection (x : UnitAddTorus (Fin d)) :
      eLpNorm (fun t => A (t, x)) (ENNReal.ofReal p) ν ≤ axisIntervalVectorConstant p m *
        eLpNorm (fun t => B (t, x)) (ENNReal.ofReal p) ν := by
    have h := trigLpInterval_vector_le p hp m hm hpm a b (fun l => V l x)
    have he (l : ℕ) : V l x =ᵐ[ν] fun t => G l (E.symm (t, x)) := circleSectionLp_ae p i (S l) (c l) x
    have hf (l : ℕ) : trigLpInterval p (a l) (b l) (V l x) =ᵐ[ν] fun t => F l (E.symm (t, x)) := by
      change ⇑(trigLpInterval p (a l) (b l) (circleSectionLp p i (S l) (c l) x)) =ᵐ[ν] _
      rw [trigLpInterval_circleSectionLp p hp i (hab l)]
      exact circleSectionLp_ae p i _ _ x
    have h₁ : (fun t => (∑' l, ‖(V l x) t‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[ν] fun t => B (t, x) := by
      filter_upwards [ae_all_iff.mpr he] with t ht
      simp only [B, ENNReal.lqNorm_eq_tsum (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp), ENNReal.toReal_ofNat,
        ENNReal.rpow_two, one_div, ht]
    have h₂ : (fun t => (∑' l, ‖trigLpInterval p (a l) (b l) (V l x) t‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[ν]
        fun t => A (t, x) := by
      filter_upwards [ae_all_iff.mpr hf] with t ht
      simp only [A, ENNReal.lqNorm_eq_tsum (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp), ENNReal.toReal_ofNat,
        ENNReal.rpow_two, one_div, ht]
    rwa [eLpNorm_congr_ae h₁, eLpNorm_congr_ae h₂] at h
  have h := eLpNorm_prod_le_of_sections (μ := ν) (ν := ν) (η := η) (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
    ENNReal.ofReal_ne_top (axisIntervalVectorConstant_ne_top p m) hA hB hsection
  have hAe : A ∘ E = (fun x => ENNReal.lqNorm 2 (fun l => ‖F l x‖ₑ)) := by
    funext x
    simp only [A, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  have hBe : B ∘ E = (fun x => ENNReal.lqNorm 2 (fun l => ‖G l x‖ₑ)) := by
    funext x
    simp only [B, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  change eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖F l x‖ₑ)) (ENNReal.ofReal p) volume ≤
    axisIntervalVectorConstant p m * eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖G l x‖ₑ)) (ENNReal.ofReal p) volume
  rw [← hAe, ← hBe]
  rw [eLpNorm_comp_measurePreserving hA.aestronglyMeasurable hmp,
    eLpNorm_comp_measurePreserving hB.aestronglyMeasurable hmp]
  exact h

end SparseGridCertificate
