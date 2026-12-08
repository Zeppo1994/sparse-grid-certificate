import SparseGridCertificate.HaarAnalysis
import TauCeti.MeasureTheory.Integral.Average

open MeasureTheory
open scoped ENNReal unitInterval

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

/-- The dyadic atom at a power-of-two filtration level is the ordinary Haar
cell containing the point. -/
theorem dyadicAtom_two_pow (j : ℕ) (x : I) :
    TauCeti.unitInterval.dyadicAtom (2 ^ j) x = TauCeti.unitInterval.dyadicNum j x := by
  unfold TauCeti.unitInterval.dyadicAtom
  rw [Nat.log_pow (by norm_num : 1 < 2), if_pos (TauCeti.unitInterval.two_pow_le_dyadicNum j x)]

/-- Every point of a dyadic atom is at most one cell width from its base point. -/
theorem dist_le_dyadicAtom_width (j : ℕ) (x y : I)
    (hy : y ∈ TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x)) :
    dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
  have hy' : TauCeti.unitInterval.dyadicNum j y = TauCeti.unitInterval.dyadicNum j x := by
    rw [dyadicAtom_two_pow, TauCeti.unitInterval.mem_dyadicCell,
      TauCeti.unitInterval.log_dyadicNum] at hy
    exact hy
  have hidx : TauCeti.unitInterval.cellIdx (2 ^ j) x = TauCeti.unitInterval.cellIdx (2 ^ j) y := by
    simp only [TauCeti.unitInterval.dyadicNum] at hy'
    omega
  exact TauCeti.unitInterval.dist_le_one_div_of_cellIdx_eq (by positivity) hidx

/-- An average differs from a point value by at most a uniform oscillation
bound over a non-null set. -/
theorem norm_setAverage_sub_le_of_oscillation {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {s : Set α} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞)
    {f : α → E} (hf : IntegrableOn f s μ) (x : α) {C : ℝ} (hC : 0 ≤ C)
    (hosc : ∀ y ∈ s, ‖f y - f x‖ ≤ C) :
    ‖(⨍ y in s, f y ∂μ) - f x‖ ≤ C := by
  have h := TauCeti.norm_setAverage_le_of_norm_le_const (μ := μ) (s := s)
    (f := fun y => f y - f x) hC hosc
  have hc : (⨍ y in s, f y - f x ∂μ) = (⨍ y in s, f y ∂μ) - f x := by
    simpa only [Pi.sub_apply, setAverage_const hs0 hs] using
      (setAverage_sub (f := f) (g := fun _ => f x) hf (integrableOn_const hs))
  rwa [hc] at h

/-- A dyadic average changes a function by at most its local oscillation
across one cell, almost everywhere. -/
theorem norm_dyadicAverage_sub_le_localOscillation {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    (D : I → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hlocal : ∀ x y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) →
      ‖f y - f x‖ ≤ D x * (1 / ((2 ^ j : ℕ) : ℝ))) :
    ∀ᵐ x ∂(volume : Measure I), ‖dyadicAverage j f x - f x‖ ≤
      D x * (1 / ((2 ^ j : ℕ) : ℝ)) := by
  have hproj := TauCeti.unitInterval.dyadicProj_ae_eq (N := 2 ^ j) (𝕜 := 𝕜) (p := p)
    (by positivity) f
  have havg := TauCeti.unitInterval.condExp_dyadicFiltration_ae_eq (2 ^ j)
    ((Lp.memLp f).integrable Fact.out)
  filter_upwards [hproj, havg] with x hp' ha
  change (dyadicAverage j f) x = _ at hp'
  rw [hp', ha]
  let s := TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x)
  have hs0 : (volume : Measure I) s ≠ 0 := by
    apply TauCeti.unitInterval.volume_dyadicCell_ne_zero
    have h := TauCeti.unitInterval.dyadicAtom_mem_Ico (show 0 < 2 ^ j by positivity) x
    exact lt_of_lt_of_le (by positivity) h.1
  have hs : (volume : Measure I) s ≠ ∞ := measure_ne_top _ _
  apply norm_setAverage_sub_le_of_oscillation hs0 hs ((Lp.memLp f).integrable Fact.out).integrableOn
    x (mul_nonneg (hD x) (by positivity))
  intro y hy
  exact hlocal x y (dist_le_dyadicAtom_width j x y hy)


/-- A positive Haar level is controlled by the local oscillation on its
parent cell, with the expected one-cell-width factor. -/
theorem norm_haarBlock_succ_le_localOscillation {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    (D : I → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hlocal : ∀ x y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) →
      ‖f y - f x‖ ≤ D x * (1 / ((2 ^ j : ℕ) : ℝ))) :
    ∀ᵐ x ∂(volume : Measure I), ‖haarBlock (j + 1) f x‖ ≤
      2 * D x * (1 / ((2 ^ j : ℕ) : ℝ)) := by
  have hwidth : 1 / ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    push_cast
    rw [pow_succ]
    apply one_div_le_one_div_of_le hpos
    nlinarith
  have hid (x : I) : (2 * D x) * (1 / ((2 ^ (j + 1) : ℕ) : ℝ)) =
      D x * (1 / ((2 ^ j : ℕ) : ℝ)) := by
    push_cast
    rw [pow_succ]
    have hp : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  have hcoarse := norm_dyadicAverage_sub_le_localOscillation j f D hD hlocal
  have hfine := norm_dyadicAverage_sub_le_localOscillation (j + 1) f (fun x => 2 * D x)
    (fun x => mul_nonneg (by norm_num) (hD x)) (fun x y hy => by
      rw [hid]
      exact hlocal x y (hy.trans hwidth))
  filter_upwards [hcoarse, hfine, Lp.coeFn_sub (dyadicAverage (j + 1) f) (dyadicAverage j f)]
    with x hc hf hs
  change (dyadicAverage (j + 1) f - dyadicAverage j f) x = _ at hs
  change ‖(dyadicAverage (j + 1) f - dyadicAverage j f) x‖ ≤ _
  rw [hs, Pi.sub_apply]
  have ht : ‖dyadicAverage (j + 1) f x - dyadicAverage j f x‖ ≤
      ‖dyadicAverage (j + 1) f x - f x‖ + ‖f x - dyadicAverage j f x‖ := by
    simpa only [dist_eq_norm] using dist_triangle (dyadicAverage (j + 1) f x) (f x) (dyadicAverage j f x)
  have hc' : ‖f x - dyadicAverage j f x‖ ≤ D x * (1 / ((2 ^ j : ℕ) : ℝ)) := by
    simpa only [norm_sub_rev] using hc
  rw [hid] at hf
  nlinarith


/-- The dyadic averaging class is the cell-average function of any integrable
representative of the same Lp class. -/
theorem dyadicAverage_ae_eq_average_of_ae_eq {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    {g : I → 𝕜} (hfg : f =ᵐ[(volume : Measure I)] g) :
    dyadicAverage j f =ᵐ[(volume : Measure I)] fun x =>
      ⨍ y in TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x), g y := by
  have hproj := TauCeti.unitInterval.dyadicProj_ae_eq (N := 2 ^ j) (𝕜 := 𝕜) (p := p)
    (by positivity) f
  have havg := TauCeti.unitInterval.condExp_dyadicFiltration_ae_eq (2 ^ j)
    ((Lp.memLp f).integrable Fact.out)
  filter_upwards [hproj, havg] with x hp' ha
  change (dyadicAverage j f) x = _ at hp'
  rw [hp', ha]
  exact average_congr (ae_restrict_of_ae hfg)

/-- The local oscillation bound for a dyadic average can be checked on any
representative, including a continuous trigonometric polynomial. -/
theorem norm_dyadicAverage_sub_le_localOscillation_of_ae {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    {g : I → 𝕜} (hfg : f =ᵐ[(volume : Measure I)] g)
    (D : I → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hlocal : ∀ x y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) →
      ‖g y - g x‖ ≤ D x * (1 / ((2 ^ j : ℕ) : ℝ))) :
    ∀ᵐ x ∂(volume : Measure I), ‖dyadicAverage j f x - g x‖ ≤
      D x * (1 / ((2 ^ j : ℕ) : ℝ)) := by
  have hg : Integrable g (volume : Measure I) := ((Lp.memLp f).integrable Fact.out).congr hfg
  filter_upwards [dyadicAverage_ae_eq_average_of_ae_eq j f hfg] with x hx
  rw [hx]
  let s := TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x)
  have hs0 : (volume : Measure I) s ≠ 0 := by
    apply TauCeti.unitInterval.volume_dyadicCell_ne_zero
    have h := TauCeti.unitInterval.dyadicAtom_mem_Ico (show 0 < 2 ^ j by positivity) x
    exact lt_of_lt_of_le (by positivity) h.1
  have hs : (volume : Measure I) s ≠ ∞ := measure_ne_top _ _
  apply norm_setAverage_sub_le_of_oscillation hs0 hs hg.integrableOn
    x (mul_nonneg (hD x) (by positivity))
  intro y hy
  exact hlocal x y (dist_le_dyadicAtom_width j x y hy)

/-- Positive Haar blocks inherit a local oscillation bound established on
any representative. -/
theorem norm_haarBlock_succ_le_localOscillation_of_ae {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    {g : I → 𝕜} (hfg : f =ᵐ[(volume : Measure I)] g)
    (D : I → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hlocal : ∀ x y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) →
      ‖g y - g x‖ ≤ D x * (1 / ((2 ^ j : ℕ) : ℝ))) :
    ∀ᵐ x ∂(volume : Measure I), ‖haarBlock (j + 1) f x‖ ≤
      2 * D x * (1 / ((2 ^ j : ℕ) : ℝ)) := by
  have hwidth : 1 / ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    push_cast
    rw [pow_succ]
    apply one_div_le_one_div_of_le hpos
    nlinarith
  have hid (x : I) : (2 * D x) * (1 / ((2 ^ (j + 1) : ℕ) : ℝ)) =
      D x * (1 / ((2 ^ j : ℕ) : ℝ)) := by
    push_cast
    rw [pow_succ]
    have hp : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  have hcoarse := norm_dyadicAverage_sub_le_localOscillation_of_ae j f hfg D hD hlocal
  have hfine := norm_dyadicAverage_sub_le_localOscillation_of_ae (j + 1) f hfg (fun x => 2 * D x)
    (fun x => mul_nonneg (by norm_num) (hD x)) (fun x y hy => by
      rw [hid]
      exact hlocal x y (hy.trans hwidth))
  filter_upwards [hcoarse, hfine, Lp.coeFn_sub (dyadicAverage (j + 1) f) (dyadicAverage j f)]
    with x hc hf hs
  change (dyadicAverage (j + 1) f - dyadicAverage j f) x = _ at hs
  change ‖(dyadicAverage (j + 1) f - dyadicAverage j f) x‖ ≤ _
  rw [hs, Pi.sub_apply]
  have ht : ‖dyadicAverage (j + 1) f x - dyadicAverage j f x‖ ≤
      ‖dyadicAverage (j + 1) f x - g x‖ + ‖g x - dyadicAverage j f x‖ := by
    simpa only [dist_eq_norm] using dist_triangle (dyadicAverage (j + 1) f x) (g x) (dyadicAverage j f x)
  have hc' : ‖g x - dyadicAverage j f x‖ ≤ D x * (1 / ((2 ^ j : ℕ) : ℝ)) := by
    simpa only [norm_sub_rev] using hc
  rw [hid] at hf
  nlinarith

end
end SparseGridCertificate
