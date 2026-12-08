import SparseGridCertificate.FourierAxisBlocks
import Mathlib.Analysis.PSeries

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section

private abbrev Circle := UnitAddTorus (Fin 1)
private abbrev CircleLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure Circle)

/-- The rank-one Fourier coefficient operator at a circle frequency. -/
def circleFourierProjection (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) : CircleLp p →L[ℂ] CircleLp p :=
  (Torus.coeffCLM p (fun _ : Fin 1 => n)).smulRight (mFourierLp p (fun _ : Fin 1 => n))

/-- Summable perturbations of the identity yield a bounded Lp multiplier. -/
def summableCircleMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℤ → ℂ) : CircleLp p →L[ℂ] CircleLp p :=
  ContinuousLinearMap.id ℂ _ + ∑' n, c n • circleFourierProjection p n

theorem summable_circleFourierProjection (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (hc : Summable c) : Summable (fun n => c n • circleFourierProjection p n) := by
  let K := ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure Circle) ℂ‖
  have hnorm (n : ℤ) : ‖mFourierLp p (fun _ : Fin 1 => n)‖ ≤ K := by
    change ‖ContinuousMap.toLp (E := ℂ) p (volume : Measure Circle) ℂ (mFourier (fun _ : Fin 1 => n))‖ ≤ K
    calc
      _ ≤ K * ‖(mFourier (fun _ : Fin 1 => n) : C(Circle, ℂ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = K := by rw [mFourier_norm, mul_one]
  refine Summable.of_norm_bounded ((summable_norm_iff.mpr hc).mul_right K) ?_
  intro n
  rw [norm_smul, circleFourierProjection, ContinuousLinearMap.norm_smulRight_apply]
  calc
    _ ≤ ‖c n‖ * (1 * K) := by
      gcongr
      · exact Torus.norm_coeffCLM_le _
      · exact hnorm n
    _ = _ := by ring

/-- The operator multiplies the nth Fourier character by 1 + c n. -/
theorem summableCircleMultiplier_character (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (hc : Summable c) (n : ℤ) :
    summableCircleMultiplier p c (mFourierLp p (fun _ : Fin 1 => n)) =
      (1 + c n) • mFourierLp p (fun _ : Fin 1 => n) := by
  have hs := summable_circleFourierProjection p c hc
  unfold summableCircleMultiplier
  change mFourierLp p (fun _ : Fin 1 => n) + (∑' m, c m • circleFourierProjection p m) (mFourierLp p (fun _ : Fin 1 => n)) = _
  have heval := (ContinuousLinearMap.apply ℂ (CircleLp p) (mFourierLp p (fun _ : Fin 1 => n))).map_tsum hs
  change (∑' m, c m • circleFourierProjection p m) (mFourierLp p (fun _ : Fin 1 => n)) = _ at heval
  rw [heval]
  have hpoint (m : ℤ) : (c m • circleFourierProjection p m) (mFourierLp p (fun _ : Fin 1 => n)) =
      if m = n then c m • mFourierLp p (fun _ : Fin 1 => n) else 0 := by
    change c m • ((Torus.coeffCLM p (fun _ : Fin 1 => m)).smulRight
      (mFourierLp p (fun _ : Fin 1 => m)) (mFourierLp p (fun _ : Fin 1 => n))) = _
    rw [ContinuousLinearMap.smulRight_apply, Torus.coeffCLM_apply, Torus.mFourierCoeff_mFourierLp]
    by_cases h : m = n
    · subst m; simp
    · have hne : (fun _ : Fin 1 => n) ≠ (fun _ : Fin 1 => m) := by
        intro hh
        exact h (congrFun hh 0).symm
      simp [h, hne]
  simp only [ContinuousLinearMap.apply_apply, hpoint, tsum_ite_eq, add_smul, one_smul]

/-- A real power is uniformly Lipschitz on the compact interval [1,2]. -/
theorem one_add_rpow_lipschitz (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |(1 + x) ^ s - 1| ≤ K * x := by
  have hd : ContDiffOn ℝ 1 (fun x : ℝ => (1 + x) ^ s) (Set.Icc 0 1) := by
    apply ContDiffOn.rpow (contDiffOn_const.add contDiffOn_id) contDiffOn_const
    intro x hx
    change 1 + x ≠ 0
    linarith [hx.1]
  obtain ⟨K, hK⟩ := hd.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 1) isCompact_Icc
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro x hx
  have h := hK.dist_le_mul x hx 0 (by simp)
  simpa only [Real.dist_eq, add_zero, Real.one_rpow, sub_zero, abs_of_nonneg hx.1] using h

/-- The Bessel-to-max-frequency ratio minus one; its zero-frequency value is
zero under the usual real division convention. -/
def besselCorrection (t : ℝ) (n : ℤ) : ℂ :=
  (((1 + 1 / (n : ℝ) ^ 2) ^ (t / 2) - 1 : ℝ) : ℂ)

theorem summable_besselCorrection (t : ℝ) : Summable (besselCorrection t) := by
  obtain ⟨K, hK, hbound⟩ := one_add_rpow_lipschitz (t / 2)
  have hs : Summable (fun n : ℤ => K * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left K
  refine Summable.of_norm_bounded hs ?_
  intro n
  have hx0 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have hx1 : 1 / (n : ℝ) ^ 2 ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hnat : 1 ≤ n.natAbs := by omega
      have habs : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hnat
      have he : (n.natAbs : ℝ) = |(n : ℝ)| := by
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n)
        simpa using hcast
      rw [he] at habs
      have hsquare : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      exact (div_le_one (by positivity : 0 < (n : ℝ) ^ 2)).2 hsquare
  change ‖(((1 + 1 / (n : ℝ) ^ 2) ^ (t / 2) - 1 : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hbound (1 / (n : ℝ) ^ 2) ⟨hx0, hx1⟩

/-- The summable perturbation is exactly the quotient of the standard Bessel
symbol by the max-frequency symbol. -/
theorem besselCorrection_mul_maxWeight (t : ℝ) (n : ℤ) :
    (1 + besselCorrection t n) * (((max 1 (n.natAbs : ℝ)) ^ t : ℝ) : ℂ) =
      (((1 + (n : ℝ) ^ 2) ^ (t / 2) : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [besselCorrection]
  · have hnat : 1 ≤ n.natAbs := by omega
    have hna : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hnat
    have he : (n.natAbs : ℝ) = |(n : ℝ)| := by
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n)
      simpa using hcast
    have hsquare : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by rw [he, sq_abs]
    have hp : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hratio : (1 : ℝ) + 1 / (n : ℝ) ^ 2 = (1 + (n : ℝ) ^ 2) / ((n : ℝ) ^ 2) := by
      field_simp
      ring
    have hpow : (n.natAbs : ℝ) ^ t = ((n : ℝ) ^ 2) ^ (t / 2) := by
      rw [← hsquare, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n.natAbs : ℝ))]
      congr 1
      ring
    have hreal : (1 + 1 / (n : ℝ) ^ 2) ^ (t / 2) * (max 1 (n.natAbs : ℝ)) ^ t =
        (1 + (n : ℝ) ^ 2) ^ (t / 2) := by
      rw [max_eq_right hna, hpow, hratio, Real.div_rpow (by positivity) hp.le]
      exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hp _))
    have hc : 1 + besselCorrection t n = (((1 + 1 / (n : ℝ) ^ 2) ^ (t / 2) : ℝ) : ℂ) := by
      simp [besselCorrection]
    rw [hc, ← Complex.ofReal_mul, hreal]

/-- The actual Lp multiplier converting max-frequency derivatives to Bessel
derivatives, with the reciprocal obtained by negating t. -/
def besselComparisonMultiplier (t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : CircleLp p →L[ℂ] CircleLp p :=
  summableCircleMultiplier p (besselCorrection t)

theorem besselComparisonMultiplier_character (t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    besselComparisonMultiplier t p (mFourierLp p (fun _ : Fin 1 => n)) =
      (1 + besselCorrection t n) • mFourierLp p (fun _ : Fin 1 => n) :=
  summableCircleMultiplier_character p (besselCorrection t) (summable_besselCorrection t) n

/-- The comparison multipliers for opposite orders are reciprocal. -/
theorem besselCorrection_mul_neg (t : ℝ) (n : ℤ) :
    (1 + besselCorrection (-t) n) * (1 + besselCorrection t n) = 1 := by
  have hbase : 0 < (1 : ℝ) + 1 / (n : ℝ) ^ 2 := by positivity
  have he (u : ℝ) : 1 + besselCorrection u n = (((1 + 1 / (n : ℝ) ^ 2) ^ (u / 2) : ℝ) : ℂ) := by
    simp [besselCorrection]
  rw [he, he, ← Complex.ofReal_mul, ← Real.rpow_add hbase]
  have hz : -t / 2 + t / 2 = 0 := by ring
  rw [hz, Real.rpow_zero]
  simp

/-- The reciprocal correction converts a Bessel frequency weight back to
the max-frequency weight. -/
theorem besselCorrection_neg_mul_besselWeight (t : ℝ) (n : ℤ) :
    (1 + besselCorrection (-t) n) * (((1 + (n : ℝ) ^ 2) ^ (t / 2) : ℝ) : ℂ) =
      (((max 1 (n.natAbs : ℝ)) ^ t : ℝ) : ℂ) := by
  rw [← besselCorrection_mul_maxWeight, ← mul_assoc, besselCorrection_mul_neg, one_mul]


end
end SparseGridCertificate
