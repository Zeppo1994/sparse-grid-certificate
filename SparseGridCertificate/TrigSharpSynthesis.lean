import SparseGridCertificate.TrigSharpSynthesisBands
import SparseGridCertificate.TrigSynthesisPolynomial
import SparseGridCertificate.SamplingFourierAnalysis

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The uniform constant in the finite sharp-band synthesis estimate. -/
noncomputable def trigSharpSynthesisConstant (d : ℕ) (p : ℝ) (m : ℕ) (s : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (s * (d + 1 : ℕ))) *
    ((1 - (2 : ℝ≥0∞) ^ (-s))⁻¹) ^ (d + 1) * (2 * axisIntervalVectorConstant p m) ^ (d + 1)

theorem trigSharpSynthesisConstant_ne_top {d m : ℕ} {p s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hs : 0 < s) :
    trigSharpSynthesisConstant d p m s ≠ ∞ := by
  have hq : (2 : ℝ≥0∞) ^ (-s) < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  unfold trigSharpSynthesisConstant
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne')))
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) (axisIntervalVectorConstant_ne_top p m)))

/-- Finite product-rectangle synthesis in the sharp mixed Sobolev norm,
using actual Fourier projections and all Banach exponents. -/
theorem mixedSobolevNorm_sum_torusFinitePolynomial_le {d : ℕ} (p s : ℝ) (hp : 1 < p) (hs : 0 < s)
    [Fact (1 ≤ ENNReal.ofReal p)] (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (t : Finset (Fin (d + 1) → ℕ))
    (S : (Fin (d + 1) → ℕ) → Finset (Fin (d + 1) → ℤ))
    (c : (Fin (d + 1) → ℕ) → (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ v ∈ t, ∀ n ∈ S v, ∀ i, (n i).natAbs ≤ 2 ^ v i) :
    mixedSobolevNorm p s (∑ v ∈ t, torusFinitePolynomial (S v) (c v)) ≤
      trigSharpSynthesisConstant d p m s * trigSquareNorm p s
        (fun v => if v ∈ t then torusFinitePolynomial (S v) (c v) else 0) := by
  let I := Fin (d + 1) → ℕ
  letI : Infinite I := Infinite.of_injective (fun n : ℕ => fun _ : Fin (d + 1) => n)
    (fun _ _ h => congrFun h 0)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp₁ : 1 ≤ ENNReal.ofReal p := Fact.out
  let P (v : I) := torusFinitePolynomial (S v) (c v)
  let W (v : I) : ℝ := (2 : ℝ) ^ (s * (∑ i, v i : ℕ))
  let D (v : I) (n : Fin (d + 1) → ℤ) := (W v : ℂ) * c v n
  let q := (2 : ℝ≥0∞) ^ (-s)
  let A (h : I) := (2 : ℝ≥0∞) ^ (s * (d + 1 : ℕ)) * q ^ (∑ i, h i)
  let C := (2 * axisIntervalVectorConstant p m) ^ (d + 1)
  let H := trigSynthesisShifts t
  let V (h u : I) := trigSynthesisShiftValid u h ∧ trigSynthesisSource u h ∈ t
  let U (h u : I) := if V h u then S (trigSynthesisSource u h) else ∅
  let F (h u : I) := torusFinitePolynomial ((U h u).filter (fun n => n ∈ frequencyBox u))
    (D (trigSynthesisSource u h))
  let G (h u : I) := torusFinitePolynomial (U h u) (D (trigSynthesisSource u h))
  let J (v : I) := if v ∈ t then P v else 0
  let SQ (f : I → X d → ℂ) (x : X d) := ENNReal.lqNorm 2 (fun u => ‖f u x‖ₑ)
  let B (x : X d) := ENNReal.lqNorm 2 (fun v => Rd.mixedWeight s v * ‖J v x‖ₑ)
  have hW (v : I) : ‖(W v : ℂ)‖ₑ = Rd.mixedWeight s v := by
    rw [trig_mixedWeight_eq_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by dsimp [W]; positivity)]
  have hJ (v : I) : Measurable (J v) := by
    by_cases hv : v ∈ t
    · simpa only [J, ite_eq_left hv] using (continuous_torusFinitePolynomial (S v) (c v)).measurable
    · rw [show J v = 0 from ite_eq_right hv]
      exact measurable_const
  have hF (h u : I) : Measurable (F h u) := (continuous_torusFinitePolynomial _ _).measurable
  have hFin (h : I) : eLpNorm (SQ (F h)) (ENNReal.ofReal p) volume ≤
      C * eLpNorm B (ENNReal.ofReal p) volume := by
    have hband := torusSharpBands_vector_le p hp m hm hpm (fun u : I => u) (U h) (fun u => D (trigSynthesisSource u h))
    refine hband.trans (mul_le_mul_right ?_ _)
    apply eLpNorm_mono_eNorm (measurable_lqNorm_comp
      (fun u : I => (continuous_torusFinitePolynomial (U h u) (D (trigSynthesisSource u h))).measurable.eNorm) 2).aestronglyMeasurable
    intro x
    simp only [eNorm_eq_self]
    have he (u : I) : ‖G h u x‖ₑ =
        if V h u then Rd.mixedWeight s (trigSynthesisSource u h) * ‖P (trigSynthesisSource u h) x‖ₑ else 0 := by
      by_cases hu : V h u
      · simp only [G, U, ite_eq_left hu, D, P, torusFinitePolynomial_mul_coeff, eNorm_mul, hW]
      · simp [G, U, hu, torusFinitePolynomial]
    have hj (v : I) : Rd.mixedWeight s v * ‖J v x‖ₑ =
        if v ∈ t then Rd.mixedWeight s v * ‖P v x‖ₑ else 0 := by
      by_cases hv : v ∈ t <;> simp [J, hv]
    change SQ (G h) x ≤ B x
    simp only [SQ, B, he, hj]
    exact lqNorm_trigSynthesisShift_le h t (fun v => Rd.mixedWeight s v * ‖P v x‖ₑ)
  have hpoint (u : I) (x : X d) :
      Rd.mixedWeight s u * ‖fourierBlock u (∑ v ∈ t, P v) x‖ₑ ≤
        ∑ h ∈ H, A h * ‖F h u x‖ₑ := by
    rw [fourierBlock_finsetSum t P (fun v _ => continuous_torusFinitePolynomial (S v) (c v) )]
    simp only [Finset.sum_apply]
    have hz (v : I) (hv : v ∈ t) (h : ¬ ∀ i, u i ≤ v i + 1) : fourierBlock u (P v) x = 0 := by
      rw [fourierBlock_torusFinitePolynomial_eq_zero_of_rect_support u v (S v) (c v) (hS v hv) h]
      rfl
    rw [sum_trigSynthesisShifts t u (fun v => fourierBlock u (P v) x) hz]
    refine (mul_le_mul_right (eNorm_sum_le _ _) _).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hv : V h u
    · rw [ite_eq_left hv, trigSynthesisShift_weight s u h hv.1]
      simp only [F, U, ite_eq_left hv, D, torusFinitePolynomial_mul_coeff, eNorm_mul, hW,
        P, fourierBlock_torusFinitePolynomial, A, q, mul_assoc]
    · have hnot : ¬ (trigSynthesisShiftValid u h ∧ trigSynthesisSource u h ∈ t) := hv
      simp only [F, U, ite_eq_right hv, ite_eq_right hnot, Finset.filter_empty, torusFinitePolynomial,
        Finset.sum_empty, eNorm_zero, mul_zero]
  let L (x : X d) := ENNReal.lqNorm 2 (fun u => Rd.mixedWeight s u * ‖fourierBlock u (∑ v ∈ t, P v) x‖ₑ)
  have hmeas : Measurable L := measurable_lqNorm_comp (fun u =>
    (show Continuous (fourierBlock u (∑ v ∈ t, P v)) from by unfold fourierBlock; fun_prop).measurable.eNorm.const_mul _) 2
  have hsum (x : X d) : L x ≤ ∑ h ∈ H, A h * SQ (F h) x := by
    calc
      _ ≤ ENNReal.lqNorm 2 (fun u => ∑ h ∈ H, A h * ‖F h u x‖ₑ) :=
        ENNReal.lqNorm_mono (fun u => hpoint u x)
      _ ≤ ∑ h ∈ H, ENNReal.lqNorm 2 (fun u => A h * ‖F h u x‖ₑ) :=
        ENNReal.lqNorm_sum_le (by norm_num) _ _
      _ = _ := Finset.sum_congr rfl (fun h _ => ENNReal.lqNorm_const_mul _ _)
  have hgeom : ∑ h ∈ H, A h ≤ (2 : ℝ≥0∞) ^ (s * (d + 1 : ℕ)) * ((1 - q)⁻¹) ^ (d + 1) := by
    unfold A
    rw [← Finset.mul_sum]
    gcongr
    refine (sum_le_tsum H).trans ?_
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    refine (Rd.tsum_prod_le_prod_tsum (fun _ n => q ^ n)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.tsum_geometric]
  rw [← trigSquareNorm_fourierBlock, trigSquareNorm_eq_vectorLp p s hp₀ _
    (fun u => (show Continuous (fourierBlock u (∑ v ∈ t, P v)) from by unfold fourierBlock; fun_prop).measurable),
    trigSquareNorm_eq_vectorLp p s hp₀ J hJ]
  change eLpNorm L (ENNReal.ofReal p) volume ≤ trigSharpSynthesisConstant d p m s * eLpNorm B _ _
  calc
    _ ≤ eLpNorm (∑ h ∈ H, fun x => A h * SQ (F h) x) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_eNorm hmeas.aestronglyMeasurable (fun x => by simpa only [eNorm_eq_self, Finset.sum_apply] using hsum x)
    _ ≤ ∑ h ∈ H, eLpNorm (fun x => A h * SQ (F h) x) (ENNReal.ofReal p) volume := eLpNorm_sum_le hp₁
    _ ≤ ∑ h ∈ H, A h * (C * eLpNorm B (ENNReal.ofReal p) volume) := by
      apply Finset.sum_le_sum
      intro h _
      rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp₀)]
      exact mul_le_mul_right (hFin h) _
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' hgeom le_rfl) le_rfl

end SparseGridCertificate
