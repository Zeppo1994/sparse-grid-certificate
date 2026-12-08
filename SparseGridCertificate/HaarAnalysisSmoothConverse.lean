import SparseGridCertificate.HaarAnalysisSmoothPartition
import SparseGridCertificate.HaarAnalysisFractionalGraph
import SparseGridCertificate.TrigSynthesisInfiniteShift

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 200000

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev I (d : ℕ) := Fin (d + 1) → ℕ
private abbrev A (d : ℕ) := Fin (d + 1) → Fin 2

/-- The guarded source shift contracts the weighted sequence square norm. -/
def smoothShiftContraction (d : ℕ) : Prop :=
  ∀ (h : I d) (v : I d → ℝ≥0∞),
    ENNReal.lqNorm 2 (fun u => if trigSynthesisShiftValid u h then v (trigSynthesisSource u h) else 0) ≤
      ENNReal.lqNorm 2 v

/-- Sharp mixed Fourier squares are controlled by the smooth tensor square,
given the elementary injective-shift contraction. -/
theorem exists_mixedSobolevNorm_le_torusMixedSmoothSquare_of_shift {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ) (hshift : smoothShiftContraction d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d))),
      mixedSobolevNorm p r f ≤ C *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : I d => Rd.mixedWeight r j *
          ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f x‖ₑ)) (ENNReal.ofReal p) volume := by
  obtain ⟨m, hm, hpm⟩ := trig_exists_even_exponent (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  letI : Infinite (I d) := Infinite.of_injective (fun n : ℕ => fun _ : Fin (d + 1) => n)
    (fun _ _ h => congrFun h 0)
  let C₀ := (2 * axisIntervalVectorConstant p m) ^ (d + 1)
  let W (j : I d) : ℝ := (2 : ℝ) ^ (r * (∑ i, j i : ℕ))
  let D (a : A d) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (r * (d + 1 : ℕ)) *
    ((2 : ℝ≥0∞) ^ (-r)) ^ (∑ i, smoothBinaryShift a i)
  let C := (∑ a : A d, D a) * C₀
  have hC₀ : C₀ ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) (axisIntervalVectorConstant_ne_top p m))
  have hD (a : A d) : D a ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num))
    (ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)))
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr (fun a ha => hD a)) hC₀
  refine ⟨C, hC, ?_⟩
  intro f
  let S (a : A d) (k : I d) : Finset (Fin (d + 1) → ℤ) :=
    if trigSynthesisShiftValid k (smoothBinaryShift a) then
      smoothFrequencySupport (trigSynthesisSource k (smoothBinaryShift a)) else ∅
  let c (a : A d) (k : I d) (n : Fin (d + 1) → ℤ) : ℂ :=
    (W (trigSynthesisSource k (smoothBinaryShift a)) : ℂ) *
      ((∏ i, circleSmoothSymbol (trigSynthesisSource k (smoothBinaryShift a) i) (n i)) * mFourierCoeff f n)
  let G (a : A d) (k : I d) : X d → ℂ := torusFinitePolynomial (S a k) (c a k)
  let F (a : A d) (k : I d) : X d → ℂ :=
    torusFinitePolynomial ((S a k).filter (fun n => n ∈ frequencyBox k)) (c a k)
  let SQ (u : I d → X d → ℂ) (x : X d) := ENNReal.lqNorm 2 (fun k => ‖u k x‖ₑ)
  let B (x : X d) := ENNReal.lqNorm 2 (fun j : I d => Rd.mixedWeight r j *
    ‖torusMixedSmoothPolynomial j f x‖ₑ)
  have hW (j : I d) : ‖(W j : ℂ)‖ₑ = Rd.mixedWeight r j := by
    rw [trig_mixedWeight_eq_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by dsimp [W]; positivity)]
  have hG (a : A d) (k : I d) (x : X d) : ‖G a k x‖ₑ =
      if trigSynthesisShiftValid k (smoothBinaryShift a) then
        Rd.mixedWeight r (trigSynthesisSource k (smoothBinaryShift a)) *
          ‖torusMixedSmoothPolynomial (trigSynthesisSource k (smoothBinaryShift a)) f x‖ₑ else 0 := by
    by_cases hk : trigSynthesisShiftValid k (smoothBinaryShift a)
    · simp only [G, S, ite_eq_left hk, c, torusMixedSmoothPolynomial, torusFinitePolynomial_mul_coeff,
        eNorm_mul, hW]
    · simp [G, S, hk, torusFinitePolynomial]
  have hFin (a : A d) : eLpNorm (SQ (F a)) (ENNReal.ofReal p) volume ≤
      C₀ * eLpNorm B (ENNReal.ofReal p) volume := by
    have hb := torusSharpBands_vector_le p hp m hm hpm (fun k : I d => k) (S a) (c a)
    refine hb.trans (mul_le_mul_right ?_ _)
    apply eLpNorm_mono_eNorm (measurable_lqNorm_comp
      (fun k : I d => (continuous_torusFinitePolynomial (S a k) (c a k)).measurable.eNorm) 2).aestronglyMeasurable
    intro x
    simp only [eNorm_eq_self]
    change SQ (G a) x ≤ B x
    simp only [SQ, B, hG]
    exact hshift (smoothBinaryShift a) (fun j : I d => Rd.mixedWeight r j *
      ‖torusMixedSmoothPolynomial j f x‖ₑ)
  have hpoint (k : I d) (x : X d) :
      Rd.mixedWeight r k * ‖fourierBlock k f x‖ₑ ≤
        ∑ a : A d, D a * ‖F a k x‖ₑ := by
    rw [fourierBlock_eq_sum_adjacentSmooth ENNReal.ofReal_ne_top k f]
    simp only [Finset.sum_apply, ite_apply, Pi.zero_apply]
    refine (mul_le_mul_right (eNorm_sum_le _ _) _).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hk : trigSynthesisShiftValid k (smoothBinaryShift a)
    · rw [ite_eq_left hk, trigSynthesisShift_weight r k (smoothBinaryShift a) hk]
      simp only [F, S, ite_eq_left hk, c, torusMixedSmoothPolynomial,
        fourierBlock_torusFinitePolynomial, torusFinitePolynomial_mul_coeff, eNorm_mul, hW,
        D, mul_assoc]
    · simp [F, S, hk, torusFinitePolynomial]
  let L (x : X d) := ENNReal.lqNorm 2 (fun k : I d => Rd.mixedWeight r k * ‖fourierBlock k f x‖ₑ)
  have hL : Measurable L := measurable_lqNorm_comp (fun k =>
    (continuous_fourierBlock k f).measurable.eNorm.const_mul _) 2
  have hsum (x : X d) : L x ≤ ∑ a : A d, D a * SQ (F a) x := by
    calc
      _ ≤ ENNReal.lqNorm 2 (fun k => ∑ a : A d, D a * ‖F a k x‖ₑ) :=
        ENNReal.lqNorm_mono (fun k => hpoint k x)
      _ ≤ ∑ a : A d, ENNReal.lqNorm 2 (fun k => D a * ‖F a k x‖ₑ) :=
        ENNReal.lqNorm_sum_le (by norm_num) _ _
      _ = _ := Finset.sum_congr rfl (fun a _ => ENNReal.lqNorm_const_mul _ _)
  have hB : B =ᵐ[volume] (fun x => ENNReal.lqNorm 2 (fun j : I d => Rd.mixedWeight r j *
      ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f x‖ₑ)) := by
    filter_upwards [ae_all_iff.2 (fun j : I d => torusMixedSmoothBlock_ae_polynomial ENNReal.ofReal_ne_top j f)] with x hx
    exact congrArg (ENNReal.lqNorm 2) (funext fun j => by rw [← hx j])
  rw [← trigSquareNorm_fourierBlock, trigSquareNorm_eq_vectorLp p r (zero_lt_one.trans hp) _
    (fun k => (continuous_fourierBlock k f).measurable)]
  change eLpNorm L _ _ ≤ C * _
  rw [← eLpNorm_congr_ae hB]
  calc
    _ ≤ eLpNorm (∑ a : A d, fun x => D a * SQ (F a) x) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_eNorm hL.aestronglyMeasurable (fun x => by simpa only [eNorm_eq_self, Finset.sum_apply] using hsum x)
    _ ≤ ∑ a : A d, eLpNorm (fun x => D a * SQ (F a) x) (ENNReal.ofReal p) volume := eLpNorm_sum_le Fact.out
    _ ≤ ∑ a : A d, D a * (C₀ * eLpNorm B (ENNReal.ofReal p) volume) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp))]
      exact mul_le_mul_right (hFin a) _
    _ = _ := by rw [← Finset.sum_mul]; simp [C, mul_assoc]

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

/-- The manuscript sharp mixed Fourier norm is bounded by the standard
periodic tensor smooth square function in all positive dimensions. -/
theorem exists_mixedSobolevNorm_le_torusMixedSmoothSquare {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : Lp ℂ (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      mixedSobolevNorm p r f ≤ C *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
          ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f x‖ₑ)) (ENNReal.ofReal p) volume := by
  apply exists_mixedSobolevNorm_le_torusMixedSmoothSquare_of_shift hp r
  intro h v
  exact lqNorm_trigSynthesisShift_infinite_le h v

end SparseGridCertificate
