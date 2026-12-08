import SparseGridCertificate.FourierSummableMultiplier
import SparseGridCertificate.HaarAnalysisFractionalDomain

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1000000

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- The tensor product of the one-dimensional Bessel comparison operators. -/
def torusMixedBesselComparison {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (r : ℝ) : H d p →L[ℂ] H d p :=
  (List.finRange (d + 1)).foldr
    (fun i A => (torusAxisOperator hp i (besselComparisonMultiplier r p)).comp A)
    (ContinuousLinearMap.id ℂ _)

/-- Exact Fourier character action of the tensor Bessel comparison. -/
theorem torusMixedBesselComparison_character {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (r : ℝ) (n : Fin (d + 1) → ℤ) :
    torusMixedBesselComparison hp r (mFourierLp p n) =
      (∏ i, (1 + besselCorrection r (n i))) • mFourierLp p n := by
  let M (axes : List (Fin (d + 1))) : H d p →L[ℂ] H d p :=
    axes.foldr (fun i A => (torusAxisOperator hp i (besselComparisonMultiplier r p)).comp A)
      (ContinuousLinearMap.id ℂ _)
  have he (axes : List (Fin (d + 1))) :
      M axes (mFourierLp p n) = (axes.map (fun i => 1 + besselCorrection r (n i))).prod • mFourierLp p n := by
    induction axes with
    | nil => simp [M]
    | cons i axes ih =>
      change torusAxisOperator hp i (besselComparisonMultiplier r p) (M axes (mFourierLp p n)) = _
      rw [ih, map_smul, torusAxisOperator_character hp i (besselComparisonMultiplier r p) n
        (1 + besselCorrection r (n i)) (besselComparisonMultiplier_character r p (n i)),
        smul_smul, List.map_cons, List.prod_cons, mul_comm]
  change M (List.finRange (d + 1)) (mFourierLp p n) = _
  rw [he, ← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

/-- Tensor Bessel comparison multiplies every Fourier coefficient by the
product of the one-dimensional ratios. -/
theorem mFourierCoeff_torusMixedBesselComparison {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (r : ℝ) (f : H d p) (n : Fin (d + 1) → ℤ) :
    mFourierCoeff (torusMixedBesselComparison hp r f) n =
      (∏ i, (1 + besselCorrection r (n i))) * mFourierCoeff f n := by
  let T := (Torus.coeffCLM p n).comp (torusMixedBesselComparison hp r)
  let S := (∏ i, (1 + besselCorrection r (n i))) • Torus.coeffCLM p n
  have hTS : T = S := by
    apply Torus.ext_mFourierLp hp
    intro m
    change Torus.coeffCLM p n (torusMixedBesselComparison hp r (mFourierLp p m)) =
      (∏ i, (1 + besselCorrection r (n i))) * Torus.coeffCLM p n (mFourierLp p m)
    rw [torusMixedBesselComparison_character, map_smul, Torus.coeffCLM_apply,
      Torus.mFourierCoeff_mFourierLp]
    by_cases h : m = n
    · subst m; simp
    · simp [h]
  have H := congrArg (fun F => F f) hTS
  change mFourierCoeff (torusMixedBesselComparison hp r f) n =
    (∏ i, (1 + besselCorrection r (n i))) * mFourierCoeff f n at H
  exact H

/-- The standard nonhomogeneous product Bessel symbol. -/
def mixedBesselMultiplier {d : ℕ} (r : ℝ) (n : Fin d → ℤ) : ℝ :=
  ∏ i, (1 + (n i : ℝ) ^ 2) ^ (r / 2)

/-- Graph of the standard periodic mixed Bessel derivative. -/
def IsMixedBesselDerivative {d : ℕ} {p : ℝ≥0∞} (r : ℝ)
    (f g : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))) : Prop :=
  ∀ n : Fin d → ℤ, mFourierCoeff g n = (mixedBesselMultiplier r n : ℂ) * mFourierCoeff f n

/-- Applying the bounded Bessel comparison converts a max-frequency mixed
derivative into the standard mixed Bessel derivative. -/
theorem IsMixedFractionalDerivative.toBessel {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {r : ℝ} {f g : H d p} (h : IsMixedFractionalDerivative r f g) :
    IsMixedBesselDerivative r f (torusMixedBesselComparison hp r g) := by
  intro n
  rw [mFourierCoeff_torusMixedBesselComparison, h n, ← mul_assoc]
  congr 1
  unfold mixedFractionalMultiplier mixedBesselMultiplier
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  convert besselCorrection_mul_maxWeight r (n i) using 1 <;> norm_cast

/-- Applying the reciprocal bounded comparison converts the Bessel graph
back to the max-frequency graph. -/
theorem IsMixedBesselDerivative.toFractional {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {r : ℝ} {f g : H d p} (h : IsMixedBesselDerivative r f g) :
    IsMixedFractionalDerivative r f (torusMixedBesselComparison hp (-r) g) := by
  intro n
  rw [mFourierCoeff_torusMixedBesselComparison, h n, ← mul_assoc]
  congr 1
  unfold mixedFractionalMultiplier mixedBesselMultiplier
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  convert besselCorrection_neg_mul_besselWeight r (n i) using 1 <;> norm_cast
/-- A Bessel derivative, when it exists, is unique. -/
theorem IsMixedBesselDerivative.unique {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r : ℝ} {f g h : H d p} (hg : IsMixedBesselDerivative r f g)
    (hh : IsMixedBesselDerivative r f h) : g = h := by
  apply Torus.eq_of_mFourierCoeff_eq
  intro n
  rw [hg n, hh n]

/-- The manuscript norm and the standard product Bessel derivative norm are
equivalent for every real smoothness and 1 < p < ∞. -/
theorem exists_mixedBesselGraph_equivalence {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧ ∀ (f g : H d (ENNReal.ofReal p)),
      IsMixedBesselDerivative r f g →
        mixedSobolevNorm p r f ≤ C * ‖g‖ₑ ∧ ‖g‖ₑ ≤ D * mixedSobolevNorm p r f := by
  obtain ⟨C, D, hC, hD, hgraph⟩ := exists_mixedFractionalGraph_equivalence (d := d) hp r
  let A := torusMixedBesselComparison (d := d) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top (-r)
  let B := torusMixedBesselComparison (d := d) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top r
  refine ⟨C * ‖A‖ₑ, ‖B‖ₑ * D, ENNReal.mul_ne_top hC (by finiteness),
    ENNReal.mul_ne_top (by finiteness) hD, ?_⟩
  intro f g hg
  have ha : IsMixedFractionalDerivative r f (A g) := hg.toFractional ENNReal.ofReal_ne_top
  have hb : IsMixedBesselDerivative r f (B (A g)) := ha.toBessel ENNReal.ofReal_ne_top
  have he : B (A g) = g := hb.unique hg
  have hh := hgraph f (A g) ha
  constructor
  · calc
      _ ≤ C * ‖A g‖ₑ := hh.1
      _ ≤ C * (‖A‖ₑ * ‖g‖ₑ) := mul_le_mul_right (A.le_opENorm g) C
      _ = _ := by rw [mul_assoc]
  · calc
      ‖g‖ₑ = ‖B (A g)‖ₑ := by rw [he]
      _ ≤ ‖B‖ₑ * ‖A g‖ₑ := B.le_opENorm _
      _ ≤ ‖B‖ₑ * (D * mixedSobolevNorm p r f) := mul_le_mul_right hh.2 _
      _ = _ := by rw [mul_assoc]

/-- The finite manuscript norm is precisely the domain of the standard
periodic product Bessel derivative, which is unique. -/
theorem mixedSobolevNorm_finite_iff_existsUnique_mixedBesselDerivative {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ) (f : H d (ENNReal.ofReal p)) :
    mixedSobolevNorm p r f < ∞ ↔ ∃! g : H d (ENNReal.ofReal p), IsMixedBesselDerivative r f g := by
  constructor
  · intro hf
    obtain ⟨g, hg, _⟩ := (mixedSobolevNorm_finite_iff_existsUnique_mixedFractionalDerivative hp r f).mp hf
    refine ⟨torusMixedBesselComparison ENNReal.ofReal_ne_top r g, hg.toBessel ENNReal.ofReal_ne_top, ?_⟩
    intro z hz
    exact hz.unique (hg.toBessel ENNReal.ofReal_ne_top)
  · rintro ⟨g, hg, _⟩
    have hfrac := hg.toFractional ENNReal.ofReal_ne_top
    apply (mixedSobolevNorm_finite_iff_existsUnique_mixedFractionalDerivative hp r f).mpr
    exact ⟨_, hfrac, fun z hz => IsMixedFractionalDerivative.unique hz hfrac⟩


end
end SparseGridCertificate
