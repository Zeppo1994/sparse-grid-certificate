import SparseGridCertificate.TensorDirectionalMaximal
import SparseGridCertificate.DyadicStrongMaximal
import Mathlib.Basic.Denumerable

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

theorem torusAxisMax_const_mul {d : ℕ} (i : Fin (d + 1)) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (g : X d → ℝ≥0∞) : torusAxisMax i (fun x => c * g x) = fun x => c * torusAxisMax i g x := by
  funext x
  exact torusCoordinateMax_const_mul hc (g ∘ (torusAxisCoordinates i).symm) (torusAxisCoordinates i x)

theorem torusAxisMax_le_const {d : ℕ} (i : Fin (d + 1)) (g : X d → ℝ≥0∞)
    {B : ℝ≥0∞} (hB : ∀ x, g x ≤ B) (x : X d) : torusAxisMax i g x ≤ B :=
  torusCoordinateMax_le_const _ _ (fun y => hB ((torusAxisCoordinates i).symm y))

theorem torusAxesMax_le_const {d : ℕ} (is : List (Fin (d + 1))) (g : X d → ℝ≥0∞)
    {B : ℝ≥0∞} (hB : ∀ x, g x ≤ B) (x : X d) : torusAxesMax is g x ≤ B := by
  induction is generalizing x with
  | nil => exact hB x
  | cons i is ih => exact torusAxisMax_le_const i _ ih x

theorem torusAxesMax_const_mul {d : ℕ} (is : List (Fin (d + 1))) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (g : X d → ℝ≥0∞) : torusAxesMax is (fun x => c * g x) = fun x => c * torusAxesMax is g x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change torusAxisMax i (torusAxesMax is (fun x => c * g x)) = _
    rw [ih, torusAxisMax_const_mul i hc]
    rfl

/-- The iterated directional maximal function with a positive power inside. -/
noncomputable def torusAxesMaxPower {d : ℕ} (is : List (Fin (d + 1))) (σ : ℝ)
    (g : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ := torusAxesMax is (fun y => g y ^ σ) x ^ σ⁻¹

theorem measurable_torusAxesMaxPower {d : ℕ} (is : List (Fin (d + 1))) (σ : ℝ)
    {g : X d → ℝ≥0∞} (hg : Measurable g) : Measurable (torusAxesMaxPower is σ g) :=
  (measurable_torusAxesMax is (hg.pow_const _)).pow_const _

theorem torusAxesMaxPower_const_mul {d : ℕ} (is : List (Fin (d + 1))) {σ : ℝ} (hσ : 0 < σ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (g : X d → ℝ≥0∞) (x : X d) :
    torusAxesMaxPower is σ (fun y => c * g y) x = c * torusAxesMaxPower is σ g x := by
  unfold torusAxesMaxPower
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, torusAxesMax_const_mul is
    (ENNReal.rpow_ne_top_of_nonneg hσ.le hc), ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hσ.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one]

/-- Vector estimates for the powered strong maximal operator in any number
of coordinates, applied with the same arbitrary list of directions. -/
theorem torusAxesMaxPower_sequence_bound {d : ℕ} (is : List (Fin (d + 1)))
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {σ : ℝ} (hσ : 0 < σ)
    (g : ℕ → X d → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => torusAxesMaxPower is σ (g j) x))
        (p * ENNReal.ofReal σ) volume ≤
      ((2 * Torus.periodicFSConst (Fin 1) p q) ^ is.length) ^ σ⁻¹ *
        eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => g j x))
          (p * ENNReal.ofReal σ) volume := by
  let μ : Measure (X d) := volume
  let G (j : ℕ) (x : X d) := g j x ^ σ
  let V (j : ℕ) := torusAxesMaxPower is σ (g j)
  have hG (j : ℕ) : Measurable (G j) := (hg j).pow_const _
  have hV (j : ℕ) : Measurable (V j) := measurable_torusAxesMaxPower is σ (hg j)
  have he (j : ℕ) (x : X d) : V j x ^ σ = torusAxesMax is (G j) x := by
    change (_ ^ σ⁻¹) ^ σ = _
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hσ.ne', ENNReal.rpow_one]
  have h := torusAxesMax_sequence_bound is hp1 hp hq1 G hG
  have h₁ := eLpNorm_lqNorm_rpow (μ := μ) V (fun j => (hV j).aemeasurable) p q hσ
  simp_rw [he] at h₁
  have h₂ := eLpNorm_lqNorm_rpow (μ := μ) g (fun j => (hg j).aemeasurable) p q hσ
  change eLpNorm (fun x => q.lqNorm (fun j => G j x)) p μ = _ at h₂
  rw [h₁, h₂] at h
  have hh := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hσ.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hσ.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one] at hh
  exact hh

/-- The vector estimate with any countably infinite frequency index. -/
theorem torusAxesMaxPower_countable_sequence_bound {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [Infinite I] {d : ℕ}
    (is : List (Fin (d + 1))) {p q : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q)
    {σ : ℝ} (hσ : 0 < σ) (g : I → X d → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => torusAxesMaxPower is σ (g j) x))
        (p * ENNReal.ofReal σ) volume ≤
      ((2 * Torus.periodicFSConst (Fin 1) p q) ^ is.length) ^ σ⁻¹ *
        eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => g j x))
          (p * ENNReal.ofReal σ) volume := by
  obtain ⟨de⟩ := nonempty_denumerable I
  letI : Denumerable I := de
  let e := (Denumerable.eqv I).symm
  have h := torusAxesMaxPower_sequence_bound is hp1 hp hq1 hσ (fun j => g (e j)) (fun j => hg (e j))
  simp_rw [show ∀ x : X d, ENNReal.lqNorm (q * ENNReal.ofReal σ)
      (fun j => torusAxesMaxPower is σ (g (e j)) x) =
        ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => torusAxesMaxPower is σ (g j) x) from
        fun x => ENNReal.lqNorm_comp_equiv e (fun j => torusAxesMaxPower is σ (g j) x),
    show ∀ x : X d, ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => g (e j) x) =
        ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => g j x) from
        fun x => ENNReal.lqNorm_comp_equiv e (fun j => g j x)] at h
  exact h

end SparseGridCertificate
