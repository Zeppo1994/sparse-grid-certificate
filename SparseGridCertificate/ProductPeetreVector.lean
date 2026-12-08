import SparseGridCertificate.SamplingProductPeetre

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev PairTorus := CircleTorus × CircleTorus

private theorem rationalIntervalMax_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin 1)) :
    rationalIntervalMax (fun y => c * g y) x = c * rationalIntervalMax g x := by
  unfold rationalIntervalMax
  simp only [ENNReal.mul_iSup, lintegral_const_mul' c _ hc]
  congr 1
  funext a
  congr 1
  funext b
  by_cases hx : x ∈ lineInterval (a : ℝ) b
  · simp only [Set.indicator_of_mem hx]
    ring
  · simp only [Set.indicator_of_notMem hx, mul_zero]

theorem torusCoordinateMax_const_mul {Z : Type*} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (g : CircleTorus × Z → ℝ≥0∞) (x : CircleTorus × Z) :
    torusCoordinateMax (fun y => c * g y) x = c * torusCoordinateMax g x :=
  rationalIntervalMax_const_mul hc _ _

theorem torusSecondCoordinateMax_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞)
    (g : PairTorus → ℝ≥0∞) :
    torusSecondCoordinateMax (fun y => c * g y) = fun x => c * torusSecondCoordinateMax g x := by
  funext x
  exact torusCoordinateMax_const_mul hc (g ∘ Prod.swap) x.swap

/-- The two iterated maximal functions applied after taking a positive power. -/
noncomputable def productMaximalPower (σ : ℝ) (g : PairTorus → ℝ≥0∞) (x : PairTorus) : ℝ≥0∞ :=
  torusCoordinateMax (torusSecondCoordinateMax (fun y => g y ^ σ)) x ^ σ⁻¹

theorem measurable_productMaximalPower (σ : ℝ) {g : PairTorus → ℝ≥0∞} (hg : Measurable g) :
    Measurable (productMaximalPower σ g) :=
  (measurable_torusCoordinateMax (measurable_torusSecondCoordinateMax (hg.pow_const _))).pow_const _

theorem productMaximalPower_const_mul {σ : ℝ} (hσ : 0 < σ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (g : PairTorus → ℝ≥0∞) (x : PairTorus) :
    productMaximalPower σ (fun y => c * g y) x = c * productMaximalPower σ g x := by
  have hct := ENNReal.rpow_ne_top_of_nonneg hσ.le hc
  unfold productMaximalPower
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, torusSecondCoordinateMax_const_mul hct,
    torusCoordinateMax_const_mul hct, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hσ.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one]

/-- Pointwise Peetre control from the maximal majorant. -/
theorem productPeetre_le_productMaximalPower (k : Fin 2 → ℕ) (a σ : ℝ) (M : ℕ)
    (hs : 1 < a * σ) (hσ : 1 < σ) (hM : a * σ ≤ M) (g : PairTorus → ℂ) (hg : HasProductBands k g)
    (x : PairTorus) :
    productPeetre k a g x ≤ (periodicPeetreConst (Fin 1) M (a * σ) σ ^ 2) ^ σ⁻¹ *
      productMaximalPower σ (fun y => ‖g y‖ₑ) x := by
  have hσ' := zero_lt_one.trans hσ
  have h := ENNReal.rpow_le_rpow (productPeetre_rpow_le k a σ M hs hσ hM g hg x)
    (inv_nonneg.mpr hσ'.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hσ'.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hσ'.le)] at h
  exact h

private theorem realPower_sequence (σ : ℝ) (hσ : 0 < σ) {p q : ℝ≥0∞}
    (g : ℕ → PairTorus → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
    eLpNorm (fun x => ENNReal.lqNorm q (fun j => g j x ^ σ)) p μ =
      eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => g j x)) (p * ENNReal.ofReal σ) μ ^ σ :=
  eLpNorm_lqNorm_rpow g (fun j => (hg j).aemeasurable) p q hσ

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem productMaximalPower_sequence_nat {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {σ : ℝ} (hσ : 0 < σ)
    (g : ℕ → PairTorus → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => productMaximalPower σ (g j) x))
        (p * ENNReal.ofReal σ) μ ≤
      ((2 * Torus.periodicFSConst (Fin 1) p q) ^ (2 : ℕ)) ^ σ⁻¹ *
        eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => g j x))
          (p * ENNReal.ofReal σ) μ := by
  let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
  let C := (2 * Torus.periodicFSConst (Fin 1) p q) ^ (2 : ℕ)
  let G (j : ℕ) (x : PairTorus) := g j x ^ σ
  let V (j : ℕ) (x : PairTorus) := productMaximalPower σ (g j) x
  have hG (j : ℕ) : Measurable (G j) := (hg j).pow_const _
  have hV (j : ℕ) : Measurable (V j) := measurable_productMaximalPower σ (hg j)
  have he (j : ℕ) (x : PairTorus) : V j x ^ σ = torusCoordinateMax (torusSecondCoordinateMax (G j)) x := by
    change (_ ^ σ⁻¹) ^ σ = _
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hσ.ne', ENNReal.rpow_one]
  have h := torusTwoCoordinateMax_sequence_bound hp1 hp hq1 G hG
  have h₁ := realPower_sequence (p := p) (q := q) σ hσ V hV
  simp_rw [he] at h₁
  have h₂ := realPower_sequence (p := p) (q := q) σ hσ g hg
  change eLpNorm (fun x => q.lqNorm (fun j => torusCoordinateMax (torusSecondCoordinateMax (G j)) x)) p μ ≤
    C * eLpNorm (fun x => q.lqNorm (fun j => G j x)) p μ at h
  change eLpNorm (fun x => q.lqNorm (fun j => G j x)) p μ = _ at h₂
  rw [h₁, h₂] at h
  have hh := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hσ.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hσ.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one] at hh
  exact hh

end SparseGridCertificate
