import SparseGridCertificate.PeriodicPeetreDifference
import SparseGridCertificate.PeriodicMaximal

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

variable {d : Type*} [Fintype d]

/-- Joint evaluation is measurable in the base point of this spatial
supremum. The upper envelope of continuous weighted translates is lower
semicontinuous. -/
theorem measurable_periodicPeetre (j : ℕ) (a : ℝ)
    (g : EuclideanSpace ℝ d → ℂ) : Measurable (periodicPeetre j a g) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro y
  have hw : Continuous (fun x : EuclideanSpace ℝ d => (1 + (2 : ℝ≥0∞) ^ j * ‖x - y‖ₑ)) :=
    continuous_const.add ((ENNReal.continuous_const_mul
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).comp ((continuous_id.sub continuous_const).enorm))
  exact ((ENNReal.continuous_const_mul eNorm_ne_top).comp
    (continuous_inv.comp (ENNReal.continuous_rpow_const.comp hw))).lowerSemicontinuous

private theorem periodicPeetre_rpow (j : ℕ) {a σ : ℝ} (hσ : 0 < σ)
    (g : EuclideanSpace ℝ d → ℂ) (x : EuclideanSpace ℝ d) :
    periodicPeetre j a g x ^ σ =
      ⨆ y, ‖g y‖ₑ ^ σ * ((1 + 2 ^ j * ‖x - y‖ₑ : ℝ≥0∞) ^ (a * σ))⁻¹ := by
  unfold periodicPeetre
  rw [ENNReal.iSup_rpow_of_pos hσ]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.inv_rpow, ← ENNReal.rpow_mul]

/-- The periodic vector-valued Peetre estimate for dyadic Fourier polynomials.
In one dimension the admissible strict power is `a*σ > 1`. -/
theorem periodicPolynomial_vectorPeetre_le {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {a σ : ℝ}
    (hσ : 1 < σ) (hs : (Fintype.card d : ℝ) < a * σ) (M : ℕ) (hM : a * σ ≤ M)
    (S : ℕ → Finset (d → ℤ)) (c : ℕ → (d → ℤ) → ℂ)
    (hS : ∀ j m, m ∈ S j → ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (j + 1)) :
    let G (j : ℕ) (t : UnitAddTorus d) := ∑ m ∈ S j, c j m * UnitAddTorus.mFourier m t
    let P (j : ℕ) (x : EuclideanSpace ℝ d) :=
      periodicPeetre j a (fun y => G j (Torus.quotientProj y)) x
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => P j x))
        (p * ENNReal.ofReal σ) (volume.restrict (Torus.periodBox 0)) ≤
      (periodicPeetreConst d M (a * σ) σ * Torus.periodicFSConst d p q) ^ (1 / σ) *
        eLpNorm (fun t => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => ‖G j t‖ₑ))
          (p * ENNReal.ofReal σ) volume := by
  let G (j : ℕ) (t : UnitAddTorus d) := ∑ m ∈ S j, c j m * UnitAddTorus.mFourier m t
  let P (j : ℕ) (x : EuclideanSpace ℝ d) := periodicPeetre j a (fun y => G j (Torus.quotientProj y)) x
  have hG (j : ℕ) : Continuous (G j) :=
    continuous_finsetSum _ (fun m _ => continuous_const.mul (UnitAddTorus.mFourier m).continuous)
  refine periodic_powered_sequence_bound hp1 hp hq1 (zero_lt_one.trans hσ)
    (fun j t => ‖G j t‖ₑ) (fun j => (hG j).enorm.measurable.aemeasurable) P
    (fun j => (measurable_periodicPeetre j a _).aemeasurable) _ ?_
  intro x j
  change periodicPeetre j a (fun y => G j (Torus.quotientProj y)) x ^ σ ≤ _
  rw [periodicPeetre_rpow j (zero_lt_one.trans hσ)]
  exact iSup_le (fun y => periodicPolynomial_peetre_le j M hs hσ hM (S j) (c j) (hS j) x y)

end SparseGridCertificate
