import SparseGridCertificate.HaarAnalysisZeroAllDimensions
import SparseGridCertificate.FourierParseval
import FunctionSpaces.Torus.Sobolev

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

/-- The multivariate sharp frequency level of a Fourier mode. -/
def mixedFrequencyLevel {d : ℕ} (n : Fin d → ℤ) : Fin d → ℕ := fun i => frequencyLevel (n i)

/-- The exact mixed dyadic Hilbert norm expressed directly in Fourier
coefficients, suitable for comparison with fractional multipliers. -/
def mixedDyadicFourierHilbertNorm {d : ℕ} (r : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℝ≥0∞ :=
  (∑' n : Fin d → ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * r *
    (∑ i, mixedFrequencyLevel n i : ℕ)) * ‖mFourierCoeff f n‖ ^ 2)) ^ (2⁻¹ : ℝ)

/-- The exact sharp mixed norm at p=2 is the Hilbert Fourier-coefficient
norm with the corresponding dyadic spectral weight. -/
theorem mixedSobolevNorm_two_eq_mixedDyadicFourierHilbertNorm {d : ℕ} (r : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    mixedSobolevNorm 2 r f = mixedDyadicFourierHilbertNorm r f := by
  let A (k : Fin d → ℕ) : ℝ := (2 : ℝ) ^ (2 * r * (∑ i, k i : ℕ))
  let W (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :=
    ENNReal.ofReal (A k * ‖fourierBlock k f x‖ ^ 2)
  have hW (k : Fin d → ℕ) : Measurable (W k) := by
    have hc : Continuous (fourierBlock k f) := continuous_fourierBlock k f
    exact (continuous_const.mul (hc.norm.pow 2)).measurable.ennreal_ofReal
  have hI (k : Fin d → ℕ) : (∫⁻ x, W k x) = ∑ n ∈ frequencyBox k,
      ENNReal.ofReal (A k * ‖mFourierCoeff f n‖ ^ 2) := by
    have hA : 0 ≤ A k := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    simp_rw [W, ENNReal.ofReal_mul hA]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have H := torus_finset_parseval (frequencyBox k) (fun n => mFourierCoeff f n)
    change (∫⁻ x, ENNReal.ofReal (‖fourierBlock k f x‖ ^ 2)) = _ at H
    rw [H, Finset.mul_sum]
  have hlevel (k : Fin d → ℕ) (n : Fin d → ℤ) (hn : n ∈ frequencyBox k) : mixedFrequencyLevel n = k := by
    funext i
    exact frequencyLevel_eq_of_mem_frequencyBand ((mem_frequencyBand (k i) (n i)).mpr ((mem_frequencyBox k n).mp hn i))
  unfold mixedSobolevNorm mixedDyadicFourierHilbertNorm
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.rpow_one]
  change (∫⁻ x, ∑' k, W k x) ^ (2⁻¹ : ℝ) = _
  rw [lintegral_tsum (fun k => (hW k).aemeasurable)]
  simp_rw [hI]
  congr 1
  calc
    _ = ∑' k : Fin d → ℕ, ∑ n ∈ frequencyBox k,
        ENNReal.ofReal (A (mixedFrequencyLevel n) * ‖mFourierCoeff f n‖ ^ 2) := by
      apply tsum_congr
      intro k
      apply Finset.sum_congr rfl
      intro n hn
      rw [hlevel k n hn]
    _ = _ := tsum_frequencyBox _

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
noncomputable section

/-- The classical product fractional multiplier squared: the periodic
multiplier is ∏ᵢ max(1, |nᵢ|)^r. -/
def mixedFractionalPowerWeight {d : ℕ} (r : ℝ) (n : Fin d → ℤ) : ℝ :=
  ∏ i, ((max 1 (n i).natAbs : ℕ) : ℝ) ^ (2 * r)

/-- The exact L² norm of the mixed fractional derivative, defined on all
L² inputs as an extended Fourier graph norm. -/
def mixedFractionalHilbertNorm {d : ℕ} (r : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℝ≥0∞ :=
  (∑' n : Fin d → ℤ, ENNReal.ofReal (mixedFractionalPowerWeight r n * ‖mFourierCoeff f n‖ ^ 2)) ^ (2⁻¹ : ℝ)

private theorem mixedFrequencyBase_bounds_of_mem (k : ℕ) (n : ℤ) (hn : n ∈ frequencyBand k) :
    ((max 1 n.natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ k ∧
      (2 : ℝ) ^ k ≤ 2 * ((max 1 n.natAbs : ℕ) : ℝ) := by
  have h := (mem_frequencyBand k n).mp hn
  have hlo : max 1 n.natAbs ≤ 2 ^ k := max_le ((by exact one_le_pow₀ (by norm_num) : 1 ≤ (2 : ℕ) ^ k)) (Nat.le_of_lt h.2)
  have hhi : 2 ^ k ≤ 2 * max 1 n.natAbs := by
    cases k with
    | zero => have h := le_max_left 1 n.natAbs; simp only [pow_zero]; omega
    | succ k =>
      rw [pow_succ (2 : ℕ), Nat.mul_div_cancel _ (by decide : 0 < 2)] at h
      rw [pow_succ]
      have hh : 2 ^ k ≤ max 1 n.natAbs := h.1.trans (le_max_right _ _)
      nlinarith
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private theorem mixedFrequencyBase_bounds (n : ℤ) :
    ((max 1 n.natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ frequencyLevel n ∧
      (2 : ℝ) ^ frequencyLevel n ≤ 2 * ((max 1 n.natAbs : ℕ) : ℝ) :=
  mixedFrequencyBase_bounds_of_mem _ _ (mem_frequencyBand_frequencyLevel n)

private theorem mixedDyadicWeight_eq_prod {d : ℕ} (r : ℝ) (n : Fin d → ℤ) :
    (2 : ℝ) ^ (2 * r * (∑ i, mixedFrequencyLevel n i : ℕ)) =
      ∏ i, ((2 : ℝ) ^ mixedFrequencyLevel n i) ^ (2 * r) := by
  have hsum : (2 * r * (∑ i, mixedFrequencyLevel n i : ℕ) : ℝ) =
      ∑ i, (2 * r * (mixedFrequencyLevel n i : ℝ)) := by push_cast; rw [Finset.mul_sum]
  rw [hsum, Real.rpow_sum_of_pos (by norm_num)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- Sharp dyadic weights and classical product fractional weights are
uniformly equivalent on every Fourier mode. -/
theorem mixedFractionalPowerWeight_le_dyadic {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (n : Fin d → ℤ) :
    mixedFractionalPowerWeight r n ≤ (2 : ℝ) ^ (2 * r * (∑ i, mixedFrequencyLevel n i : ℕ)) := by
  rw [mixedDyadicWeight_eq_prod]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact Real.rpow_nonneg (by positivity) _
  · intro i hi
    exact Real.rpow_le_rpow (by positivity) (mixedFrequencyBase_bounds (n i)).1 (by positivity)

theorem mixedDyadicWeight_le_fractional {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (n : Fin d → ℤ) :
    (2 : ℝ) ^ (2 * r * (∑ i, mixedFrequencyLevel n i : ℕ)) ≤
      ((2 : ℝ) ^ (2 * r)) ^ d * mixedFractionalPowerWeight r n := by
  rw [mixedDyadicWeight_eq_prod]
  calc
    _ ≤ ∏ i, (((2 : ℝ) * ((max 1 (n i).natAbs : ℕ) : ℝ))) ^ (2 * r) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Real.rpow_nonneg (by positivity) _
      · intro i hi
        exact Real.rpow_le_rpow (by positivity) (mixedFrequencyBase_bounds (n i)).2 (by positivity)
    _ = ∏ i, (2 : ℝ) ^ (2 * r) * (((max 1 (n i).natAbs : ℕ) : ℝ) ^ (2 * r)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact Real.mul_rpow (by norm_num) (by positivity)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
noncomputable section

/-- In L², the genuine mixed fractional Fourier multiplier norm is bounded
by the manuscript's sharp mixed norm. -/
theorem mixedFractionalHilbertNorm_le_mixedSobolevNorm {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    mixedFractionalHilbertNorm r f ≤ mixedSobolevNorm 2 r f := by
  rw [mixedSobolevNorm_two_eq_mixedDyadicFourierHilbertNorm]
  unfold mixedFractionalHilbertNorm mixedDyadicFourierHilbertNorm
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply tsum_le_tsum
  intro n
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (mixedFractionalPowerWeight_le_dyadic hr n) (sq_nonneg _)

/-- The converse mixed fractional L² bound, with an explicit finite
constant depending only on smoothness and dimension. -/
theorem mixedSobolevNorm_two_le_mixedFractionalHilbertNorm {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    mixedSobolevNorm 2 r f ≤
      (ENNReal.ofReal (((2 : ℝ) ^ (2 * r)) ^ d)) ^ (2⁻¹ : ℝ) * mixedFractionalHilbertNorm r f := by
  rw [mixedSobolevNorm_two_eq_mixedDyadicFourierHilbertNorm]
  unfold mixedFractionalHilbertNorm mixedDyadicFourierHilbertNorm
  let C : ℝ := ((2 : ℝ) ^ (2 * r)) ^ d
  have hC : 0 ≤ C := by positivity
  have H : (∑' n : Fin d → ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * r *
      (∑ i, mixedFrequencyLevel n i : ℕ)) * ‖mFourierCoeff f n‖ ^ 2)) ≤
      ENNReal.ofReal C * ∑' n : Fin d → ℤ,
        ENNReal.ofReal (mixedFractionalPowerWeight r n * ‖mFourierCoeff f n‖ ^ 2) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro n
    dsimp only
    rw [← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    have hw := mixedDyadicWeight_le_fractional hr n
    change _ ≤ C * mixedFractionalPowerWeight r n at hw
    calc
      _ ≤ (C * mixedFractionalPowerWeight r n) * ‖mFourierCoeff f n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = _ := by ring
  have H' := ENNReal.rpow_le_rpow H (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at H'
  exact H'

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
noncomputable section

/-- The standard nonhomogeneous periodic mixed fractional multiplier. -/
def mixedFractionalMultiplier {d : ℕ} (r : ℝ) (n : Fin d → ℤ) : ℝ :=
  ∏ i, (((max 1 (n i).natAbs : ℕ) : ℝ) ^ r)

/-- The genuine graph of the periodic product fractional derivative:
its Fourier coefficient is multiplied by ∏ᵢ max(1, |nᵢ|)^r. -/
def IsMixedFractionalDerivative {d : ℕ} {p : ℝ≥0∞} (r : ℝ)
    (f g : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))) : Prop :=
  ∀ n : Fin d → ℤ, mFourierCoeff g n = (mixedFractionalMultiplier r n : ℂ) * mFourierCoeff f n

private theorem mixedFractionalMultiplier_nonneg {d : ℕ} (r : ℝ) (n : Fin d → ℤ) :
    0 ≤ mixedFractionalMultiplier r n := by
  apply Finset.prod_nonneg
  intro i hi
  exact Real.rpow_nonneg (by positivity) _

private theorem mixedFractionalPowerWeight_eq_sq {d : ℕ} (r : ℝ) (n : Fin d → ℤ) :
    mixedFractionalPowerWeight r n = (mixedFractionalMultiplier r n) ^ 2 := by
  unfold mixedFractionalPowerWeight mixedFractionalMultiplier
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_two, ← Real.rpow_add (by positivity)]
  congr 1
  ring

/-- For an actual L² mixed fractional derivative, the Fourier graph norm
is exactly the L² norm of that derivative. -/
theorem mixedFractionalHilbertNorm_eq_eNorm_derivative {d : ℕ} {r : ℝ}
    {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (h : IsMixedFractionalDerivative r f g) : mixedFractionalHilbertNorm r f = ‖g‖ₑ := by
  have hparse : ‖g‖ₑ = (∑' n : Fin d → ℤ, ENNReal.ofReal (‖mFourierCoeff g n‖ ^ 2)) ^ (2⁻¹ : ℝ) := by
    rw [Lp.eNorm_def, ← mixedSobolevNorm_two_zero g, mixedSobolevNorm_two_eq_mixedDyadicFourierHilbertNorm]
    simp [mixedDyadicFourierHilbertNorm]
  rw [hparse]
  unfold mixedFractionalHilbertNorm
  congr 1
  apply tsum_congr
  intro n
  rw [h n, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mixedFractionalMultiplier_nonneg r n), mul_pow,
    ← mixedFractionalPowerWeight_eq_sq]

/-- Consequently the manuscript's Hilbert mixed norm and the norm of the
actual mixed fractional derivative are equivalent. -/
theorem mixedSobolevNorm_two_equiv_mixedFractionalDerivative {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (h : IsMixedFractionalDerivative r f g) :
    ‖g‖ₑ ≤ mixedSobolevNorm 2 r f ∧
      mixedSobolevNorm 2 r f ≤
        (ENNReal.ofReal (((2 : ℝ) ^ (2 * r)) ^ d)) ^ (2⁻¹ : ℝ) * ‖g‖ₑ := by
  rw [← mixedFractionalHilbertNorm_eq_eNorm_derivative h]
  exact ⟨mixedFractionalHilbertNorm_le_mixedSobolevNorm hr f,
    mixedSobolevNorm_two_le_mixedFractionalHilbertNorm hr f⟩

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar lp
noncomputable section

/-- The periodic mixed fractional derivative exists in L² exactly when its
Fourier graph norm is finite. -/
theorem exists_mixedFractionalDerivative_iff {d : ℕ} (r : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (∃ g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))), IsMixedFractionalDerivative r f g) ↔
      mixedFractionalHilbertNorm r f ≠ ∞ := by
  constructor
  · rintro ⟨g, hg⟩
    rw [mixedFractionalHilbertNorm_eq_eNorm_derivative hg]
    exact eNorm_ne_top
  · intro hf
    let a (n : Fin d → ℤ) := (mixedFractionalMultiplier r n : ℂ) * mFourierCoeff f n
    have hsum : (∑' n : Fin d → ℤ,
        ENNReal.ofReal (mixedFractionalPowerWeight r n * ‖mFourierCoeff f n‖ ^ 2)) ≠ ∞ := by
      intro htop
      apply hf
      unfold mixedFractionalHilbertNorm
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]
    have hs := ENNReal.summable_toReal hsum
    have ht (n : Fin d → ℤ) :
        (ENNReal.ofReal (mixedFractionalPowerWeight r n * ‖mFourierCoeff f n‖ ^ 2)).toReal =
          ‖a n‖ ^ (2 : ℝ) := by
      have hw : 0 ≤ mixedFractionalPowerWeight r n := by
        rw [mixedFractionalPowerWeight_eq_sq]
        exact sq_nonneg _
      rw [ENNReal.toReal_ofReal (mul_nonneg hw (sq_nonneg _))]
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mixedFractionalMultiplier_nonneg r n)]
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow,
        ← mixedFractionalPowerWeight_eq_sq]
    simp_rw [ht] at hs
    have ha : Memℓp a 2 := memℓp_gen (by simpa using hs)
    let c : ℓ²(Fin d → ℤ, ℂ) := ⟨a, ha⟩
    let g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := (mFourierBasis (d := Fin d)).repr.symm c
    refine ⟨g, ?_⟩
    intro n
    rw [← mFourierBasis_repr, show (mFourierBasis (d := Fin d)).repr g = c from
      (mFourierBasis (d := Fin d)).repr.apply_symm_apply c]

/-- For nonnegative smoothness, the manuscript's Hilbert mixed Sobolev
class is exactly the domain of the periodic product fractional derivative. -/
theorem mixedSobolevNorm_two_finite_iff_exists_mixedFractionalDerivative {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    mixedSobolevNorm 2 r f ≠ ∞ ↔
      ∃ g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))), IsMixedFractionalDerivative r f g := by
  rw [exists_mixedFractionalDerivative_iff]
  constructor
  · intro hf
    exact ne_top_of_le_ne_top hf (mixedFractionalHilbertNorm_le_mixedSobolevNorm hr f)
  · intro hf
    apply ne_top_of_le_ne_top _ (mixedSobolevNorm_two_le_mixedFractionalHilbertNorm hr f)
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hf

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

/-- The periodic mixed fractional derivative, when it exists in Lp, is unique. -/
theorem IsMixedFractionalDerivative.unique {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r : ℝ} {f g h : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))}
    (hg : IsMixedFractionalDerivative r f g) (hh : IsMixedFractionalDerivative r f h) : g = h := by
  apply Torus.eq_of_mFourierCoeff_eq
  intro n
  rw [hg n, hh n]

end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

/-- The fractional derivative graph is linear in its input and output. -/
theorem IsMixedFractionalDerivative.add {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r : ℝ} {f₁ f₂ g₁ g₂ : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))}
    (h₁ : IsMixedFractionalDerivative r f₁ g₁) (h₂ : IsMixedFractionalDerivative r f₂ g₂) :
    IsMixedFractionalDerivative r (f₁ + f₂) (g₁ + g₂) := by
  intro n
  rw [Torus.mFourierCoeff_add, Torus.mFourierCoeff_add, h₁ n, h₂ n, mul_add]

/-- Scalar multiplication commutes with the mixed fractional derivative. -/
theorem IsMixedFractionalDerivative.smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r : ℝ} {f g : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))}
    (h : IsMixedFractionalDerivative r f g) (c : ℂ) :
    IsMixedFractionalDerivative r (c • f) (c • g) := by
  intro n
  rw [Torus.mFourierCoeff_smul, Torus.mFourierCoeff_smul, h n]
  ring

end SparseGridCertificate
