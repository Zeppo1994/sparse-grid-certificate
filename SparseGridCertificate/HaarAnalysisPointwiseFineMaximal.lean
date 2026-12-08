import SparseGridCertificate.HaarAnalysisPointwiseCell
import SparseGridCertificate.PeriodicDifferences

open MeasureTheory
open scoped ENNReal unitInterval
namespace SparseGridCertificate
noncomputable section

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private def linePoint (u : ℝ) : Line := WithLp.toLp 2 fun _ => u
private theorem norm_linePoint (u : ℝ) : ‖linePoint u‖ = |u| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [linePoint, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The pointwise fine-scale Haar cell gain for a Fourier polynomial. -/
theorem enorm_intervalHaarCellValue_fourier_fine_maximal
    (j k M : ℕ) (hk : k ≤ j) (hM : 1 < M)
    (S : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ)
    (hS : ∀ m ∈ S, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (k + 1))
    (hg : Integrable (fun x : I => ∑ m ∈ S, c m *
      UnitAddTorus.mFourier m (Torus.quotientProj (linePoint x))) (volume : Measure I)) (x : I) :
    ‖intervalHaarCellValue (j + 1) (fun y : I => ∑ m ∈ S, c m *
      UnitAddTorus.mFourier m (Torus.quotientProj (linePoint y))) x‖ₑ ≤
      2 * (periodicDifferenceConst (Fin 1) M * ((2 : ℝ≥0∞) ^ (j - k))⁻¹ *
        Rd.maximalFunction (fun t : Line =>
          ‖∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj t)‖ₑ) (linePoint x)) := by
  let g (t : Line) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj t)
  let B : ℝ≥0∞ := periodicDifferenceConst (Fin 1) M
  apply enorm_intervalHaarCellValue_succ_le j _ hg x
    (B * ((2 : ℝ≥0∞) ^ (j - k))⁻¹ * Rd.maximalFunction (fun z => ‖g z‖ₑ) (linePoint x))
  intro y hxy
  let t := linePoint (x : ℝ)
  let h := linePoint ((y : ℝ) - (x : ℝ))
  have he : t + h = linePoint (y : ℝ) := by
    ext i
    simp [t, h, linePoint]
  have hn : ‖h‖ₑ ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ := by
    have hd : |(y : ℝ) - (x : ℝ)| ≤ ((2 : ℝ) ^ j)⁻¹ := by
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, Nat.cast_pow, Nat.cast_ofNat, one_div] using hxy
    have hh := ENNReal.ofReal_le_ofReal hd
    dsimp only [h]
    rw [← ofReal_norm, norm_linePoint]
    simpa only [ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 : ℝ) ^ j),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] using hh
  have hscale : ‖((2 : ℝ) ^ k) • h‖ₑ ≤ ((2 : ℝ≥0∞) ^ (j - k))⁻¹ := by
    rw [Rd.enorm_two_pow_smul]
    refine (mul_le_mul_right hn _).trans_eq ?_
    have heq : j = k + (j - k) := by omega
    rw [heq, pow_add, ENNReal.mul_inv
      (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul, Nat.add_sub_cancel_left]
  have hsmall : ‖((2 : ℝ) ^ k) • h‖ₑ ≤ 1 :=
    hscale.trans (ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num)))
  have H := periodicPolynomial_diff_le_maximal k M (by simpa using hM) S c hS t h hsmall
  have H' : ‖g (t + h) - g t‖ₑ ≤ B * ‖((2 : ℝ) ^ k) • h‖ₑ *
      Rd.maximalFunction (fun z => ‖g z‖ₑ) t := by
    simpa only [g, B] using H
  have H'' := mul_le_mul_right (mul_le_mul_right hscale B) (Rd.maximalFunction (fun z => ‖g z‖ₑ) t)
  rw [mul_comm (Rd.maximalFunction (fun z => ‖g z‖ₑ) t),
    mul_comm (Rd.maximalFunction (fun z => ‖g z‖ₑ) t)] at H''
  simpa only [he, g, B, t] using H'.trans H''

end
end SparseGridCertificate
