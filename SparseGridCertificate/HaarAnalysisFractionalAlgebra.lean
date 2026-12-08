import SparseGridCertificate.HaarAnalysisFractionalGraph

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The normalized circle symbols multiply to the normalized mixed symbol. -/
theorem mixedFractional_normalized_symbol {d : ℕ} (r : ℝ) (k : Fin d → ℕ) (n : Fin d → ℤ) :
    (∏ i, (max 1 ((n i).natAbs : ℝ) / (2 : ℝ) ^ k i) ^ r) =
      mixedFractionalMultiplier r n / (2 : ℝ) ^ (r * (∑ i, k i : ℕ)) := by
  have hw : (2 : ℝ) ^ (r * (∑ i, k i : ℕ)) = ∏ i, ((2 : ℝ) ^ k i) ^ r := by
    have hs : (r * (∑ i, k i : ℕ) : ℝ) = ∑ i, r * (k i : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
    rw [hs, Real.rpow_sum_of_pos (by norm_num)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hw]
  unfold mixedFractionalMultiplier
  simp only [Nat.cast_max, Nat.cast_one]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Real.div_rpow (by positivity) (by positivity)]

/-- Symbol identity used to map a weighted Fourier block to its derivative. -/
theorem mixedFractional_forward_symbol {d : ℕ} (r : ℝ) (k : Fin d → ℕ) (n : Fin d → ℤ) :
    (((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ) *
      (∏ i, (((max 1 ((n i).natAbs : ℝ) / (2 : ℝ) ^ k i) ^ r : ℝ) : ℂ)) =
        (mixedFractionalMultiplier r n : ℂ) := by
  rw [← Complex.ofReal_prod, mixedFractional_normalized_symbol]
  push_cast
  have hn : ((2 : ℝ) ^ (r * (∑ i, k i : ℕ))) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hnC : (((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- The opposite exponent gives the inverse sharp-band symbol. -/
theorem mixedFractional_reverse_symbol {d : ℕ} (r : ℝ) (k : Fin d → ℕ) (n : Fin d → ℤ) :
    (∏ i, (((max 1 ((n i).natAbs : ℝ) / (2 : ℝ) ^ k i) ^ (-r) : ℝ) : ℂ)) *
      (mixedFractionalMultiplier r n : ℂ) =
        (((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ) := by
  have hpos : 0 < mixedFractionalMultiplier r n := by
    unfold mixedFractionalMultiplier
    apply Finset.prod_pos
    intro i hi
    exact Real.rpow_pos_of_pos (by positivity) _
  have hposC : (mixedFractionalMultiplier r n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have he : (∏ i, (((max 1 ((n i).natAbs : ℝ) / (2 : ℝ) ^ k i) ^ (-r) : ℝ) : ℂ)) =
      (∏ i, (((max 1 ((n i).natAbs : ℝ) / (2 : ℝ) ^ k i) ^ r : ℝ) : ℂ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Real.rpow_neg (by positivity), Complex.ofReal_inv]
  rw [he]
  have hforward := mixedFractional_forward_symbol r k n
  have hn : ((2 : ℝ) ^ (r * (∑ i, k i : ℕ))) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hnC : (((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hprod : (∏ i, (((max 1 ((n i).natAbs : ℝ) / (2 : ℝ) ^ k i) ^ r : ℝ) : ℂ)) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hforward
    exact hposC hforward.symm
  field_simp
  simpa [mul_comm] using hforward.symm

end
end SparseGridCertificate
