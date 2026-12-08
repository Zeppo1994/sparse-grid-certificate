import SparseGridCertificate.HaarAnalysisSmoothBlocks
import SparseGridCertificate.TrigZeroUpper
import SparseGridCertificate.TrigSynthesisPolynomial

open MeasureTheory UnitAddTorus FourierTransform
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1000000

/-- The two possible smooth levels associated with a sharp multi-level. -/
def smoothBinaryShift {d : ℕ} (a : Fin d → Fin 2) : Fin d → ℕ := fun i => (a i).val

def smoothBinaryTerm (k : ℕ) (n : ℤ) (a : Fin 2) : ℂ :=
  if 1 ≤ k + a.val then circleSmoothSymbol (k + a.val - 1) n else 0

/-- In one coordinate, the two adjacent smooth filters resolve a sharp band. -/
theorem sum_smoothBinaryTerm (k : ℕ) (n : ℤ) (hn : n ∈ frequencyBand k) :
    ∑ a : Fin 2, smoothBinaryTerm k n a = 1 := by
  have h := sharpBand_smooth_multiplier_sum k n hn
  cases k with
  | zero =>
    simpa [smoothBinaryTerm, circleSmoothSymbol, Fin.sum_univ_two, add_comm] using h
  | succ k =>
    simpa [smoothBinaryTerm, circleSmoothSymbol, Fin.sum_univ_two, add_comm] using h

/-- The product partition of unity over the at most 2^d adjacent smooth
rectangles of a sharp tensor frequency box. -/
theorem sum_smoothBinary_product {d : ℕ} (k : Fin d → ℕ) (n : Fin d → ℤ)
    (hn : n ∈ frequencyBox k) :
    (∑ a : Fin d → Fin 2,
      if trigSynthesisShiftValid k (smoothBinaryShift a) then
        ∏ i, circleSmoothSymbol (trigSynthesisSource k (smoothBinaryShift a) i) (n i) else 0) = 1 := by
  classical
  have hterm (a : Fin d → Fin 2) :
      (∏ i, smoothBinaryTerm (k i) (n i) (a i)) =
        if trigSynthesisShiftValid k (smoothBinaryShift a) then
          ∏ i, circleSmoothSymbol (trigSynthesisSource k (smoothBinaryShift a) i) (n i) else 0 := by
    by_cases ha : trigSynthesisShiftValid k (smoothBinaryShift a)
    · rw [if_pos ha]
      apply Finset.prod_congr rfl
      intro i hi
      have hv : 1 ≤ k i + (a i).val := ha i
      simp [smoothBinaryTerm, trigSynthesisSource, smoothBinaryShift, hv]
    · rw [if_neg ha]
      obtain ⟨i, hi⟩ := not_forall.mp ha
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hi' : ¬ 1 ≤ k i + (a i).val := hi
      simp [smoothBinaryTerm, hi']
  have hprod : (∏ i, ∑ a : Fin 2, smoothBinaryTerm (k i) (n i) a) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact sum_smoothBinaryTerm (k i) (n i) ((mem_frequencyBand _ _).2 ((mem_frequencyBox _ _).1 hn i))
  rw [Fintype.prod_sum] at hprod
  simpa only [hterm] using hprod

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus FourierTransform
open scoped ENNReal TorusHaar Classical
noncomputable section

/-- The explicit smooth polynomial has the tensor multiplier's Fourier
coefficients. -/
theorem mFourierCoeff_torusMixedSmoothPolynomial {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (n : Fin (d + 1) → ℤ) :
    mFourierCoeff (torusMixedSmoothPolynomial j f) n =
      (∏ i, circleSmoothSymbol (j i) (n i)) * mFourierCoeff f n := by
  rw [← Torus.mFourierCoeff_congr_ae (torusMixedSmoothBlock_ae_polynomial hp j f) n]
  exact mFourierCoeff_torusMixedSmoothBlock hp j f n

/-- Each sharp Fourier block is the sum of its projections from adjacent
smooth tensor blocks. -/
theorem fourierBlock_eq_sum_adjacentSmooth {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (k : Fin (d + 1) → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    fourierBlock k f = ∑ a : Fin (d + 1) → Fin 2,
      if trigSynthesisShiftValid k (smoothBinaryShift a) then
        fourierBlock k (torusMixedSmoothPolynomial (trigSynthesisSource k (smoothBinaryShift a)) f)
      else 0 := by
  funext x
  simp only [Finset.sum_apply, ite_apply, Pi.zero_apply]
  unfold fourierBlock
  have hsum (a : Fin (d + 1) → Fin 2) :
      (if trigSynthesisShiftValid k (smoothBinaryShift a) then
        ∑ n ∈ frequencyBox k, mFourierCoeff (torusMixedSmoothPolynomial
          (trigSynthesisSource k (smoothBinaryShift a)) f) n * mFourier n x else 0) =
      ∑ n ∈ frequencyBox k, if trigSynthesisShiftValid k (smoothBinaryShift a) then
        mFourierCoeff (torusMixedSmoothPolynomial (trigSynthesisSource k (smoothBinaryShift a)) f) n *
          mFourier n x else 0 := by
    split_ifs <;> simp
  simp_rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  simp_rw [mFourierCoeff_torusMixedSmoothPolynomial hp]
  have hdis (a : Fin (d + 1) → Fin 2) :
      (if trigSynthesisShiftValid k (smoothBinaryShift a) then
        ((∏ i, circleSmoothSymbol (trigSynthesisSource k (smoothBinaryShift a) i) (n i)) * mFourierCoeff f n) * mFourier n x else 0) =
      (if trigSynthesisShiftValid k (smoothBinaryShift a) then
        (∏ i, circleSmoothSymbol (trigSynthesisSource k (smoothBinaryShift a) i) (n i)) * mFourierCoeff f n else 0) * mFourier n x := by
    split_ifs <;> simp
  simp_rw [hdis]
  rw [← Finset.sum_mul]
  have he : (∑ a : Fin (d + 1) → Fin 2,
      if trigSynthesisShiftValid k (smoothBinaryShift a) then
        (∏ i, circleSmoothSymbol (trigSynthesisSource k (smoothBinaryShift a) i) (n i)) * mFourierCoeff f n
      else 0) = mFourierCoeff f n := by
    simpa only [Finset.sum_mul, ite_mul, zero_mul, one_mul] using congrArg (fun z : ℂ => z * mFourierCoeff f n)
      (sum_smoothBinary_product k n hn)
  exact congrArg (fun z : ℂ => z * mFourier n x) he.symm

end
end SparseGridCertificate
