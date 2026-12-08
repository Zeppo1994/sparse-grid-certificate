import SparseGridCertificate.HaarAnalysisCells
import SparseGridCertificate.SamplingProductPeetre

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The actual cell-average representative of a one-coordinate Haar block. -/
def torusHaarCellValue (j : ℕ) (f : CircleTorus → ℂ) (t : CircleTorus) : ℂ :=
  match j with
  | 0 => torusCellAverage 0 (fun z => f (fun _ => z)) (t 0)
  | n + 1 => torusCellAverage (n + 1) (fun z => f (fun _ => z)) (t 0) -
      torusCellAverage n (fun z => f (fun _ => z)) (t 0)

/-- A cell average of a finite first-coordinate Fourier expansion retains
that expansion, with each coefficient averaged over the second cell. -/
theorem torusCellAverage_circleBandPolynomial {k j : ℕ}
    (c : ℤ → UnitAddCircle → ℂ) (t : CircleTorus)
    (hc : ∀ n ∈ frequencyBand k, IntegrableOn (c n)
      (torusDyadicCell j (dyadicCellIndex j (t 0))) volume) (u : CircleTorus) :
    torusCellAverage j (fun z => circleBandPolynomial k (fun n => c n z) u) (t 0) =
      circleBandPolynomial k (fun n => torusCellAverage j (c n) (t 0)) u := by
  let s := torusDyadicCell j (dyadicCellIndex j (t 0))
  simp only [torusCellAverage, circleBandPolynomial, setAverage_eq]
  rw [integral_finsetSum _ (fun n hn => (hc n hn).mul_const _), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_mul_const]
  rw [← smul_mul_assoc]

/-- A cell-average Haar operation preserves any finite first-coordinate
band when its coefficient functions are integrable on the relevant cells. -/
theorem torusHaarCellValue_preserves_circleBand (k j : ℕ)
    (c : ℤ → UnitAddCircle → ℂ) (t : CircleTorus)
    (hc : ∀ l n, n ∈ frequencyBand k → IntegrableOn (c n)
      (torusDyadicCell l (dyadicCellIndex l (t 0))) volume) :
    ∃ b : ℤ → ℂ, (fun u => torusHaarCellValue j
      (fun v => circleBandPolynomial k (fun n => c n (v 0)) u) t) =
        circleBandPolynomial k b := by
  cases j with
  | zero =>
    refine ⟨fun n => torusCellAverage 0 (c n) (t 0), funext fun u => ?_⟩
    exact torusCellAverage_circleBandPolynomial c t (fun n hn => hc 0 n hn) u
  | succ j =>
    refine ⟨fun n => torusCellAverage (j + 1) (c n) (t 0) - torusCellAverage j (c n) (t 0), funext fun u => ?_⟩
    change torusCellAverage (j + 1) (fun z => circleBandPolynomial k (fun n => c n z) u) (t 0) -
      torusCellAverage j (fun z => circleBandPolynomial k (fun n => c n z) u) (t 0) = _
    rw [torusCellAverage_circleBandPolynomial c t (fun n hn => hc (j + 1) n hn) u,
      torusCellAverage_circleBandPolynomial c t (fun n hn => hc j n hn) u]
    simp only [circleBandPolynomial, sub_mul, Finset.sum_sub_distrib]

end
end SparseGridCertificate
