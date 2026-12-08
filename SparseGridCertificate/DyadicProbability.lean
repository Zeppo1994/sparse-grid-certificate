import SparseGridCertificate.DyadicCellMeasure

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

noncomputable def dyadicCellProbability (j : ℕ) (x : UnitAddCircle) : Measure UnitAddCircle :=
  (2 : ℝ≥0∞) ^ j • (volume : Measure UnitAddCircle).restrict (torusDyadicCell j (dyadicCellIndex j x))

instance (j : ℕ) (x : UnitAddCircle) : IsProbabilityMeasure (dyadicCellProbability j x) := by
  constructor
  simp only [dyadicCellProbability, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    volume_torusDyadicCell]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- The probability of a normalized dyadic box is the product of the
normalized probabilities of its coordinate intervals. -/
theorem pi_dyadicCellProbability {d : ℕ} (j : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    Measure.pi (fun i => dyadicCellProbability (j i) (x i)) =
      (2 : ℝ≥0∞) ^ (∑ i, j i) •
        (volume : Measure (UnitAddTorus (Fin d))).restrict
          (Set.pi Set.univ (fun i => torusDyadicCell (j i) (dyadicCellIndex (j i) (x i)))) := by
  classical
  apply Measure.pi_eq
  intro A hA
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hA),
    ← Set.pi_inter_distrib, volume_pi_pi, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [dyadicCellProbability, smul_apply, smul_eq_mul, Measure.restrict_apply (hA i)]

noncomputable def dyadicPartialCoordinateMeasure {d : ℕ} (is : List (Fin (d + 1)))
    (j : Fin (d + 1) → ℕ) (x : UnitAddTorus (Fin (d + 1))) (i : Fin (d + 1)) : Measure UnitAddCircle :=
  if i ∈ is then dyadicCellProbability (j i) (x i) else Measure.dirac (x i)

instance {d : ℕ} (is : List (Fin (d + 1))) (j : Fin (d + 1) → ℕ) (x : UnitAddTorus (Fin (d + 1))) (i : Fin (d + 1)) :
    IsProbabilityMeasure (dyadicPartialCoordinateMeasure is j x i) := by
  unfold dyadicPartialCoordinateMeasure
  split <;> infer_instance

theorem pi_dirac_unitCircle {d : ℕ} (x : UnitAddTorus (Fin (d + 1))) :
    (Measure.pi fun i => Measure.dirac (x i)) = Measure.dirac x := by
  classical
  apply Measure.pi_eq
  intro A hA
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hA)]
  simp only [Measure.dirac_apply' _ (hA _)]
  by_cases hx : ∀ i, x i ∈ A i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr hx)]
    simp [Set.indicator_of_mem, hx]
  · rw [Set.indicator_of_notMem (fun h => hx (Set.mem_univ_pi.mp h))]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1 : UnitAddCircle → ℝ≥0∞))).symm

theorem dyadicPartialCoordinateMeasure_split {d : ℕ} {i : Fin (d + 1)} {is : List (Fin (d + 1))}
    (j : Fin (d + 1) → ℕ) (x : UnitAddTorus (Fin (d + 1))) (y : UnitAddCircle) :
    (fun k : Fin d => dyadicPartialCoordinateMeasure (i :: is) j x (i.succAbove k)) =
      fun k => dyadicPartialCoordinateMeasure is j ((MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) i).symm
        (y, fun a => x (i.succAbove a))) (i.succAbove k) := by
  funext k
  have hk : i.succAbove k ≠ i := Fin.succAbove_ne _ _
  simp only [dyadicPartialCoordinateMeasure, List.mem_cons, hk, false_or,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]

end SparseGridCertificate
