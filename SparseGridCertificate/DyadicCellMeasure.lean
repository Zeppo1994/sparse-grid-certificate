import SparseGridCertificate.DyadicRectangles
import FunctionSpaces.Torus.HaarMeasure
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- The half-open dyadic cell of a torus coordinate. -/
def torusDyadicCell (j : ℕ) (k : Fin (2 ^ j)) : Set UnitAddCircle :=
  {x | dyadicCellNumber j x = k.val}

theorem measurable_dyadicCellNumber (j : ℕ) : Measurable (dyadicCellNumber j) := by
  have hm := (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  exact Nat.measurable_floor.comp (measurable_const.mul (measurable_subtypeVal.comp hm))

theorem measurableSet_torusDyadicCell (j : ℕ) (k : Fin (2 ^ j)) :
    MeasurableSet (torusDyadicCell j k) :=
  (measurableSet_singleton k.val).preimage (measurable_dyadicCellNumber j)

theorem torusDyadicCell_preimage_inter (j : ℕ) (k : Fin (2 ^ j)) :
    (((↑) : ℝ → UnitAddCircle) ⁻¹' torusDyadicCell j k) ∩ Ico (0 : ℝ) 1 =
      Ico ((k.val : ℝ) / 2 ^ j) (((k.val : ℝ) + 1) / 2 ^ j) := by
  have hN : (0 : ℝ) < 2 ^ j := by positivity
  have hu : ((k.val : ℝ) + 1) / (2 : ℝ) ^ j ≤ 1 := by
    refine (div_le_one hN).mpr ?_
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hl : 0 ≤ (k.val : ℝ) / (2 : ℝ) ^ j := by positivity
  suffices hh : ∀ t ∈ Ico (0 : ℝ) 1,
      (t : UnitAddCircle) ∈ torusDyadicCell j k ↔
        t ∈ Ico ((k.val : ℝ) / 2 ^ j) (((k.val : ℝ) + 1) / 2 ^ j) by
    ext t
    constructor
    · exact fun h => (hh t h.2).mp h.1
    · intro h
      have ht : t ∈ Ico (0 : ℝ) 1 := ⟨hl.trans h.1, h.2.trans_le hu⟩
      exact ⟨(hh t ht).mpr h, ht⟩
  intro t ht
  change dyadicCellNumber j (t : UnitAddCircle) = k.val ↔ _
  have hx : (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle) : ℝ) = t :=
    congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0)
      (by simpa only [zero_add] using ht))
  rw [dyadicCellNumber, hx, Nat.floor_eq_iff (mul_nonneg hN.le ht.1)]
  simp only [mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN, mul_comm t]

/-- Every length-`2^-j` dyadic cell has that Haar probability. -/
theorem volume_torusDyadicCell (j : ℕ) (k : Fin (2 ^ j)) :
    volume (torusDyadicCell j k) = ((2 : ℝ≥0∞) ^ j)⁻¹ := by
  have h := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
  have hμ : (ENNReal.ofReal (1 : ℝ)) • AddCircle.haarAddCircle = (volume : Measure UnitAddCircle) := by rw [ENNReal.ofReal_one, one_smul, TorusHaar.volume_eq_haarAddCircle]
  rw [zero_add, ← restrict_Ico_eq_restrict_Ioc, AddCircle.volume_eq_smul_haarAddCircle, hμ] at h
  rw [← h.measure_preimage (measurableSet_torusDyadicCell j k).nullMeasurableSet,
    Measure.restrict_apply' measurableSet_Ico, torusDyadicCell_preimage_inter, Real.volume_Ico]
  rw [show ((k.val : ℝ) + 1) / 2 ^ j - (k.val : ℝ) / 2 ^ j = ((2 : ℝ) ^ j)⁻¹ by
    rw [← sub_div]; simp]
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- Every dyadic tensor cell has the product of its side lengths. -/
theorem volume_tensorDyadicCell {d : ℕ} (j : Fin d → ℕ) (k : (i : Fin d) → Fin (2 ^ j i)) :
    volume (Set.pi univ (fun i => torusDyadicCell (j i) (k i))) =
      ((2 : ℝ≥0∞) ^ (∑ i, j i))⁻¹ := by
  rw [volume_pi_pi]
  simp_rw [volume_torusDyadicCell]
  rw [← ENNReal.prod_inv_distrib (fun i _ _ _ _ => Or.inl (pow_ne_zero _ two_ne_zero)),
    Finset.prod_pow_eq_pow_sum]

end SparseGridCertificate
