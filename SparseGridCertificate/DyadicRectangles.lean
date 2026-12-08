import SparseGridCertificate.Sampling

namespace SparseGridCertificate

/-- Place a coordinate of the unit interval in a dyadic parent cell. -/
noncomputable def dyadicAffinePoint (j : ℕ) (parent : Fin (2 ^ j)) (t : ℝ) : UnitAddCircle :=
  (((parent.val : ℝ) + t) / (2 : ℝ) ^ j : ℝ)

/-- The affine placement preserves the fixed half-open representative of
the point inside its parent. -/
theorem dyadicAffinePoint_rep (j : ℕ) (parent : Fin (2 ^ j)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (AddCircle.equivIco (1 : ℝ) 0 (dyadicAffinePoint j parent t) : ℝ) =
      ((parent.val : ℝ) + t) / (2 : ℝ) ^ j := by
  have hp : (parent.val : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
    exact_mod_cast Nat.succ_le_of_lt parent.isLt
  have hmem : ((parent.val : ℝ) + t) / (2 : ℝ) ^ j ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_one (by positivity)]
      linarith
  exact congrArg Subtype.val
    (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hmem)

/-- The child-cell index consists of the parent digits followed by the
digits of the local coordinate in that parent. -/
theorem dyadicAffinePoint_cellNumber (j a : ℕ) (parent : Fin (2 ^ j)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    dyadicCellNumber (j + a) (dyadicAffinePoint j parent t) =
      parent.val * 2 ^ a + ⌊(2 : ℝ) ^ a * t⌋₊ := by
  rw [dyadicCellNumber, dyadicAffinePoint_rep j parent ht0 ht1, pow_add]
  have hmul :
      ((2 : ℝ) ^ j * 2 ^ a) * (((parent.val : ℝ) + t) / 2 ^ j) =
        (2 : ℝ) ^ a * t + ((parent.val * 2 ^ a : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hmul, Nat.floor_add_natCast (mul_nonneg (by positivity) ht0), add_comm]

/-- A point in a fine dyadic subinterval maps to the prescribed child cell
of the parent interval. -/
theorem dyadicAffinePoint_cellNumber_of_bounds (j a : ℕ) (parent : Fin (2 ^ j))
    (child : Fin (2 ^ a)) {t : ℝ}
    (htl : (child.val : ℝ) / 2 ^ a ≤ t) (htu : t < ((child.val : ℝ) + 1) / 2 ^ a) :
    dyadicCellNumber (j + a) (dyadicAffinePoint j parent t) = parent.val * 2 ^ a + child.val := by
  have hP : (0 : ℝ) < 2 ^ a := by positivity
  have ht0 : 0 ≤ t := (by positivity : 0 ≤ (child.val : ℝ) / 2 ^ a).trans htl
  have ht1 : t < 1 := htu.trans_le ((div_le_iff₀ hP).mpr (by
    simp only [one_mul]
    exact_mod_cast Nat.succ_le_of_lt child.isLt))
  rw [dyadicAffinePoint_cellNumber j a parent ht0 ht1]
  congr 1
  apply (Nat.floor_eq_iff (mul_nonneg hP.le ht0)).mpr
  exact ⟨by linarith [(div_le_iff₀ hP).mp htl], by linarith [(lt_div_iff₀ hP).mp htu]⟩

end SparseGridCertificate
