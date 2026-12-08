import SparseGridCertificate.Sampling

namespace SparseGridCertificate

/-- The left endpoint of the cell and the point are at most one cell apart
in the fixed half-open representatives. -/
theorem dyadicLeftEndpoint_rep_bounds (j : ℕ) (x : UnitAddCircle) :
    let rep := AddCircle.equivIco (1 : ℝ) 0
    0 ≤ (rep x : ℝ) - (rep (dyadicLeftEndpoint j x) : ℝ) ∧
      (rep x : ℝ) - (rep (dyadicLeftEndpoint j x) : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by
  let t := (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
  let N := (2 : ℝ) ^ j
  have ht : 0 ≤ t := (AddCircle.equivIco (1 : ℝ) 0 x).property.1
  have hN : 0 < N := by dsimp [N]; positivity
  have h : ((dyadicCellNumber j x : ℕ) : ℝ) ≤ N * t :=
    Nat.floor_le (mul_nonneg hN.le ht)
  have h' : N * t < ((dyadicCellNumber j x : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  change 0 ≤ t - _ ∧ t - _ < N⁻¹
  rw [dyadicLeftEndpoint, dyadicNode_rep]
  change 0 ≤ t - (dyadicCellNumber j x : ℝ) / N ∧ t - (dyadicCellNumber j x : ℝ) / N < N⁻¹
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hN).mpr (by nlinarith))
  · rw [← one_div, show t = t * N / N by field_simp, ← sub_div,
      div_lt_div_iff_of_pos_right hN]
    nlinarith

/-- Consecutive level endpoints differ by exactly zero or one fine cell. -/
theorem dyadicLeftEndpoint_rep_step (j : ℕ) (x : UnitAddCircle) :
    let rep := AddCircle.equivIco (1 : ℝ) 0
    let h := (rep (dyadicLeftEndpoint (j + 1) x) : ℝ) - (rep (dyadicLeftEndpoint j x) : ℝ)
    h = 0 ∨ h = ((2 : ℝ) ^ (j + 1))⁻¹ := by
  let a := dyadicCellNumber (j + 1) x
  have hj : dyadicCellNumber j x = a / 2 := by
    simpa [a] using dyadicCellNumber_coarsen (Nat.le_succ j) x
  dsimp only
  simp only [dyadicLeftEndpoint, dyadicNode_rep]
  let Δ := (a : ℝ) / (2 : ℝ) ^ (j + 1) - (dyadicCellNumber j x : ℝ) / (2 : ℝ) ^ j
  change Δ = 0 ∨ Δ = ((2 : ℝ) ^ (j + 1))⁻¹
  have h (r : ℝ) : (a : ℝ) / (2 : ℝ) ^ (j + 1) - r / (2 : ℝ) ^ j =
      ((a : ℝ) - 2 * r) / (2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    field_simp
  have he : (a : ℝ) - 2 * ((a / 2 : ℕ) : ℝ) = ((a % 2 : ℕ) : ℝ) := by
    have hd : ((a % 2 : ℕ) : ℝ) + 2 * ((a / 2 : ℕ) : ℝ) = (a : ℝ) := by
      exact_mod_cast Nat.mod_add_div a 2
    linarith
  simp only [Δ, hj, h, he]
  have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hm with hm | hm <;> simp [hm, one_div]

end SparseGridCertificate
