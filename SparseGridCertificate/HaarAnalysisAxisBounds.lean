import SparseGridCertificate.HaarAnalysisAxis

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The first-coordinate Fubini lift does not increase the operator bound. -/
theorem norm_circleFirstLift_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (L : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus))
    (f : Lp ℂ p ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d))))) :
    ‖circleFirstLift hp L f‖ ≤ ‖L‖ * ‖f‖ := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let E := Lp.curryEquiv ℂ ℂ ν μ hp
  let S : Lp ℂ p (μ.prod ν) →ₗᵢ[ℂ] Lp ℂ p (ν.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  change ‖Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
    (E.symm (L.compLpL p ν (E (S f))))‖ ≤ _
  rw [Lp.norm_compMeasurePreserving, E.symm.norm_map]
  calc
    _ ≤ ‖L.compLpL p ν‖ * ‖E (S f)‖ := (L.compLpL p ν).le_opNorm _
    _ ≤ ‖L‖ * ‖f‖ := by rw [E.norm_map, S.norm_map]; exact mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _)

/-- Transporting a circle operator to an arbitrary axis preserves its norm bound. -/
theorem norm_torusAxisOperator_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1))
    (L : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus))
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ‖torusAxisOperator hp i L f‖ ≤ ‖L‖ * ‖f‖ := by
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  change ‖Lp.compMeasurePreserving E hE (circleFirstLift hp L
    (Lp.compMeasurePreserving E.symm hE.symm f))‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  exact (norm_circleFirstLift_le hp L _).trans_eq (by rw [Lp.norm_compMeasurePreserving])

/-- Every coordinate dyadic average is contractive in Lp. -/
theorem norm_torusAxisDyadicAverage_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1)) (j : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ‖torusAxisDyadicAverage hp i j f‖ ≤ ‖f‖ := by
  have hL : ‖circleHaarOperator (p := p) (dyadicAverage j)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro u
    exact (norm_circleHaarOperator_le (dyadicAverage j) u).trans (by
      simpa using mul_le_mul_of_nonneg_right (norm_dyadicAverage_le (𝕜 := ℂ) (p := p) j) (norm_nonneg u))
  calc
    _ ≤ ‖circleHaarOperator (p := p) (dyadicAverage j)‖ * ‖f‖ := norm_torusAxisOperator_le hp i _ f
    _ ≤ ‖f‖ := by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg f)

/-- Transport of one-coordinate operators respects addition. -/
theorem circleHaarOperator_add {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L M : Lp ℂ p (volume : Measure I) →L[ℂ] Lp ℂ p (volume : Measure I)) :
    circleHaarOperator (L + M) = circleHaarOperator L + circleHaarOperator M := by
  ext f
  simp [circleHaarOperator, map_add]

/-- The Fubini lift respects addition of circle operators. -/
theorem circleFirstLift_add {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (L M : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    circleFirstLift (d := d) hp (L + M) = circleFirstLift hp L + circleFirstLift hp M := by
  ext f
  simp [circleFirstLift, ContinuousLinearMap.add_compLpL, map_add]

/-- Axis transport respects addition of circle operators. -/
theorem torusAxisOperator_add {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1))
    (L M : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    torusAxisOperator hp i (L + M) = torusAxisOperator hp i L + torusAxisOperator hp i M := by
  ext f
  simp [torusAxisOperator, circleFirstLift_add, map_add]

/-- Transport of one-coordinate operators respects complex scalar multiplication. -/
theorem circleHaarOperator_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ)
    (L : Lp ℂ p (volume : Measure I) →L[ℂ] Lp ℂ p (volume : Measure I)) :
    circleHaarOperator (c • L) = c • circleHaarOperator L := by
  ext f
  simp [circleHaarOperator, map_smul]

/-- The Fubini lift respects complex scalar multiplication. -/
theorem circleFirstLift_smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ℂ)
    (L : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    circleFirstLift (d := d) hp (c • L) = c • circleFirstLift hp L := by
  ext f
  simp [circleFirstLift, ContinuousLinearMap.smul_compLpL, map_smul]

/-- Axis transport respects complex scalar multiplication. -/
theorem torusAxisOperator_smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1)) (c : ℂ)
    (L : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    torusAxisOperator hp i (c • L) = c • torusAxisOperator hp i L := by
  ext f
  simp [torusAxisOperator, circleFirstLift_smul, map_smul]

/-- Transport of one-coordinate operators respects subtraction. -/
theorem circleHaarOperator_sub {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L M : Lp ℂ p (volume : Measure I) →L[ℂ] Lp ℂ p (volume : Measure I)) :
    circleHaarOperator (L - M) = circleHaarOperator L - circleHaarOperator M := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ M, circleHaarOperator_add, circleHaarOperator_smul]
  apply ContinuousLinearMap.ext
  intro f
  simp [sub_eq_add_neg]

/-- Axis transport respects subtraction of one-coordinate operators. -/
theorem torusAxisOperator_sub {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1))
    (L M : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    torusAxisOperator hp i (L - M) = torusAxisOperator hp i L - torusAxisOperator hp i M := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ M, torusAxisOperator_add, torusAxisOperator_smul]
  apply ContinuousLinearMap.ext
  intro f
  simp [sub_eq_add_neg]

/-- The axis Haar block is the transported interval Haar block. -/
theorem torusAxisHaarProjection_eq_transport {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (j : ℕ) :
    torusAxisHaarProjection hp i j = torusAxisOperator hp i (circleHaarOperator (haarBlock j)) := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [torusAxisHaarProjection_succ, haarBlock, circleHaarOperator_sub, torusAxisOperator_sub,
      torusAxisDyadicAverage]

/-- Operator transport as a linear map, for finite signed sums. -/
def circleHaarOperatorLinear {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (Lp ℂ p (volume : Measure I) →L[ℂ] Lp ℂ p (volume : Measure I)) →ₗ[ℂ]
      (Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) where
  toFun := circleHaarOperator
  map_add' := circleHaarOperator_add
  map_smul' := circleHaarOperator_smul

/-- Axis operator transport as a linear map, for finite signed sums. -/
def torusAxisOperatorLinear {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (i : Fin (d + 1)) :
    (Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) →ₗ[ℂ]
      (Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
        Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) where
  toFun := torusAxisOperator hp i
  map_add' := torusAxisOperator_add hp i
  map_smul' := torusAxisOperator_smul hp i

/-- The signed finite Haar transform along one torus axis. -/
def torusAxisSignedHaarLevels {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (ε : ℕ → ℝ) (N : ℕ) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
  ∑ j ∈ Finset.range (N + 1), (ε j : ℂ) • torusAxisHaarProjection hp i j

/-- Finite signed Haar sums commute with the interval-to-axis transport. -/
theorem torusAxisSignedHaarLevels_eq_transport {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (ε : ℕ → ℝ) (N : ℕ) :
    torusAxisSignedHaarLevels hp i ε N =
      torusAxisOperator hp i (circleHaarOperator (signedHaarLevels ε N)) := by
  simp only [torusAxisSignedHaarLevels, signedHaarLevels, torusAxisHaarProjection_eq_transport]
  change ∑ j ∈ Finset.range (N + 1), (ε j : ℂ) •
      (torusAxisOperatorLinear hp i ((circleHaarOperatorLinear (p := p)) (haarBlock j))) =
    (torusAxisOperatorLinear hp i) ((circleHaarOperatorLinear (p := p))
      (∑ j ∈ Finset.range (N + 1), (ε j : ℂ) • haarBlock j))
  simp only [map_sum, map_smul]

/-- The signed Haar transform on any torus axis has the same p-only bound
as the one-dimensional interval transform. -/
theorem norm_torusAxisSignedHaarLevels_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (i : Fin (d + 1))
    (ε : ℕ → ℝ) (hε : ∀ j, |ε j| = 1) (N : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ‖torusAxisSignedHaarLevels hp i ε N f‖ ≤
      2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖ := by
  let C := 2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hC : 0 ≤ C := by dsimp [C]; have := le_max_left p.toReal (p.toReal / (p.toReal - 1)); linarith
  have hL : ‖circleHaarOperator (p := p) (signedHaarLevels ε N)‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro u
    refine (norm_circleHaarOperator_le (signedHaarLevels ε N) u).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_signedHaarLevels_le hp1 hp ε hε N) (norm_nonneg u)
  rw [torusAxisSignedHaarLevels_eq_transport]
  exact (norm_torusAxisOperator_le hp i _ f).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg f))

/-- A product of signed Haar transforms over an arbitrary list of axes. -/
def torusAxesSignedHaarLevels {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (axes : List (Fin (d + 1)))
    (ε : Fin (d + 1) → ℕ → ℝ) (N : ℕ) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
  axes.foldr (fun i L => (torusAxisSignedHaarLevels hp i (ε i) N).comp L) (ContinuousLinearMap.id ℂ _)

/-- Products of arbitrary signed axis transforms obey the p-only bound to
the power equal to the number of axes. -/
theorem norm_torusAxesSignedHaarLevels_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (axes : List (Fin (d + 1)))
    (ε : Fin (d + 1) → ℕ → ℝ) (hε : ∀ i j, |ε i j| = 1) (N : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ‖torusAxesSignedHaarLevels hp axes ε N f‖ ≤
      (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ axes.length * ‖f‖ := by
  let C := 2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hC : 0 ≤ C := by dsimp [C]; have := le_max_left p.toReal (p.toReal / (p.toReal - 1)); linarith
  induction axes with
  | nil => simp [torusAxesSignedHaarLevels]
  | cons i axes ih =>
    change ‖torusAxisSignedHaarLevels hp i (ε i) N (torusAxesSignedHaarLevels hp axes ε N f)‖ ≤ _
    refine (norm_torusAxisSignedHaarLevels_le hp1 hp i (ε i) (hε i) N _).trans ?_
    change C * ‖torusAxesSignedHaarLevels hp axes ε N f‖ ≤ C ^ (List.length (i :: axes)) * ‖f‖
    calc
      _ ≤ C * (C ^ axes.length * ‖f‖) := mul_le_mul_of_nonneg_left ih hC
      _ = _ := by simp only [List.length_cons, pow_succ']; ring

/-- The signed operator for a nonempty axis list is the outer signed sum
of the corresponding axis Haar projections. -/
theorem torusAxesSignedHaarLevels_cons_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (axes : List (Fin (d + 1)))
    (ε : Fin (d + 1) → ℕ → ℝ) (N : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    torusAxesSignedHaarLevels hp (i :: axes) ε N f =
      ∑ j ∈ Finset.range (N + 1), (ε i j : ℂ) •
        torusAxisHaarProjection hp i j (torusAxesSignedHaarLevels hp axes ε N f) := by
  simp [torusAxesSignedHaarLevels, torusAxisSignedHaarLevels]

/-- The tensor projection over a nonempty axis list is the corresponding
outer axis projection composed with the remaining tensor projection. -/
theorem torusTensorHaarProjection_cons_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (axes : List (Fin (d + 1)))
    (levels : Fin (d + 1) → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    torusTensorHaarProjection hp (i :: axes) levels f =
      torusAxisHaarProjection hp i (levels i) (torusTensorHaarProjection hp axes levels f) := rfl

end
end SparseGridCertificate
