import SparseGridCertificate.FourierApproximation
import SparseGridCertificate.RecoveryBounds
import SparseGridCertificate.TrigSampling
import SparseGridCertificate.TrigTensorAnalysis

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)

/-- The sparse-grid interpolant acting on the Banach space of continuous
torus functions. -/
noncomputable def trigSparseGridContinuous (N : ℕ) (f : C(X, ℂ)) : C(X, ℂ) :=
  ⟨trigSparseGrid N f, trigSparseGrid_continuous N f f.continuous⟩

private theorem trigDifference_continuous_forall (j : ℕ) (f : UnitAddCircle → ℂ) :
    Continuous (trigDifference j f) := by
  unfold trigDifference
  split_ifs
  · exact trigInterpolant_continuous _ _
  · exact (trigInterpolant_continuous _ _).sub (trigInterpolant_continuous _ _)

private theorem continuous_trigSparseGrid_single (N : ℕ) (z : X) :
    Continuous (trigSparseGrid N (fun x => if x = z then 1 else 0)) := by
  let u (t : UnitAddCircle) : ℂ := if t = z 0 then 1 else 0
  let v (t : UnitAddCircle) : ℂ := if t = z 1 then 1 else 0
  have hz (x : X) : x = z ↔ x 0 = z 0 ∧ x 1 = z 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩; funext i; fin_cases i <;> assumption
  have he : (fun x : X => if x = z then 1 else (0 : ℂ)) = fun x => u (x 0) * v (x 1) := by
    funext x
    rw [if_congr (hz x) rfl rfl]
    by_cases h₀ : x 0 = z 0 <;> by_cases h₁ : x 1 = z 1 <;> simp [u, v, h₀, h₁]
  rw [he]
  unfold trigSparseGrid
  apply continuous_finsetSum
  intro j _
  have hj : j = ![j 0, j 1] := by funext i; fin_cases i <;> rfl
  rw [hj]
  have h : trigTensorDifference ![j 0, j 1] (fun y => u (y 0) * v (y 1)) =
      fun x => trigDifference (j 0) u (x 0) * trigDifference (j 1) v (x 1) :=
    funext (trigTensorDifference_separated (j 0) (j 1) u v)
  rw [h]
  have h₀ : Continuous (fun x : X => trigDifference (j 0) u (x 0)) :=
    (trigDifference_continuous_forall (j 0) u).comp (continuous_apply (0 : Fin 2))
  have h₁ : Continuous (fun x : X => trigDifference (j 1) v (x 1)) :=
    (trigDifference_continuous_forall (j 1) v).comp (continuous_apply (1 : Fin 2))
  exact h₀.mul h₁

private noncomputable def trigSampleBasis (N : ℕ) (z : sparseGridNodes2 N) : C(X, ℂ) :=
  ⟨trigSparseGrid N (fun x => if x = z.val then 1 else 0), continuous_trigSparseGrid_single N z.val⟩

private theorem trigSparseGrid_eq_sampleBasis (N : ℕ) (f : X → ℂ) :
    trigSparseGrid N f = ∑ z : sparseGridNodes2 N, f z.val • (trigSampleBasis N z : X → ℂ) := by
  classical
  let E (z : sparseGridNodes2 N) (x : X) : ℂ := if x = z.val then 1 else 0
  let T : (X → ℂ) →ₗ[ℂ] (X → ℂ) := ⟨⟨trigSparseGrid N, trigSparseGrid_add N⟩, trigSparseGrid_smul N⟩
  have he (x : X) (hx : x ∈ sparseGridNodes2 N) :
      (∑ z : sparseGridNodes2 N, f z.val • E z) x = f x := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E]
    rw [Finset.sum_eq_single (⟨x, hx⟩ : sparseGridNodes2 N)]
    · simp
    · intro z _ hne
      have hz : x ≠ z.val := fun h => hne (Subtype.ext h.symm)
      simp [hz]
    · simp
  have h := trigSparseGrid_congr_sparseGridNodes2 N f (∑ z : sparseGridNodes2 N, f z.val • E z)
    (fun x hx => (he x hx).symm)
  change T f = T (∑ z : sparseGridNodes2 N, f z.val • E z) at h
  simp only [map_sum, map_smul] at h
  exact h

private theorem trigSparseGridContinuous_eq_sum (N : ℕ) (f : C(X, ℂ)) :
    trigSparseGridContinuous N f = ∑ z : sparseGridNodes2 N, f z.val • trigSampleBasis N z := by
  ext x
  simpa only [trigSparseGridContinuous, ContinuousMap.coe_mk,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, Finset.sum_apply, Pi.smul_apply] using
    congrFun (trigSparseGrid_eq_sampleBasis N f) x

/-- The trigonometric interpolant is continuous in the torus coordinates
for any input sample data. -/
theorem trigSparseGrid_continuous_forall_two (N : ℕ) (f : X → ℂ) : Continuous (trigSparseGrid N f) := by
  rw [trigSparseGrid_eq_sampleBasis]
  have he : (∑ z : sparseGridNodes2 N, f z.val • (trigSampleBasis N z : X → ℂ)) =
      fun x => ∑ z : sparseGridNodes2 N, f z.val • trigSampleBasis N z x := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [he]
  exact continuous_finsetSum _ (fun z _ => (continuous_const (y := f z.val)).smul (trigSampleBasis N z).continuous)

/-- Fixed-level interpolation is continuous in the uniform topology. -/
theorem continuous_trigSparseGridContinuous (N : ℕ) : Continuous (trigSparseGridContinuous N) := by
  rw [show (trigSparseGridContinuous N) = fun f => ∑ z : sparseGridNodes2 N, f z.val • trigSampleBasis N z by
    funext f; exact trigSparseGridContinuous_eq_sum N f]
  apply continuous_finsetSum
  intro z _
  have he : Continuous (fun f : C(X, ℂ) => f z.val) := continuous_eval_const z.val
  have hz : Continuous (fun _ : C(X, ℂ) => trigSampleBasis N z) := continuous_const
  exact he.smul hz

/-- The explicit constant of the Hilbert-space trigonometric recovery bound. -/
noncomputable def trigHilbertResidualConst (r s : ℝ) (L : ℕ) : ℝ≥0∞ :=
  (2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
    (((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ^ 2)

theorem trigHilbertResidualConst_ne_top {r s : ℝ} (hr : 1 / 2 < r) (hs : 0 < s) (hs1 : s < 1)
    (L : ℕ) (hL : r - 1 / 2 < L) : trigHilbertResidualConst r s L ≠ ∞ :=
  ENNReal.mul_ne_top (trig_synthesis_const_ne_top 2 hs hs1)
    (ENNReal.pow_ne_top (trig_P2_analysis_const_ne_top r L hr hL))

/-- Proposition 24 for the exact trigonometric sampling operator at `p=2`,
valid on the full mixed Sobolev class of continuous representatives. -/
theorem trigHilbertResidualBound {r s : ℝ} (hr : 1 / 2 < r) (hs : 0 < s) (hrs : s ≤ r) (L : ℕ) :
    TrigResidualBoundAt (d := 2) 2 r s (trigHilbertResidualConst r s L) trigSparseGrid := by
  intro N f hf
  let e := (finTwoArrowEquiv ℕ).trans Nat.pairEquiv
  let K (m : ℕ) := (Finset.range m).image e.symm
  let U (g : C(X, ℂ)) := g - trigSparseGridContinuous N g
  let B := trigHilbertResidualConst r s L * recoveryDecay (r - s) N * mixedSobolevNorm 2 r f
  have hK : Tendsto K atTop atTop :=
    (tendsto_finset_image_atTop_atTop e.left_inv).comp tendsto_finset_range
  have hf' : Tendsto (fun m => fourierLevelPolynomial (K m) f) atTop (𝓝 f) :=
    (tendsto_fourierLevelPolynomial 2 r (by norm_num) (by simpa using hr) f hf).comp hK
  have hU : Continuous U := continuous_id.sub (continuous_trigSparseGridContinuous N)
  let T := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure X) ℂ
  have hlim : Tendsto (fun m => T (U (fourierLevelPolynomial (K m) f))) atTop (𝓝 (T (U f))) :=
    ((T.continuous.comp hU).tendsto f).comp hf'
  have hF (m : ℕ) : mixedSobolevNorm 2 s (T (U (fourierLevelPolynomial (K m) f))) ≤ B := by
    rw [mixedSobolevNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _)]
    let c := fun _ : Fin 2 → ℕ => UnitAddTorus.mFourierCoeff f
    have hb := trigBandPolynomial_sparseGrid_recovery_unconditional N (K m) c r s hr.le hs.le hrs L
    have hc := mixedSobolevNorm_fourierLevelPolynomial_le 2 r (by norm_num) (K m) f
    have hd : ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * (N + 1))) ≤ recoveryDecay (r - s) N := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
    change mixedSobolevNorm 2 s (fun x => trigBandPolynomial (K m) c x -
      trigSparseGrid N (trigBandPolynomial (K m) c) x) ≤ B
    refine hb.trans ?_
    unfold B trigHilbertResidualConst
    calc
      _ = ((2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
          ((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ^ 2) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * (N + 1))) * mixedSobolevNorm 2 r (fourierLevelPolynomial (K m) f) := by
        change _ = _
        ac_rfl
      _ ≤ _ := mul_le_mul_left (mul_le_mul_right hd _) _ |>.trans ?_
    exact mul_le_mul_right hc _
  have h := mixedSobolevNorm_two_le_of_tendsto s _ _ hlim B hF
  rw [mixedSobolevNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _)] at h
  exact h

end SparseGridCertificate
