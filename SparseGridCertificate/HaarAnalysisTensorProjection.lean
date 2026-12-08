import SparseGridCertificate.HaarAnalysisTensorSquare
import SparseGridCertificate.HaarAnalysisL2
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

open MeasureTheory
open scoped ENNReal unitInterval Topology InnerProductSpace

namespace SparseGridCertificate
set_option maxHeartbeats 1000000
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Composition of second-coordinate lifts is the lift of the composition. -/
theorem liftSecond_comp (hp : p ≠ ∞)
    (L M : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftSecond hp L (liftSecond hp M f) = liftSecond hp (L.comp M) f := by
  simp only [liftSecond, LinearIsometryEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.compLpL_compLpL]

/-- Composition of first-coordinate lifts is the lift of the composition. -/
theorem liftFirst_comp (hp : p ≠ ∞)
    (L M : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftFirst hp L (liftFirst hp M f) = liftFirst hp (L.comp M) f := by
  simp only [liftFirst, LinearIsometryEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.compLpL_compLpL]

/-- First-coordinate Haar blocks are mutually disjoint projections. -/
theorem liftFirst_haarBlock_comp (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftFirst hp (haarBlock j) (liftFirst hp (haarBlock k) f) =
      if j = k then liftFirst hp (haarBlock k) f else 0 := by
  rw [liftFirst_comp]
  have h : (haarBlock (𝕜 := 𝕜) (p := p) j).comp (haarBlock k) =
      if j = k then haarBlock k else 0 := by
    apply ContinuousLinearMap.ext
    intro x
    by_cases hjk : j = k <;> simp [haarBlock_apply_haarBlock, hjk]
  rw [h]
  split_ifs <;> simp [liftFirst]

/-- Second-coordinate Haar blocks are mutually disjoint projections. -/
theorem liftSecond_haarBlock_comp (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    haarBlockSecond hp j (haarBlockSecond hp k f) =
      if j = k then haarBlockSecond hp k f else 0 := by
  unfold haarBlockSecond
  rw [liftSecond_comp]
  have h : (haarBlock (𝕜 := 𝕜) (p := p) j).comp (haarBlock k) =
      if j = k then haarBlock k else 0 := by
    apply ContinuousLinearMap.ext
    intro x
    by_cases hjk : j = k <;> simp [haarBlock_apply_haarBlock, hjk]
  rw [h]
  split_ifs <;> simp [liftSecond]


/-- Applying an operator to the inner factor of an elementary Lp tensor. -/
theorem compLpL_toSpanSingleton (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (a b : Lp 𝕜 p (volume : Measure I)) :
    L.compLpL p (volume : Measure I) ((ContinuousLinearMap.toSpanSingleton 𝕜 b).compLp a) =
      (ContinuousLinearMap.toSpanSingleton 𝕜 (L b)).compLp a := by
  change L.compLp ((ContinuousLinearMap.toSpanSingleton 𝕜 b).compLp a) = _
  rw [ContinuousLinearMap.compLp_compLp]
  congr 1
  ext c
  simp

/-- Swapping the factors interchanges elementary Lp tensors. -/
theorem lpLpComm_tensor (hp : p ≠ ∞) (a b : Lp 𝕜 p (volume : Measure I)) :
    TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
      ((ContinuousLinearMap.toSpanSingleton 𝕜 b).compLp a) =
        (ContinuousLinearMap.toSpanSingleton 𝕜 a).compLp b := by
  simpa only [TauCeti.lpLpComm_apply] using
    TauCeti.minkowskiContraction_toSpanSingleton_compLp (𝕜 := 𝕜) (μ := (volume : Measure I))
      (ν := (volume : Measure I)) (p := p) (q := p) le_rfl hp a b


/-- The two coordinate operators commute on the iterated Lp space. -/
theorem iterated_coordinate_comm (hp : p ≠ ∞)
    (L M : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (u : Lp (Lp 𝕜 p (volume : Measure I)) p (volume : Measure I)) :
    (TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp).symm
      (L.compLpL p (volume : Measure I)
        (TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
          (M.compLpL p (volume : Measure I) u))) =
    M.compLpL p (volume : Measure I)
      ((TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp).symm
        (L.compLpL p (volume : Measure I)
          (TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp u))) := by
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
  let A := S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ((L.compLpL p volume).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
  let B := M.compLpL p (volume : Measure I)
  have hA (a b : Lp 𝕜 p (volume : Measure I)) :
      A ((ContinuousLinearMap.toSpanSingleton 𝕜 b).compLp a) =
        (ContinuousLinearMap.toSpanSingleton 𝕜 b).compLp (L a) := by
    change S.symm (L.compLpL p volume (S ((ContinuousLinearMap.toSpanSingleton 𝕜 b).compLp a))) = _
    rw [lpLpComm_tensor hp, compLpL_toSpanSingleton]
    rw [TauCeti.lpLpComm_symm, lpLpComm_tensor hp]
  have hB (a b : Lp 𝕜 p (volume : Measure I)) :
      B ((ContinuousLinearMap.toSpanSingleton 𝕜 b).compLp a) =
        (ContinuousLinearMap.toSpanSingleton 𝕜 (M b)).compLp a := compLpL_toSpanSingleton M a b
  have hAB : A.comp B = B.comp A := by
    apply TauCeti.continuousLinearMap_ext_indicatorConstLp_indicatorConstLp hp hp
    intro U V hU hV hμU hμV c
    let a : Lp 𝕜 p (volume : Measure I) := indicatorConstLp p hU hμU (1 : 𝕜)
    let b : Lp 𝕜 p (volume : Measure I) := indicatorConstLp p hV hμV c
    have he : (ContinuousLinearMap.toSpanSingleton 𝕜 b).compLp a =
        indicatorConstLp p hU hμU (indicatorConstLp p hV hμV c) := by
      simp [a, b]
    rw [← he]
    simp only [ContinuousLinearMap.comp_apply, hA, hB]
  exact congrArg (fun T => T u) hAB


/-- Operators lifted to different coordinates commute. -/
theorem liftFirst_liftSecond_comm (hp : p ≠ ∞)
    (L M : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftFirst hp L (liftSecond hp M f) = liftSecond hp M (liftFirst hp L f) := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  apply E.injective
  dsimp only [E]
  simp only [liftFirst, liftSecond, LinearIsometryEquiv.apply_symm_apply]
  exact iterated_coordinate_comm hp L M (E f)

/-- Distinct rectangular tensor Haar levels are disjoint projections. -/
theorem tensorHaarBlock_comp (hp : p ≠ ∞) (j k l m : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    tensorHaarBlock hp j k (tensorHaarBlock hp l m f) =
      if j = l ∧ k = m then tensorHaarBlock hp l m f else 0 := by
  unfold tensorHaarBlock haarBlockSecond
  rw [← liftFirst_liftSecond_comm hp (haarBlock l) (haarBlock k)]
  rw [liftFirst_haarBlock_comp, liftSecond_comp]
  have h : (haarBlock (𝕜 := 𝕜) (p := p) k).comp (haarBlock m) =
      if k = m then haarBlock m else 0 := by
    apply ContinuousLinearMap.ext
    intro x
    by_cases hkm : k = m <;> simp [haarBlock_apply_haarBlock, hkm]
  rw [h]
  by_cases hj : j = l <;> by_cases hk : k = m <;>
    simp [hj, hk, liftFirst, liftSecond]


/-- A self-adjoint operator remains self-adjoint after its L² lift. -/
theorem inner_compLpL_left_eq_right
    (L : Lp 𝕜 2 (volume : Measure I) →L[𝕜] Lp 𝕜 2 (volume : Measure I))
    (hL : ∀ a b, ⟪L a, b⟫_𝕜 = ⟪a, L b⟫_𝕜)
    (u v : Lp (Lp 𝕜 2 (volume : Measure I)) 2 (volume : Measure I)) :
    ⟪L.compLpL 2 (volume : Measure I) u, v⟫_𝕜 =
      ⟪u, L.compLpL 2 (volume : Measure I) v⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL u, L.coeFn_compLpL v] with x hx hy
  rw [hx, hy, hL]

/-- The second-coordinate Haar blocks are self-adjoint on the square. -/
theorem inner_haarBlockSecond_left_eq_right (j : ℕ)
    (f g : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))) :
    ⟪haarBlockSecond (by norm_num) j f, g⟫_𝕜 =
      ⟪f, haarBlockSecond (by norm_num) j g⟫_𝕜 := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) (p := 2) (by norm_num)
  rw [← E.inner_map_map (haarBlockSecond (by norm_num) j f) g,
    ← E.inner_map_map f (haarBlockSecond (by norm_num) j g)]
  dsimp only [E, haarBlockSecond, liftSecond]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact inner_compLpL_left_eq_right (haarBlock j) (inner_haarBlock_left_eq_right j) _ _

/-- The first-coordinate Haar blocks are self-adjoint on the square. -/
theorem inner_haarBlockFirst_left_eq_right (j : ℕ)
    (f g : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))) :
    ⟪liftFirst (by norm_num) (haarBlock j) f, g⟫_𝕜 =
      ⟪f, liftFirst (by norm_num) (haarBlock j) g⟫_𝕜 := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) (p := 2) (by norm_num)
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) 2 (by norm_num)
  rw [← E.inner_map_map (liftFirst (by norm_num) (haarBlock j) f) g,
    ← E.inner_map_map f (liftFirst (by norm_num) (haarBlock j) g)]
  rw [← S.inner_map_map (E (liftFirst (by norm_num) (haarBlock j) f)) (E g),
    ← S.inner_map_map (E f) (E (liftFirst (by norm_num) (haarBlock j) g))]
  dsimp only [E, S, liftFirst]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact inner_compLpL_left_eq_right (haarBlock j) (inner_haarBlock_left_eq_right j) _ _

/-- Tensor Haar blocks are self-adjoint on the square. -/
theorem inner_tensorHaarBlock_left_eq_right (j k : ℕ)
    (f g : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))) :
    ⟪tensorHaarBlock (by norm_num) j k f, g⟫_𝕜 =
      ⟪f, tensorHaarBlock (by norm_num) j k g⟫_𝕜 := by
  unfold tensorHaarBlock
  rw [inner_haarBlockFirst_left_eq_right, inner_haarBlockSecond_left_eq_right]
  unfold haarBlockSecond
  rw [← liftFirst_liftSecond_comm]


/-- Dyadic averages converge strongly after lifting to an iterated Lp space. -/
theorem tendsto_compLpL_dyadicAverage (hp : p ≠ ∞)
    (u : Lp (Lp 𝕜 p (volume : Measure I)) p (volume : Measure I)) :
    Filter.Tendsto (fun n => (dyadicAverage (𝕜 := 𝕜) (p := p) n).compLpL p
      (volume : Measure I) u) Filter.atTop (𝓝 u) := by
  let us : ℕ → I → Lp 𝕜 p (volume : Measure I) := fun n x => dyadicAverage n (u x)
  have hcoe (n : ℕ) : ⇑((dyadicAverage (𝕜 := 𝕜) (p := p) n).compLpL p (volume : Measure I) u) =ᵐ[volume] us n := by
    exact (dyadicAverage (𝕜 := 𝕜) (p := p) n).coeFn_compLpL u
  have hus (n : ℕ) : MemLp (us n) p (volume : Measure I) :=
    (Lp.memLp ((dyadicAverage (𝕜 := 𝕜) (p := p) n).compLpL p volume u)).ae_eq (hcoe n)
  have hle (n : ℕ) : ∀ᵐ x ∂(volume : Measure I), ‖us n x‖ ≤ ‖u x‖ :=
    Filter.Eventually.of_forall (fun x => norm_dyadicAverage_apply_le n (u x))
  have hlim : ∀ᵐ x ∂(volume : Measure I),
      Filter.Tendsto (fun n => us n x) Filter.atTop (𝓝 (u x)) :=
    Filter.Eventually.of_forall (fun x => tendsto_dyadicAverage hp (u x))
  have h := TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp hus
    (v := u) (u := fun x => u x) Filter.EventuallyEq.rfl hle hlim
  have he (n : ℕ) : (hus n).toLp (us n) =
      (dyadicAverage (𝕜 := 𝕜) (p := p) n).compLpL p (volume : Measure I) u := by
    apply Lp.ext
    exact (hus n).coeFn_toLp.trans (hcoe n).symm
  simpa only [he] using h


/-- The dyadic averages lifted to the second coordinate converge strongly. -/
theorem tendsto_liftSecond_dyadicAverage (hp : p ≠ ∞)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Filter.Tendsto (fun n => liftSecond hp (dyadicAverage n) f) Filter.atTop (𝓝 f) := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  have h := E.symm.continuous.continuousAt.tendsto.comp
    (tendsto_compLpL_dyadicAverage hp (E f))
  simpa [E, liftSecond, Function.comp_def] using h

/-- The dyadic averages lifted to the first coordinate converge strongly. -/
theorem tendsto_liftFirst_dyadicAverage (hp : p ≠ ∞)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Filter.Tendsto (fun n => liftFirst hp (dyadicAverage n) f) Filter.atTop (𝓝 f) := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
  change Filter.Tendsto (fun n => E.symm (S.symm ((dyadicAverage (𝕜 := 𝕜) (p := p) n).compLpL p (volume : Measure I) (S (E f))))) Filter.atTop (𝓝 f)
  have h := (E.symm.continuous.comp S.symm.continuous).continuousAt.tendsto.comp
    (tendsto_compLpL_dyadicAverage hp (S (E f)))
  change Filter.Tendsto (fun n => E.symm (S.symm ((dyadicAverage (𝕜 := 𝕜) (p := p) n).compLpL p (volume : Measure I) (S (E f)))))
    Filter.atTop (𝓝 (E.symm (S.symm (S (E f))))) at h
  simp only [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

/-- Rectangular dyadic averages converge strongly to the original function. -/
theorem tendsto_tensorDyadicAverage (hp : p ≠ ∞)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Filter.Tendsto (fun n => liftFirst hp (dyadicAverage n)
      (liftSecond hp (dyadicAverage n) f)) Filter.atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_liftFirst_dyadicAverage hp f).sub_const f |>.norm
  have h2 := (tendsto_liftSecond_dyadicAverage hp f).sub_const f |>.norm
  have hs : Filter.Tendsto (fun n => ‖liftSecond hp (dyadicAverage n) f - f‖ +
      ‖liftFirst hp (dyadicAverage n) f - f‖) Filter.atTop (𝓝 0) := by
    simpa using h2.add h1
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hs
  calc
    ‖liftFirst hp (dyadicAverage n) (liftSecond hp (dyadicAverage n) f) - f‖ ≤
        ‖liftFirst hp (dyadicAverage n) (liftSecond hp (dyadicAverage n) f) -
          liftFirst hp (dyadicAverage n) f‖ + ‖liftFirst hp (dyadicAverage n) f - f‖ :=
      by
        simpa only [dist_eq_norm] using (dist_triangle
          (liftFirst hp (dyadicAverage n) (liftSecond hp (dyadicAverage n) f))
          (liftFirst hp (dyadicAverage n) f) f)
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      have hn := norm_dyadicAverage_le (𝕜 := 𝕜) (p := p) n
      have h := (norm_liftFirst_le hp (dyadicAverage n)
        (liftSecond hp (dyadicAverage n) f - f)).trans (by
        simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg _))
      simpa only [liftFirst, map_sub] using h


/-- The all-positive finite Haar sign transform is the dyadic average. -/
theorem signedHaarLevels_one (N : ℕ) :
    signedHaarLevels (𝕜 := 𝕜) (p := p) (fun _ => 1) N = dyadicAverage N := by
  apply ContinuousLinearMap.ext
  intro f
  simpa [signedHaarLevels] using sum_haarBlock_apply N f

/-- The rectangular sum of tensor Haar levels equals the two-coordinate
dyadic average. -/
theorem sum_tensorHaarBlock_range (hp : p ≠ ∞) (N : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      tensorHaarBlock hp j k f) =
    liftFirst hp (dyadicAverage N) (liftSecond hp (dyadicAverage N) f) := by
  have h1 := liftFirst_signedHaarLevels hp (fun _ => 1) N
    (liftSecond hp (dyadicAverage N) f)
  have h2 := liftSecond_signedHaarLevels hp (fun _ => 1) N f
  simp only [map_one, one_smul, signedHaarLevels_one] at h1 h2
  rw [h2] at h1
  simp_rw [liftFirst_finset_sum] at h1
  rw [h2, liftFirst_finset_sum]
  simpa only [tensorHaarBlock] using h1.symm

/-- Rectangular partial sums of tensor Haar levels converge strongly in Lp. -/
theorem tendsto_sum_tensorHaarBlock (hp : p ≠ ∞)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Filter.Tendsto (fun N => ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      tensorHaarBlock hp j k f) Filter.atTop (𝓝 f) := by
  simp_rw [sum_tensorHaarBlock_range]
  exact tendsto_tensorDyadicAverage hp f


/-- The first-coordinate lift as a bounded linear operator. -/
def liftFirstL (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I)) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) →L[𝕜]
      Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
  E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((L.compLpL p (volume : Measure I)).comp
        (S.toContinuousLinearEquiv.toContinuousLinearMap.comp E.toContinuousLinearEquiv.toContinuousLinearMap)))

/-- The second-coordinate lift as a bounded linear operator. -/
def liftSecondL (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I)) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) →L[𝕜]
      Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((L.compLpL p (volume : Measure I)).comp E.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Each tensor Haar block as a bounded linear operator. -/
def tensorHaarBlockL (hp : p ≠ ∞) (j k : ℕ) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) →L[𝕜]
      Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  (liftFirstL hp (haarBlock j)).comp (liftSecondL hp (haarBlock k))

@[simp] theorem tensorHaarBlockL_apply (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    tensorHaarBlockL hp j k f = tensorHaarBlock hp j k f := rfl


/-- Duality reduces the reverse tensor square estimate on L² classes to the
upper square estimate at the Hölder-conjugate exponent. -/
theorem eLpNorm_le_tensorHaarSquare_of_dual_bound {r q : ℝ≥0∞}
    [r.HolderConjugate q] {C : ℝ≥0∞}
    (hC : ∀ g : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I)),
      eLpNorm (fun x => (∑' u : ℕ × ℕ,
        ‖tensorHaarBlock (by norm_num) u.2 u.1 g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q
        ((volume : Measure I).prod (volume : Measure I)) ≤ C * eLpNorm g q ((volume : Measure I).prod (volume : Measure I)))
    (f : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm f r ((volume : Measure I).prod (volume : Measure I)) ≤ C *
      eLpNorm (fun x => (∑' u : ℕ × ℕ,
        ‖tensorHaarBlock (by norm_num) u.2 u.1 f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) r ((volume : Measure I).prod (volume : Measure I)) := by
  let B : ℕ × ℕ → Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I)) →L[𝕜]
      Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I)) :=
    fun u => tensorHaarBlockL (by norm_num) u.2 u.1
  have hWL (i : ℕ × ℕ) : ({i} : Finset (ℕ × ℕ)).card ≤ 1 := by simp
  have hWL' (s : Finset (ℕ × ℕ)) (k : ℕ × ℕ) :
      (s.filter (fun i => k ∈ ({i} : Finset (ℕ × ℕ)))).card ≤ 1 := by
    have hs : s.filter (fun i => k ∈ ({i} : Finset (ℕ × ℕ))) ⊆ {k} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      exact hi.2.symm
    exact (Finset.card_le_card hs).trans (by simp)
  have hW (i : ℕ × ℕ) (u v : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))) :
      ⟪B i u, v⟫_𝕜 = ∑ k ∈ ({i} : Finset (ℕ × ℕ)), ⟪B i u, B k v⟫_𝕜 := by
    simp only [Finset.sum_singleton, B, tensorHaarBlockL_apply]
    rw [inner_tensorHaarBlock_left_eq_right]
    symm
    simpa [tensorHaarBlock_comp] using
      inner_tensorHaarBlock_left_eq_right i.2 i.1 u (tensorHaarBlock (by norm_num) i.2 i.1 v)
  let t : ℕ → Finset (ℕ × ℕ) := fun N =>
    (Finset.range (N + 1)).product (Finset.range (N + 1))
  have he (N : ℕ) : (∑ i ∈ t N, B i f) =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        tensorHaarBlock (p := 2) (by norm_num) j k f := by
    change (∑ i ∈ (Finset.range (N + 1)).product (Finset.range (N + 1)),
      tensorHaarBlock (p := 2) (by norm_num) i.2 i.1 f) = _
    rw [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_comm]
  have ht : Filter.Tendsto (fun N => ∑ i ∈ t N, B i f) Filter.atTop (𝓝 f) := by
    simp_rw [he]
    exact tendsto_sum_tensorHaarBlock (p := 2) (by norm_num) f
  have h := TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow (p := r) (q := q)
    B (fun i => {i}) (L := 1) hWL hWL' hW (by simpa only [B, tensorHaarBlockL_apply] using hC)
    (f := f) t ht
  simpa only [Nat.cast_one, one_mul, B, tensorHaarBlockL_apply] using h


/-- The reverse tensor Haar square estimate in L², with an explicit constant. -/
theorem eLpNorm_le_tensorHaarSquare_two
    (f : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm f 2 ((volume : Measure I).prod (volume : Measure I)) ≤
      36 * eLpNorm (fun x => (∑' u : ℕ × ℕ,
        ‖tensorHaarBlock (p := 2) (by norm_num) u.2 u.1 f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2
        ((volume : Measure I).prod (volume : Measure I)) := by
  apply eLpNorm_le_tensorHaarSquare_of_dual_bound (r := 2) (q := 2) (C := 36) _ f
  intro g
  have h := eLpNorm_tensorHaarSquare_tsum_le (p := 2) (by norm_num) (by norm_num) g
  norm_num at h
  simpa only [Lp.eNorm_def, ← mul_assoc, show (9 : ℝ≥0∞) * 4 = 36 by norm_num, one_div] using h

end
end SparseGridCertificate
