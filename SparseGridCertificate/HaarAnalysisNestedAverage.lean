import SparseGridCertificate.HaarAnalysisPointwiseCell

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- Two lifted Lp dyadic averages are the nested pointwise cell averages
of any integrable representative. -/
theorem tensorDyadicAverage_ae_ae_intervalCellValue {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    {g : I × I → 𝕜} (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage k) f) (x, y) =
        intervalCellValue j (fun u => intervalCellValue k (fun v => g (u, v)) y) x := by
  have hg : Integrable g ((volume : Measure I).prod (volume : Measure I)) :=
    ((Lp.memLp f).integrable Fact.out).congr hfg
  filter_upwards [tensorDyadicAverage_ae_ae hp j k f] with y hy
  filter_upwards [hy] with x hx
  rw [hx]
  rw [average_congr (ae_restrict_of_ae hfg)]
  unfold intervalCellValue
  exact (setAverage_setAverage_prod _ _ hg).symm

end
end SparseGridCertificate

namespace SparseGridCertificate
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem compLpL_sub (L M : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I)) :
    (L - M).compLpL p (volume : Measure I) =
      L.compLpL p (volume : Measure I) - M.compLpL p (volume : Measure I) := by
  rw [sub_eq_add_neg, ContinuousLinearMap.add_compLpL]
  have hn : (-M).compLpL p (volume : Measure I) = - M.compLpL p (volume : Measure I) := by
    have H := ContinuousLinearMap.smul_compLpL (𝕜'' := ℝ) (p := p)
      (μ := (volume : Measure I)) (-1 : ℝ) M
    rw [neg_one_smul] at H
    convert H using 1
    ext x
    simp
  rw [hn, sub_eq_add_neg]

private theorem liftFirst_op_sub (hp : p ≠ ∞)
    (L M : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftFirst hp (L - M) f = liftFirst hp L f - liftFirst hp M f := by
  simp [liftFirst, compLpL_sub]

private theorem liftSecond_op_sub (hp : p ≠ ∞)
    (L M : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftSecond hp (L - M) f = liftSecond hp L f - liftSecond hp M f := by
  simp [liftSecond, compLpL_sub]

/-- The positive-positive tensor Haar projection is the mixed difference of
four lifted dyadic averages. -/
theorem tensorHaarBlock_succ_succ_eq (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    tensorHaarBlock hp (j + 1) (k + 1) f =
      (liftFirst hp (dyadicAverage (j + 1)) (liftSecond hp (dyadicAverage (k + 1)) f) -
       liftFirst hp (dyadicAverage (j + 1)) (liftSecond hp (dyadicAverage k) f)) -
      (liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage (k + 1)) f) -
       liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage k) f)) := by
  change liftFirst hp (dyadicAverage (j + 1) - dyadicAverage j)
    (liftSecond hp (dyadicAverage (k + 1) - dyadicAverage k) f) = _
  rw [liftSecond_op_sub, liftFirst_op_sub]
  simp only [liftFirst, map_sub]

/-- The positive-zero tensor Haar projection is a first-coordinate difference. -/
theorem tensorHaarBlock_succ_zero_eq (hp : p ≠ ∞) (j : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    tensorHaarBlock hp (j + 1) 0 f =
      liftFirst hp (dyadicAverage (j + 1)) (liftSecond hp (dyadicAverage 0) f) -
      liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage 0) f) := by
  simp [tensorHaarBlock, haarBlockSecond, haarBlock, liftFirst_op_sub]

/-- The zero-positive tensor Haar projection is a second-coordinate difference. -/
theorem tensorHaarBlock_zero_succ_eq (hp : p ≠ ∞) (k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    tensorHaarBlock hp 0 (k + 1) f =
      liftFirst hp (dyadicAverage 0) (liftSecond hp (dyadicAverage (k + 1)) f) -
      liftFirst hp (dyadicAverage 0) (liftSecond hp (dyadicAverage k) f) := by
  simp [tensorHaarBlock, haarBlockSecond, haarBlock, liftSecond_op_sub, liftFirst, map_sub]

private theorem lp_sub_ae_ae (A B : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      (A - B) (x, y) = A (x, y) - B (x, y) := by
  have h := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Lp.coeFn_sub A B)
  simpa only [Function.comp_def, Prod.swap_prod_mk, Pi.sub_apply] using Measure.ae_ae_of_ae_prod h

/-- At positive levels the tensor Haar projection is the mixed difference
of the four pointwise nested cell averages of its representative. -/
theorem tensorHaarBlock_succ_succ_ae_ae (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    {g : I × I → 𝕜} (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      tensorHaarBlock hp (j + 1) (k + 1) f (x, y) =
        (intervalCellValue (j + 1) (fun u => intervalCellValue (k + 1) (fun v => g (u, v)) y) x -
         intervalCellValue (j + 1) (fun u => intervalCellValue k (fun v => g (u, v)) y) x) -
        (intervalCellValue j (fun u => intervalCellValue (k + 1) (fun v => g (u, v)) y) x -
         intervalCellValue j (fun u => intervalCellValue k (fun v => g (u, v)) y) x) := by
  let A (j k : ℕ) := liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage k) f)
  have he : tensorHaarBlock hp (j + 1) (k + 1) f =
      (A (j + 1) (k + 1) - A (j + 1) k) - (A j (k + 1) - A j k) :=
    tensorHaarBlock_succ_succ_eq hp j k f
  have h11 := tensorDyadicAverage_ae_ae_intervalCellValue hp (j + 1) (k + 1) f hfg
  have h10 := tensorDyadicAverage_ae_ae_intervalCellValue hp (j + 1) k f hfg
  have h01 := tensorDyadicAverage_ae_ae_intervalCellValue hp j (k + 1) f hfg
  have h00 := tensorDyadicAverage_ae_ae_intervalCellValue hp j k f hfg
  filter_upwards [h11, h10, h01, h00,
    lp_sub_ae_ae (A (j + 1) (k + 1)) (A (j + 1) k),
    lp_sub_ae_ae (A j (k + 1)) (A j k),
    lp_sub_ae_ae (A (j + 1) (k + 1) - A (j + 1) k) (A j (k + 1) - A j k)]
    with y h11 h10 h01 h00 hs1 hs2 hs
  filter_upwards [h11, h10, h01, h00, hs1, hs2, hs] with x h11 h10 h01 h00 hs1 hs2 hs
  rw [he, hs, hs1, hs2]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) h11 h10) (congrArg₂ (· - ·) h01 h00)

/-- The positive-zero tensor block has the corresponding nested cell formula. -/
theorem tensorHaarBlock_succ_zero_ae_ae (hp : p ≠ ∞) (j : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    {g : I × I → 𝕜} (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      tensorHaarBlock hp (j + 1) 0 f (x, y) =
        intervalCellValue (j + 1) (fun u => intervalCellValue 0 (fun v => g (u, v)) y) x -
        intervalCellValue j (fun u => intervalCellValue 0 (fun v => g (u, v)) y) x := by
  let A (j k : ℕ) := liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage k) f)
  have he : tensorHaarBlock hp (j + 1) 0 f = A (j + 1) 0 - A j 0 :=
    tensorHaarBlock_succ_zero_eq hp j f
  have h1 := tensorDyadicAverage_ae_ae_intervalCellValue hp (j + 1) 0 f hfg
  have h0 := tensorDyadicAverage_ae_ae_intervalCellValue hp j 0 f hfg
  filter_upwards [h1, h0, lp_sub_ae_ae (A (j + 1) 0) (A j 0)] with y h1 h0 hs
  filter_upwards [h1, h0, hs] with x h1 h0 hs
  rw [he, hs, h1, h0]

/-- The zero-positive tensor block has the corresponding nested cell formula. -/
theorem tensorHaarBlock_zero_succ_ae_ae (hp : p ≠ ∞) (k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    {g : I × I → 𝕜} (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      tensorHaarBlock hp 0 (k + 1) f (x, y) =
        intervalCellValue 0 (fun u => intervalCellValue (k + 1) (fun v => g (u, v)) y) x -
        intervalCellValue 0 (fun u => intervalCellValue k (fun v => g (u, v)) y) x := by
  let A (j k : ℕ) := liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage k) f)
  have he : tensorHaarBlock hp 0 (k + 1) f = A 0 (k + 1) - A 0 k :=
    tensorHaarBlock_zero_succ_eq hp k f
  have h1 := tensorDyadicAverage_ae_ae_intervalCellValue hp 0 (k + 1) f hfg
  have h0 := tensorDyadicAverage_ae_ae_intervalCellValue hp 0 k f hfg
  filter_upwards [h1, h0, lp_sub_ae_ae (A 0 (k + 1)) (A 0 k)] with y h1 h0 hs
  filter_upwards [h1, h0, hs] with x h1 h0 hs
  rw [he, hs, h1, h0]

/-- The zero-zero tensor block is the nested cell average. -/
theorem tensorHaarBlock_zero_zero_ae_ae (hp : p ≠ ∞)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    {g : I × I → 𝕜} (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      tensorHaarBlock hp 0 0 f (x, y) =
        intervalCellValue 0 (fun u => intervalCellValue 0 (fun v => g (u, v)) y) x := by
  exact tensorDyadicAverage_ae_ae_intervalCellValue hp 0 0 f hfg

private theorem intervalCellValue_sub (j : ℕ) {u v : I → 𝕜}
    (hu : Integrable u (volume : Measure I)) (hv : Integrable v (volume : Measure I)) (x : I) :
    intervalCellValue j (fun z => u z - v z) x = intervalCellValue j u x - intervalCellValue j v x := by
  unfold intervalCellValue
  simpa only [Pi.sub_apply] using setAverage_sub hu.integrableOn hv.integrableOn

/-- The actual Lp tensor Haar block equals the nested pointwise Haar cell
representative when the outer cell-average sections are integrable. -/
theorem tensorHaarBlock_ae_ae_intervalHaarCellValue (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    {g : I × I → 𝕜} (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g)
    (houter : ∀ᵐ y ∂(volume : Measure I), ∀ l,
      Integrable (fun u => intervalCellValue l (fun v => g (u, v)) y) (volume : Measure I)) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      tensorHaarBlock hp j k f (x, y) =
        intervalHaarCellValue j (fun u => intervalHaarCellValue k (fun v => g (u, v)) y) x := by
  cases j with
  | zero =>
    cases k with
    | zero => exact tensorHaarBlock_zero_zero_ae_ae hp f hfg
    | succ k =>
      filter_upwards [tensorHaarBlock_zero_succ_ae_ae hp k f hfg, houter] with y hy ho
      filter_upwards [hy] with x hx
      rw [hx]
      change _ = intervalCellValue 0 (fun u => intervalCellValue (k + 1) (fun v => g (u, v)) y -
        intervalCellValue k (fun v => g (u, v)) y) x
      exact (intervalCellValue_sub 0 (ho (k + 1)) (ho k) x).symm
  | succ j =>
    cases k with
    | zero => exact tensorHaarBlock_succ_zero_ae_ae hp j f hfg
    | succ k =>
      filter_upwards [tensorHaarBlock_succ_succ_ae_ae hp j k f hfg, houter] with y hy ho
      filter_upwards [hy] with x hx
      rw [hx]
      change _ = intervalCellValue (j + 1) (fun u => intervalCellValue (k + 1) (fun v => g (u, v)) y -
        intervalCellValue k (fun v => g (u, v)) y) x -
        intervalCellValue j (fun u => intervalCellValue (k + 1) (fun v => g (u, v)) y -
        intervalCellValue k (fun v => g (u, v)) y) x
      rw [intervalCellValue_sub (j + 1) (ho (k + 1)) (ho k) x,
        intervalCellValue_sub j (ho (k + 1)) (ho k) x]

end
end SparseGridCertificate
