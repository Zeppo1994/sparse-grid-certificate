import SparseGridCertificate.TrigAlias
import SparseGridCertificate.TrigP2Analysis
import SparseGridCertificate.TrigSynthesis
import SparseGridCertificate.TrigBandComponents
import SparseGridCertificate.FourierParseval
import TauCeti.MeasureTheory.Function.Lp.Curry

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

/-- The hierarchy difference after projection to one sharp Fourier band,
packaged as a bounded finite-rank L² operator for tensorization. -/
noncomputable def trigBandAnalysisCLM (j k : ℕ) :
    Lp ℂ 2 (volume : Measure UnitAddCircle) →L[ℂ] Lp ℂ 2 (volume : Measure UnitAddCircle) :=
  ∑ n ∈ frequencyBand k,
    ((innerSL ℂ) (AddCircle.fourierLp 2 n)).smulRight
      (trigDifferencePolynomialLp j (AddCircle.fourier n))

/-- The finite-rank operator equals application of the actual hierarchy
difference to the finite Fourier block. -/
theorem trigBandAnalysisCLM_apply (j k : ℕ)
    (f : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
    trigBandAnalysisCLM j k f = trigDifferencePolynomialLp j
      (∑ n ∈ frequencyBand k, inner ℂ (AddCircle.fourierLp 2 n) f •
        (AddCircle.fourier n : UnitAddCircle → ℂ)) := by
  simp [trigBandAnalysisCLM, trigDifferencePolynomialLp_sum, trigDifferencePolynomialLp_smul]

/-- Two-level separated input bands are annihilated. -/
theorem trigBandAnalysisCLM_eq_zero (j k : ℕ) (h : k + 2 ≤ j) :
    trigBandAnalysisCLM j k = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [trigBandAnalysisCLM_apply]
  simpa using trigDifferencePolynomialLp_frequencyBand_eq_zero j k
    (fun n => inner ℂ (AddCircle.fourierLp 2 n) f) h

/-- The finite-rank band analysis operator satisfies the geometric `L²`
operator bound needed for coordinatewise tensorization. -/
theorem trigBandAnalysisCLM_norm_le (j k : ℕ) (hjk : j ≤ k + 1) :
    ‖trigBandAnalysisCLM j k‖ ≤ 4 * (2 : ℝ) ^ (((k : ℝ) - j) / 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [trigBandAnalysisCLM_apply]
  let c : ℤ → ℂ := fun n => inner ℂ (AddCircle.fourierLp 2 n) f
  have hq := trigDifference_frequencyBand_l2_geometric j k c hjk
  have hp : ‖trigPolynomialLp (frequencyBand k) c‖ ≤ ‖f‖ := by
    simpa [trigPolynomialLp, c] using
      finiteOrthonormalProjection_norm_le (AddCircle.fourierLp 2)
        (AddCircle.orthonormal_fourier (T := 1)) (frequencyBand k) f
  calc
    _ ≤ (4 * (2 : ℝ) ^ (((k : ℝ) - j) / 2)) *
        ‖trigPolynomialLp (frequencyBand k) c‖ := by simpa [c, mul_assoc] using hq
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- The hierarchy band operator lifted to the second circle coordinate. -/
noncomputable def trigBandLiftSecond (j k : ℕ)
    (f : Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :
    Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) :=
  let E := Lp.curryEquiv ℂ ℂ (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  E.symm ((trigBandAnalysisCLM j k).compLpL 2 (volume : Measure UnitAddCircle) (E f))

/-- The hierarchy band operator lifted to the first circle coordinate. -/
noncomputable def trigBandLiftFirst (j k : ℕ)
    (f : Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :
    Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) :=
  let E := Lp.curryEquiv ℂ ℂ (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  let S := TauCeti.lpLpComm ℂ ℂ (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) 2 (by norm_num)
  E.symm (S.symm ((trigBandAnalysisCLM j k).compLpL 2 (volume : Measure UnitAddCircle) (S (E f))))

/-- Fubini transfers the one-dimensional operator bound to the second coordinate. -/
theorem trigBandLiftSecond_norm_le (j k : ℕ)
    (f : Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :
    ‖trigBandLiftSecond j k f‖ ≤ ‖trigBandAnalysisCLM j k‖ * ‖f‖ := by
  let E := Lp.curryEquiv ℂ ℂ (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  change ‖E.symm ((trigBandAnalysisCLM j k).compLpL 2 (volume : Measure UnitAddCircle) (E f))‖ ≤ _
  rw [E.symm.norm_map]
  calc
    _ ≤ ‖(trigBandAnalysisCLM j k).compLpL 2 (volume : Measure UnitAddCircle)‖ * ‖E f‖ :=
      (trigBandAnalysisCLM j k).compLpL 2 (volume : Measure UnitAddCircle) |>.le_opNorm _
    _ ≤ _ := by
      rw [E.norm_map]
      exact mul_le_mul_of_nonneg_right (trigBandAnalysisCLM j k).norm_compLpL_le (norm_nonneg _)

/-- Fubini transfers the one-dimensional operator bound to the first coordinate. -/
theorem trigBandLiftFirst_norm_le (j k : ℕ)
    (f : Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :
    ‖trigBandLiftFirst j k f‖ ≤ ‖trigBandAnalysisCLM j k‖ * ‖f‖ := by
  let E := Lp.curryEquiv ℂ ℂ (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  let S := TauCeti.lpLpComm ℂ ℂ (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) 2 (by norm_num)
  change ‖E.symm (S.symm ((trigBandAnalysisCLM j k).compLpL 2 (volume : Measure UnitAddCircle) (S (E f))))‖ ≤ _
  rw [E.symm.norm_map, S.symm.norm_map]
  calc
    _ ≤ ‖(trigBandAnalysisCLM j k).compLpL 2 (volume : Measure UnitAddCircle)‖ * ‖S (E f)‖ :=
      (trigBandAnalysisCLM j k).compLpL 2 (volume : Measure UnitAddCircle) |>.le_opNorm _
    _ ≤ _ := by
      rw [S.norm_map, E.norm_map]
      exact mul_le_mul_of_nonneg_right (trigBandAnalysisCLM j k).norm_compLpL_le (norm_nonneg _)

/-- The product of the actual one-dimensional band operators has the product
of their geometric L² bounds on the product torus. -/
theorem trigBandLiftFirst_second_norm_le (j₁ j₂ k₁ k₂ : ℕ)
    (h₁ : j₁ ≤ k₁ + 1) (h₂ : j₂ ≤ k₂ + 1)
    (f : Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :
    ‖trigBandLiftFirst j₁ k₁ (trigBandLiftSecond j₂ k₂ f)‖ ≤
      (4 * (2 : ℝ) ^ (((k₁ : ℝ) - j₁) / 2)) *
      (4 * (2 : ℝ) ^ (((k₂ : ℝ) - j₂) / 2)) * ‖f‖ := by
  calc
    _ ≤ ‖trigBandAnalysisCLM j₁ k₁‖ * ‖trigBandLiftSecond j₂ k₂ f‖ := trigBandLiftFirst_norm_le _ _ _
    _ ≤ (4 * (2 : ℝ) ^ (((k₁ : ℝ) - j₁) / 2)) *
        ((4 * (2 : ℝ) ^ (((k₂ : ℝ) - j₂) / 2)) * ‖f‖) := by
      apply mul_le_mul (trigBandAnalysisCLM_norm_le j₁ k₁ h₁)
        ((trigBandLiftSecond_norm_le j₂ k₂ f).trans
          (mul_le_mul_of_nonneg_right (trigBandAnalysisCLM_norm_le j₂ k₂ h₂) (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- On separated variables the second-coordinate lift applies the actual
one-dimensional analysis operator to the second factor. -/
theorem trigBandLiftSecond_prodMul (j k : ℕ)
    (f g : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
    trigBandLiftSecond j k (Lp.prodMul f g) =
      Lp.prodMul f (trigBandAnalysisCLM j k g) := by
  let E := Lp.curryEquiv ℂ ℂ (volume : Measure UnitAddCircle)
    (volume : Measure UnitAddCircle) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  apply E.injective
  change E (E.symm ((trigBandAnalysisCLM j k).compLpL 2 _ (E (Lp.prodMul f g)))) = _
  rw [E.apply_symm_apply]
  apply Lp.ext
  have h₁ := Lp.curryₗᵢ_prodMul_ae_eq (𝕜 := ℂ) (μ := (volume : Measure UnitAddCircle))
    (ν := (volume : Measure UnitAddCircle)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f g
  have h₂ := Lp.curryₗᵢ_prodMul_ae_eq (𝕜 := ℂ) (μ := (volume : Measure UnitAddCircle))
    (ν := (volume : Measure UnitAddCircle)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f (trigBandAnalysisCLM j k g)
  have h₃ := (trigBandAnalysisCLM j k).coeFn_compLpL (E (Lp.prodMul f g))
  change E (Lp.prodMul f g) =ᵐ[_] _ at h₁
  change E (Lp.prodMul f (trigBandAnalysisCLM j k g)) =ᵐ[_] _ at h₂
  filter_upwards [h₁, h₂, h₃] with x hx hy hz
  rw [hz, hx, hy, map_smul]

/-- Band analysis on a polynomial supported in that band is exactly the
sampled hierarchy difference of its pointwise representative. -/
theorem trigBandAnalysisCLM_polynomial (j k : ℕ) (c : ℤ → ℂ) :
    trigBandAnalysisCLM j k (trigPolynomialLp (frequencyBand k) c) =
      trigDifferencePolynomialLp j
        (∑ n ∈ frequencyBand k, c n • (AddCircle.fourier n : UnitAddCircle → ℂ)) := by
  rw [trigBandAnalysisCLM_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have h : inner ℂ (AddCircle.fourierLp 2 n)
      (trigPolynomialLp (frequencyBand k) c) = c n := by
    simp [trigPolynomialLp, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := 1)), hn]
  rw [h]

/-- The Fubini interchange swaps a separated scalar tensor. -/
theorem trig_curry_swap_prodMul (f g : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
    let E := Lp.curryEquiv ℂ ℂ (volume : Measure UnitAddCircle)
      (volume : Measure UnitAddCircle) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    let S := TauCeti.lpLpComm ℂ ℂ (volume : Measure UnitAddCircle)
      (volume : Measure UnitAddCircle) 2 (by norm_num)
    S (E (Lp.prodMul f g)) = E (Lp.prodMul g f) := by
  dsimp only
  let E := Lp.curryEquiv ℂ ℂ (volume : Measure UnitAddCircle)
    (volume : Measure UnitAddCircle) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have h (u v : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
      E (Lp.prodMul u v) = (ContinuousLinearMap.toSpanSingleton ℂ v).compLp u := by
    apply Lp.ext
    have h₁ := Lp.curryₗᵢ_prodMul_ae_eq (𝕜 := ℂ)
      (μ := (volume : Measure UnitAddCircle)) (ν := (volume : Measure UnitAddCircle))
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u v
    change E (Lp.prodMul u v) =ᵐ[_] _ at h₁
    filter_upwards [h₁, (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp' u] with x hx hy
    rw [hx, hy]
    rfl
  change (TauCeti.lpLpComm ℂ ℂ _ _ 2 (by norm_num)) (E (Lp.prodMul f g)) = E (Lp.prodMul g f)
  rw [h, h, TauCeti.lpLpComm_apply]
  exact TauCeti.minkowskiContraction_toSpanSingleton_compLp le_rfl (by norm_num) f g

/-- On separated variables the first-coordinate lift applies the actual
one-dimensional analysis operator to the first factor. -/
theorem trigBandLiftFirst_prodMul (j k : ℕ)
    (f g : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
    trigBandLiftFirst j k (Lp.prodMul f g) =
      Lp.prodMul (trigBandAnalysisCLM j k f) g := by
  let E := Lp.curryEquiv ℂ ℂ (volume : Measure UnitAddCircle)
    (volume : Measure UnitAddCircle) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  let S := TauCeti.lpLpComm ℂ ℂ (volume : Measure UnitAddCircle)
    (volume : Measure UnitAddCircle) 2 (by norm_num)
  apply E.injective
  apply S.injective
  change S (E (E.symm (S.symm ((trigBandAnalysisCLM j k).compLpL 2 _
    (S (E (Lp.prodMul f g))))))) = S (E (Lp.prodMul (trigBandAnalysisCLM j k f) g))
  rw [E.apply_symm_apply, S.apply_symm_apply, trig_curry_swap_prodMul]
  have h := trigBandLiftSecond_prodMul j k g f
  apply_fun E at h
  change E (E.symm ((trigBandAnalysisCLM j k).compLpL 2 _ (E (Lp.prodMul g f)))) = _ at h
  rw [E.apply_symm_apply] at h
  rw [trig_curry_swap_prodMul]
  exact h

/-- The two coordinate lifts act separately on a tensor product. -/
theorem trigBandLiftFirst_second_prodMul (j₁ j₂ k₁ k₂ : ℕ)
    (f g : Lp ℂ 2 (volume : Measure UnitAddCircle)) :
    trigBandLiftFirst j₁ k₁ (trigBandLiftSecond j₂ k₂ (Lp.prodMul f g)) =
      Lp.prodMul (trigBandAnalysisCLM j₁ k₁ f) (trigBandAnalysisCLM j₂ k₂ g) := by
  rw [trigBandLiftSecond_prodMul, trigBandLiftFirst_prodMul]

/-- On products of sharp-band Fourier polynomials the tensor lift consists
of the two genuine sampled hierarchy differences. -/
theorem trigBandLiftFirst_second_band_polynomial (j₁ j₂ k₁ k₂ : ℕ) (c d : ℤ → ℂ) :
    trigBandLiftFirst j₁ k₁ (trigBandLiftSecond j₂ k₂
      (Lp.prodMul (trigPolynomialLp (frequencyBand k₁) c)
        (trigPolynomialLp (frequencyBand k₂) d))) =
      Lp.prodMul
        (trigDifferencePolynomialLp j₁
          (∑ n ∈ frequencyBand k₁, c n • (AddCircle.fourier n : UnitAddCircle → ℂ)))
        (trigDifferencePolynomialLp j₂
          (∑ n ∈ frequencyBand k₂, d n • (AddCircle.fourier n : UnitAddCircle → ℂ))) := by
  rw [trigBandLiftFirst_second_prodMul, trigBandAnalysisCLM_polynomial,
    trigBandAnalysisCLM_polynomial]

/-- The tensor band analysis annihilates a component as soon as either
coordinate is separated by two dyadic levels. -/
theorem trigBandLiftFirst_second_eq_zero (j₁ j₂ k₁ k₂ : ℕ)
    (h : k₁ + 2 ≤ j₁ ∨ k₂ + 2 ≤ j₂)
    (f : Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :
    trigBandLiftFirst j₁ k₁ (trigBandLiftSecond j₂ k₂ f) = 0 := by
  rcases h with h | h
  · unfold trigBandLiftFirst
    rw [trigBandAnalysisCLM_eq_zero _ _ h]
    simp
  · have hz : trigBandLiftSecond j₂ k₂ f = 0 := by
      unfold trigBandLiftSecond
      rw [trigBandAnalysisCLM_eq_zero _ _ h]
      simp
    rw [hz]
    simp [trigBandLiftFirst]

/-- The two-coordinate band operator is linear over finite sums of input
components, allowing general finite sums of separated polynomials. -/
theorem trigBandLiftFirst_second_sum (j₁ j₂ k₁ k₂ : ℕ) {ι : Type*}
    (s : Finset ι)
    (f : ι → Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :
    trigBandLiftFirst j₁ k₁ (trigBandLiftSecond j₂ k₂ (∑ i ∈ s, f i)) =
      ∑ i ∈ s, trigBandLiftFirst j₁ k₁ (trigBandLiftSecond j₂ k₂ (f i)) := by
  simp [trigBandLiftFirst, trigBandLiftSecond, map_sum]

/-- The concrete two-dimensional hierarchical difference factors on a
separated function. -/
theorem trigTensorDifference_separated (j k : ℕ) (f g : UnitAddCircle → ℂ)
    (x : UnitAddTorus (Fin 2)) :
    trigTensorDifference ![j, k] (fun y => f (y 0) * g (y 1)) x =
      trigDifference j f (x 0) * trigDifference k g (x 1) := by
  have h0 (a b : UnitAddCircle → ℂ) :
      trigCoordinateDifference j 0 (fun y : UnitAddTorus (Fin 2) => a (y 0) * b (y 1)) =
        fun y => trigDifference j a (y 0) * b (y 1) := by
    funext y
    have hf (m : ℕ) : trigCoordinate m 0 (fun y : UnitAddTorus (Fin 2) => a (y 0) * b (y 1)) y =
        trigInterpolant m a (y 0) * b (y 1) := by
      have he : (fun t => a ((Function.update y 0 t) 0) * b ((Function.update y 0 t) 1)) =
          b (y 1) • a := by
        funext t
        simp [mul_comm]
      simp only [trigCoordinate, he, trigInterpolant_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [trigCoordinateDifference, trigDifference]
    split_ifs with h <;> simp [hf, sub_mul]
  have h1 (a b : UnitAddCircle → ℂ) :
      trigCoordinateDifference k 1 (fun y : UnitAddTorus (Fin 2) => a (y 0) * b (y 1)) =
        fun y => a (y 0) * trigDifference k b (y 1) := by
    funext y
    have hf (m : ℕ) : trigCoordinate m 1 (fun y : UnitAddTorus (Fin 2) => a (y 0) * b (y 1)) y =
        a (y 0) * trigInterpolant m b (y 1) := by
      have he : (fun t => a ((Function.update y 1 t) 0) * b ((Function.update y 1 t) 1)) =
          a (y 0) • b := by
        funext t
        simp
      simp only [trigCoordinate, he, trigInterpolant_smul, Pi.smul_apply, smul_eq_mul]
    simp only [trigCoordinateDifference, trigDifference]
    split_ifs with h <;> simp [hf, mul_sub]
  simp [trigTensorDifference, List.ofFn_succ, h0, h1]

/-- The project torus norm of a separated hierarchical difference is the
product-torus L² norm of its two one-dimensional L² representatives. -/
theorem trigTensorDifference_separated_eLpNorm (j k : ℕ)
    (f g : UnitAddCircle → ℂ) (hf : Continuous f) (hg : Continuous g)
    (F G : Lp ℂ 2 (volume : Measure UnitAddCircle))
    (hF : F =ᵐ[volume] trigDifference j f) (hG : G =ᵐ[volume] trigDifference k g) :
    eLpNorm (trigTensorDifference ![j, k] (fun y => f (y 0) * g (y 1))) 2 volume =
      ‖Lp.prodMul F G‖ₑ := by
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)
  have hpres : MeasurePreserving E.symm
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm
  have hc : Continuous (fun y : UnitAddTorus (Fin 2) => f (y 0) * g (y 1)) := by
    fun_prop
  have hm : AEStronglyMeasurable (trigTensorDifference ![j, k] (fun y => f (y 0) * g (y 1)))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (trigTensorDifference_continuous ![j, k] _ hc).aestronglyMeasurable
  have ha : (fun z : UnitAddCircle × UnitAddCircle =>
      trigTensorDifference ![j, k] (fun y => f (y 0) * g (y 1)) (E.symm z))
      =ᵐ[((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))]
        (Lp.prodMul F G) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF,
      Measure.quasiMeasurePreserving_snd.ae hG, Lp.coeFn_prodMul F G] with z h₁ h₂ h₃
    rw [trigTensorDifference_separated]
    change trigDifference j f z.1 * trigDifference k g z.2 = _
    rw [h₃, h₁, h₂]
  calc
    _ = eLpNorm (fun z : UnitAddCircle × UnitAddCircle =>
        trigTensorDifference ![j, k] (fun y => f (y 0) * g (y 1)) (E.symm z)) 2 _ := by
      symm
      exact eLpNorm_comp_measurePreserving hm hpres
    _ = eLpNorm (Lp.prodMul F G) 2 _ := eLpNorm_congr_ae ha
    _ = _ := (Lp.eNorm_def _).symm

/-- The actual two-coordinate sampling difference satisfies the geometric
L² estimate on separated sharp-band polynomials. -/
theorem trigTensorDifference_separated_band_l2_le (j₁ j₂ k₁ k₂ : ℕ)
    (h₁ : j₁ ≤ k₁ + 1) (h₂ : j₂ ≤ k₂ + 1) (c d : ℤ → ℂ) :
    (eLpNorm (trigTensorDifference ![j₁, j₂] (fun y =>
      (∑ n ∈ frequencyBand k₁, c n • (AddCircle.fourier n : UnitAddCircle → ℂ)) (y 0) *
      (∑ n ∈ frequencyBand k₂, d n • (AddCircle.fourier n : UnitAddCircle → ℂ)) (y 1))) 2 volume).toReal ≤
      (4 * (2 : ℝ) ^ (((k₁ : ℝ) - j₁) / 2)) *
      (4 * (2 : ℝ) ^ (((k₂ : ℝ) - j₂) / 2)) *
      ‖Lp.prodMul (trigPolynomialLp (frequencyBand k₁) c)
        (trigPolynomialLp (frequencyBand k₂) d)‖ := by
  let f : UnitAddCircle → ℂ := ∑ n ∈ frequencyBand k₁, c n • (AddCircle.fourier n : UnitAddCircle → ℂ)
  let g : UnitAddCircle → ℂ := ∑ n ∈ frequencyBand k₂, d n • (AddCircle.fourier n : UnitAddCircle → ℂ)
  have hf : Continuous f := by
    apply Continuous.congr (continuous_finsetSum (frequencyBand k₁) (fun n _ =>
      (continuous_const : Continuous (fun _ : UnitAddCircle => c n)).mul (map_continuous (AddCircle.fourier n))))
    intro x
    simp [f, smul_eq_mul]
  have hg : Continuous g := by
    apply Continuous.congr (continuous_finsetSum (frequencyBand k₂) (fun n _ =>
      (continuous_const : Continuous (fun _ : UnitAddCircle => d n)).mul (map_continuous (AddCircle.fourier n))))
    intro x
    simp [g, smul_eq_mul]
  have hn := trigTensorDifference_separated_eLpNorm j₁ j₂ f g hf hg
    (trigDifferencePolynomialLp j₁ f) (trigDifferencePolynomialLp j₂ g)
    (trigDifferencePolynomialLp_ae j₁ f) (trigDifferencePolynomialLp_ae j₂ g)
  change (eLpNorm (trigTensorDifference ![j₁, j₂] (fun y => f (y 0) * g (y 1))) 2 volume).toReal ≤ _
  rw [hn]
  simp only [toReal_eNorm]
  have hb := trigBandLiftFirst_second_norm_le j₁ j₂ k₁ k₂ h₁ h₂
    (Lp.prodMul (trigPolynomialLp (frequencyBand k₁) c) (trigPolynomialLp (frequencyBand k₂) d))
  rw [trigBandLiftFirst_second_band_polynomial] at hb
  exact hb

/-- Transfer an L² norm from the Fin 2 torus to a product-torus
representative without changing its value. -/
theorem trig_torus_eLpNorm_eq_product (h : UnitAddTorus (Fin 2) → ℂ)
    (hh : AEStronglyMeasurable h (volume : Measure (UnitAddTorus (Fin 2))))
    (U : Lp ℂ 2 ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)))
    (hU : (fun z : UnitAddCircle × UnitAddCircle =>
      h ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm z))
      =ᵐ[((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))] U) :
    eLpNorm h 2 volume = ‖U‖ₑ := by
  have hp := (volume_preserving_piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm
  calc
    _ = eLpNorm (fun z : UnitAddCircle × UnitAddCircle =>
        h ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm z)) 2 _ := by
      symm
      exact eLpNorm_comp_measurePreserving hh hp
    _ = eLpNorm U 2 _ := eLpNorm_congr_ae hU
    _ = _ := (Lp.eNorm_def _).symm

/-- The concrete hierarchical tensor difference commutes with finite sums. -/
theorem trigTensorDifference_finset_sum {ι : Type*} (s : Finset ι)
    (v : Fin 2 → ℕ) (f : ι → UnitAddTorus (Fin 2) → ℂ) :
    trigTensorDifference v (∑ i ∈ s, f i) = ∑ i ∈ s, trigTensorDifference v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using trigTensorDifference_smul v (0 : ℂ) (0 : UnitAddTorus (Fin 2) → ℂ)
  | @insert a s ha ih => simp [ha, ih]

/-- Product-torus representatives for finite sums of separated sampled
differences agree almost everywhere with the concrete project operator. -/
theorem trigTensorDifference_finset_separated_ae {ι : Type*} (s : Finset ι)
    (j k : ℕ) (f g : ι → UnitAddCircle → ℂ)
    (F G : ι → Lp ℂ 2 (volume : Measure UnitAddCircle))
    (hF : ∀ i ∈ s, F i =ᵐ[volume] trigDifference j (f i))
    (hG : ∀ i ∈ s, G i =ᵐ[volume] trigDifference k (g i)) :
    (fun z : UnitAddCircle × UnitAddCircle =>
      trigTensorDifference ![j, k] (∑ i ∈ s, fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1))
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm z))
      =ᵐ[((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))]
        (∑ i ∈ s, Lp.prodMul (F i) (G i)) := by
  have hi (i : ι) (his : i ∈ s) :
      (fun z : UnitAddCircle × UnitAddCircle =>
        trigTensorDifference ![j, k] (fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1))
          ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm z))
      =ᵐ[((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))]
        (Lp.prodMul (F i) (G i)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hF i his),
      Measure.quasiMeasurePreserving_snd.ae (hG i his), Lp.coeFn_prodMul (F i) (G i)] with z h₁ h₂ h₃
    rw [trigTensorDifference_separated]
    change trigDifference j (f i) z.1 * trigDifference k (g i) z.2 = _
    rw [h₃, h₁, h₂]
  filter_upwards [eventuallyEq_sum hi, Lp.coeFn_finsetSum s (fun i => Lp.prodMul (F i) (G i))] with z hsum hcoe
  rw [trigTensorDifference_finset_sum]
  simpa only [Finset.sum_apply, hcoe] using hsum

/-- Finite sums of continuous separated functions on the product torus are continuous. -/
theorem trig_separated_sum_continuous {ι : Type*} (s : Finset ι)
    (f g : ι → UnitAddCircle → ℂ) (hf : ∀ i ∈ s, Continuous (f i))
    (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (∑ i ∈ s, fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Continuous (fun _ : UnitAddTorus (Fin 2) => (0 : ℂ))
    exact continuous_const
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : Continuous (f a) := hf a (by simp)
    have hga : Continuous (g a) := hg a (by simp)
    have hrest := ih (fun i hi => hf i (by simp [hi])) (fun i hi => hg i (by simp [hi]))
    have hprod : Continuous (fun y : UnitAddTorus (Fin 2) => f a (y 0) * g a (y 1)) := by fun_prop
    exact hprod.add hrest

/-- A finite sharp-band Fourier polynomial is continuous. -/
theorem trig_band_polynomial_continuous (k : ℕ) (c : ℤ → ℂ) :
    Continuous (∑ n ∈ frequencyBand k, c n • (AddCircle.fourier n : UnitAddCircle → ℂ)) := by
  apply Continuous.congr (continuous_finsetSum (frequencyBand k) (fun n _ =>
    (continuous_const : Continuous (fun _ : UnitAddCircle => c n)).mul (map_continuous (AddCircle.fourier n))))
  intro x; simp [smul_eq_mul]

set_option maxHeartbeats 600000 in
/-- The project tensor difference satisfies the geometric bound on an
arbitrary finite sum of separated polynomials from one frequency rectangle. -/
theorem trigTensorDifference_finset_band_l2_le {ι : Type*} (s : Finset ι)
    (j₁ j₂ k₁ k₂ : ℕ) (h₁ : j₁ ≤ k₁ + 1) (h₂ : j₂ ≤ k₂ + 1)
    (c d : ι → ℤ → ℂ) :
    let f : ι → UnitAddCircle → ℂ := fun i =>
      ∑ n ∈ frequencyBand k₁, c i n • (AddCircle.fourier n : UnitAddCircle → ℂ)
    let g : ι → UnitAddCircle → ℂ := fun i =>
      ∑ n ∈ frequencyBand k₂, d i n • (AddCircle.fourier n : UnitAddCircle → ℂ)
    (eLpNorm (trigTensorDifference ![j₁, j₂] (∑ i ∈ s,
      fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1))) 2 volume).toReal ≤
      (4 * (2 : ℝ) ^ (((k₁ : ℝ) - j₁) / 2)) *
      (4 * (2 : ℝ) ^ (((k₂ : ℝ) - j₂) / 2)) *
      ‖∑ i ∈ s, Lp.prodMul (trigPolynomialLp (frequencyBand k₁) (c i))
        (trigPolynomialLp (frequencyBand k₂) (d i))‖ := by
  dsimp only
  let f : ι → UnitAddCircle → ℂ := fun i =>
    ∑ n ∈ frequencyBand k₁, c i n • (AddCircle.fourier n : UnitAddCircle → ℂ)
  let g : ι → UnitAddCircle → ℂ := fun i =>
    ∑ n ∈ frequencyBand k₂, d i n • (AddCircle.fourier n : UnitAddCircle → ℂ)
  let F : ι → Lp ℂ 2 (volume : Measure UnitAddCircle) := fun i => trigDifferencePolynomialLp j₁ (f i)
  let G : ι → Lp ℂ 2 (volume : Measure UnitAddCircle) := fun i => trigDifferencePolynomialLp j₂ (g i)
  have hc := trig_separated_sum_continuous s f g
    (fun i _ => trig_band_polynomial_continuous k₁ (c i))
    (fun i _ => trig_band_polynomial_continuous k₂ (d i))
  have ha := trigTensorDifference_finset_separated_ae s j₁ j₂ f g F G
    (fun i _ => trigDifferencePolynomialLp_ae j₁ (f i))
    (fun i _ => trigDifferencePolynomialLp_ae j₂ (g i))
  have hn := trig_torus_eLpNorm_eq_product _
    ((trigTensorDifference_continuous ![j₁, j₂] _ hc).aestronglyMeasurable)
    (∑ i ∈ s, Lp.prodMul (F i) (G i))
    (ha.trans (Lp.coeFn_finsetSum s (fun i => Lp.prodMul (F i) (G i))).symm)
  change (eLpNorm (trigTensorDifference ![j₁, j₂] (∑ i ∈ s,
    fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1))) 2 volume).toReal ≤ _
  rw [hn, toReal_eNorm]
  have hb := trigBandLiftFirst_second_norm_le j₁ j₂ k₁ k₂ h₁ h₂
    (∑ i ∈ s, Lp.prodMul (trigPolynomialLp (frequencyBand k₁) (c i))
      (trigPolynomialLp (frequencyBand k₂) (d i)))
  rw [trigBandLiftFirst_second_sum] at hb
  simp_rw [trigBandLiftFirst_second_band_polynomial] at hb
  exact hb

/-- Product-torus representatives for finite sums of separated functions
agree almost everywhere with the corresponding Fin 2 torus function. -/
theorem trig_finset_separated_ae {ι : Type*} (s : Finset ι)
    (f g : ι → UnitAddCircle → ℂ)
    (F G : ι → Lp ℂ 2 (volume : Measure UnitAddCircle))
    (hF : ∀ i ∈ s, F i =ᵐ[volume] f i)
    (hG : ∀ i ∈ s, G i =ᵐ[volume] g i) :
    (fun z : UnitAddCircle × UnitAddCircle =>
      (∑ i ∈ s, fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1))
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm z))
      =ᵐ[((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))]
        (∑ i ∈ s, Lp.prodMul (F i) (G i)) := by
  have hi (i : ι) (his : i ∈ s) :
      (fun z : UnitAddCircle × UnitAddCircle => f i z.1 * g i z.2)
      =ᵐ[((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))]
        (Lp.prodMul (F i) (G i)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hF i his),
      Measure.quasiMeasurePreserving_snd.ae (hG i his), Lp.coeFn_prodMul (F i) (G i)] with z h₁ h₂ h₃
    rw [h₃, h₁, h₂]
  filter_upwards [eventuallyEq_sum hi, Lp.coeFn_finsetSum s (fun i => Lp.prodMul (F i) (G i))] with z hsum hcoe
  simp only [Finset.sum_apply]
  change (∑ i ∈ s, f i z.1 * g i z.2) = _
  simpa only [Finset.sum_apply] using hsum

/-- The project L² norm of a finite separated sum is the product-torus
L² norm of its represented tensor sum. -/
theorem trig_finset_separated_eLpNorm {ι : Type*} (s : Finset ι)
    (f g : ι → UnitAddCircle → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (hg : ∀ i ∈ s, Continuous (g i))
    (F G : ι → Lp ℂ 2 (volume : Measure UnitAddCircle))
    (hF : ∀ i ∈ s, F i =ᵐ[volume] f i) (hG : ∀ i ∈ s, G i =ᵐ[volume] g i) :
    eLpNorm (∑ i ∈ s, fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1)) 2 volume =
      ‖∑ i ∈ s, Lp.prodMul (F i) (G i)‖ₑ := by
  apply trig_torus_eLpNorm_eq_product _
    (trig_separated_sum_continuous s f g hf hg).aestronglyMeasurable
  exact (trig_finset_separated_ae s f g F G hF hG).trans
    (Lp.coeFn_finsetSum s (fun i => Lp.prodMul (F i) (G i))).symm

/-- The finite rectangular-band sampling estimate using only the actual
Fin 2 torus L² seminorm on both sides. -/
theorem trigTensorDifference_finset_band_torus_l2_le {ι : Type*} (s : Finset ι)
    (j₁ j₂ k₁ k₂ : ℕ) (h₁ : j₁ ≤ k₁ + 1) (h₂ : j₂ ≤ k₂ + 1)
    (c d : ι → ℤ → ℂ) :
    let f : ι → UnitAddCircle → ℂ := fun i =>
      ∑ n ∈ frequencyBand k₁, c i n • (AddCircle.fourier n : UnitAddCircle → ℂ)
    let g : ι → UnitAddCircle → ℂ := fun i =>
      ∑ n ∈ frequencyBand k₂, d i n • (AddCircle.fourier n : UnitAddCircle → ℂ)
    let P : UnitAddTorus (Fin 2) → ℂ := ∑ i ∈ s, fun y => f i (y 0) * g i (y 1)
    (eLpNorm (trigTensorDifference ![j₁, j₂] P) 2 volume).toReal ≤
      (4 * (2 : ℝ) ^ (((k₁ : ℝ) - j₁) / 2)) *
      (4 * (2 : ℝ) ^ (((k₂ : ℝ) - j₂) / 2)) * (eLpNorm P 2 volume).toReal := by
  dsimp only
  let f : ι → UnitAddCircle → ℂ := fun i =>
    ∑ n ∈ frequencyBand k₁, c i n • (AddCircle.fourier n : UnitAddCircle → ℂ)
  let g : ι → UnitAddCircle → ℂ := fun i =>
    ∑ n ∈ frequencyBand k₂, d i n • (AddCircle.fourier n : UnitAddCircle → ℂ)
  have he := trig_finset_separated_eLpNorm s f g
    (fun i _ => trig_band_polynomial_continuous k₁ (c i))
    (fun i _ => trig_band_polynomial_continuous k₂ (d i))
    (fun i => trigPolynomialLp (frequencyBand k₁) (c i))
    (fun i => trigPolynomialLp (frequencyBand k₂) (d i))
    (fun i _ => trigPolynomialLp_ae _ _) (fun i _ => trigPolynomialLp_ae _ _)
  have hn := congrArg ENNReal.toReal he
  simp only [toReal_eNorm] at hn
  have hb := trigTensorDifference_finset_band_l2_le s j₁ j₂ k₁ k₂ h₁ h₂ c d
  dsimp only at hb
  change (eLpNorm (trigTensorDifference ![j₁, j₂] (∑ i ∈ s,
    fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1))) 2 volume).toReal ≤ _
  rw [hn]
  exact hb

/-- The project tensor difference satisfies the geometric bound for every
rectangular Fourier polynomial written as an iterated finite sum. -/
theorem trigTensorDifference_rectangle_l2_le (j₁ j₂ k₁ k₂ : ℕ)
    (h₁ : j₁ ≤ k₁ + 1) (h₂ : j₂ ≤ k₂ + 1) (c : ℤ → ℤ → ℂ) :
    let P : UnitAddTorus (Fin 2) → ℂ := fun y =>
      ∑ n ∈ frequencyBand k₁, ∑ m ∈ frequencyBand k₂,
        c n m * AddCircle.fourier n (y 0) * AddCircle.fourier m (y 1)
    (eLpNorm (trigTensorDifference ![j₁, j₂] P) 2 volume).toReal ≤
      (4 * (2 : ℝ) ^ (((k₁ : ℝ) - j₁) / 2)) *
      (4 * (2 : ℝ) ^ (((k₂ : ℝ) - j₂) / 2)) * (eLpNorm P 2 volume).toReal := by
  classical
  let a : ℤ → ℤ → ℂ := fun n x => if x = n then 1 else 0
  let b : ℤ → ℤ → ℂ := fun n x => c n x
  have h := trigTensorDifference_finset_band_torus_l2_le (frequencyBand k₁)
    j₁ j₂ k₁ k₂ h₁ h₂ a b
  dsimp only at h ⊢
  have he : (∑ i ∈ frequencyBand k₁, fun y : UnitAddTorus (Fin 2) =>
      (∑ n ∈ frequencyBand k₁, a i n • (AddCircle.fourier n : UnitAddCircle → ℂ)) (y 0) *
      (∑ n ∈ frequencyBand k₂, b i n • (AddCircle.fourier n : UnitAddCircle → ℂ)) (y 1)) =
      (fun y : UnitAddTorus (Fin 2) => ∑ n ∈ frequencyBand k₁, ∑ m ∈ frequencyBand k₂,
        c n m * AddCircle.fourier n (y 0) * AddCircle.fourier m (y 1)) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [a, b]
    rw [Finset.sum_eq_single i]
    · simp [Finset.mul_sum, mul_left_comm, mul_assoc]
    · intro n hn hni
      simp [hni]
    · intro hnot
      exact (hnot hi).elim
  rw [he] at h
  exact h

/-- The project frequency box in dimension two is the image of the
Cartesian product of its one-dimensional bands. -/
theorem trig_frequencyBox_two (k₁ k₂ : ℕ) :
    frequencyBox ![k₁, k₂] = ((frequencyBand k₁) ×ˢ (frequencyBand k₂)).image
      (fun p : ℤ × ℤ => ![p.1, p.2]) := by
  classical
  ext n
  rw [mem_frequencyBox, Finset.mem_image]
  constructor
  · intro hn
    refine ⟨(n 0, n 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa [mem_frequencyBand] using hn 0
    · simpa [mem_frequencyBand] using hn 1
    · funext i; fin_cases i <;> rfl
  · rintro ⟨⟨a, b⟩, hp, rfl⟩ i
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    fin_cases i
    · simpa [mem_frequencyBand] using ha
    · simpa [mem_frequencyBand] using hb

/-- The two-dimensional project Fourier monomial factors by coordinates. -/
theorem trig_mFourier_two (n : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier n x = AddCircle.fourier (n 0) (x 0) *
      AddCircle.fourier (n 1) (x 1) := by
  simp [UnitAddTorus.mFourier, Fin.prod_univ_two]

/-- The project frequency-box Fourier sum is the corresponding iterated
rectangular Fourier sum. -/
theorem trig_frequencyBox_sum_two (k₁ k₂ : ℕ) (c : (Fin 2 → ℤ) → ℂ)
    (x : UnitAddTorus (Fin 2)) :
    ∑ n ∈ frequencyBox ![k₁, k₂], c n * UnitAddTorus.mFourier n x =
      ∑ n ∈ frequencyBand k₁, ∑ m ∈ frequencyBand k₂,
        c ![n, m] * AddCircle.fourier n (x 0) * AddCircle.fourier m (x 1) := by
  classical
  rw [trig_frequencyBox_two, Finset.sum_image]
  · rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro m hm
    simp [trig_mFourier_two, mul_assoc]
  · intro a ha b hb hab
    have h₀ := congrFun hab 0
    have h₁ := congrFun hab 1
    exact Prod.ext h₀ h₁

/-- The concrete two-dimensional sharp Fourier block obeys the actual
sampling-alias bound in the manuscript's torus L² norm. -/
theorem trigTensorDifference_fourierBlock_two_l2_le
    (j₁ j₂ k₁ k₂ : ℕ) (h₁ : j₁ ≤ k₁ + 1) (h₂ : j₂ ≤ k₂ + 1)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    (eLpNorm (trigTensorDifference ![j₁, j₂] (fourierBlock ![k₁, k₂] f)) 2 volume).toReal ≤
      (4 * (2 : ℝ) ^ (((k₁ : ℝ) - j₁) / 2)) *
      (4 * (2 : ℝ) ^ (((k₂ : ℝ) - j₂) / 2)) *
        (eLpNorm (fourierBlock ![k₁, k₂] f) 2 volume).toReal := by
  have h := trigTensorDifference_rectangle_l2_le j₁ j₂ k₁ k₂ h₁ h₂
    (fun n m => UnitAddTorus.mFourierCoeff f ![n, m])
  dsimp only at h
  have he : fourierBlock ![k₁, k₂] f = fun y : UnitAddTorus (Fin 2) =>
      ∑ n ∈ frequencyBand k₁, ∑ m ∈ frequencyBand k₂,
        UnitAddTorus.mFourierCoeff f ![n, m] * AddCircle.fourier n (y 0) * AddCircle.fourier m (y 1) := by
    funext y
    exact trig_frequencyBox_sum_two k₁ k₂ (UnitAddTorus.mFourierCoeff f) y
  rw [he]
  exact h

/-- A separated tensor difference vanishes if one factor vanishes. -/
theorem trigTensorDifference_separated_eq_zero (j k : ℕ) (f g : UnitAddCircle → ℂ)
    (h : trigDifference j f = 0 ∨ trigDifference k g = 0) :
    trigTensorDifference ![j, k] (fun y : UnitAddTorus (Fin 2) => f (y 0) * g (y 1)) = 0 := by
  funext x
  rw [trigTensorDifference_separated]
  rcases h with h | h <;> simp [h]

/-- Separated sums of sharp-band inputs vanish when either coordinate's
sampling level is at least two above the input band. -/
theorem trigTensorDifference_finset_band_eq_zero {ι : Type*} (s : Finset ι)
    (j₁ j₂ k₁ k₂ : ℕ) (h : k₁ + 2 ≤ j₁ ∨ k₂ + 2 ≤ j₂)
    (c d : ι → ℤ → ℂ) :
    trigTensorDifference ![j₁, j₂] (∑ i ∈ s, fun y : UnitAddTorus (Fin 2) =>
      (∑ n ∈ frequencyBand k₁, c i n • (AddCircle.fourier n : UnitAddCircle → ℂ)) (y 0) *
      (∑ n ∈ frequencyBand k₂, d i n • (AddCircle.fourier n : UnitAddCircle → ℂ)) (y 1)) = 0 := by
  rw [trigTensorDifference_finset_sum]
  apply Finset.sum_eq_zero
  intro i hi
  apply trigTensorDifference_separated_eq_zero
  rcases h with h | h
  · exact Or.inl (trigDifference_frequencyBand_eq_zero j₁ k₁ (c i) h)
  · exact Or.inr (trigDifference_frequencyBand_eq_zero j₂ k₂ (d i) h)

/-- Any frequency-box polynomial can be written as a finite sum of
separated sharp-band polynomials. -/
theorem trig_frequencyBox_separated (k₁ k₂ : ℕ) (c : (Fin 2 → ℤ) → ℂ) :
    (fun y : UnitAddTorus (Fin 2) => ∑ n ∈ frequencyBox ![k₁, k₂],
      c n * UnitAddTorus.mFourier n y) =
    ∑ i ∈ frequencyBand k₁, fun y : UnitAddTorus (Fin 2) =>
      (∑ n ∈ frequencyBand k₁, (if n = i then (1 : ℂ) else 0) •
        (AddCircle.fourier n : UnitAddCircle → ℂ)) (y 0) *
      (∑ m ∈ frequencyBand k₂, c ![i, m] •
        (AddCircle.fourier m : UnitAddCircle → ℂ)) (y 1) := by
  classical
  funext y
  rw [trig_frequencyBox_sum_two]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  rw [Finset.sum_eq_single i]
  · simp [Finset.mul_sum, mul_left_comm, mul_assoc]
  · intro n hn hni; simp [hni]
  · intro hnot; exact (hnot hi).elim

/-- The project sharp block is annihilated whenever either sampling level is
at least two above the block index. -/
theorem trigTensorDifference_fourierBlock_two_eq_zero
    (j₁ j₂ k₁ k₂ : ℕ) (h : k₁ + 2 ≤ j₁ ∨ k₂ + 2 ≤ j₂)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    trigTensorDifference ![j₁, j₂] (fourierBlock ![k₁, k₂] f) = 0 := by
  change trigTensorDifference ![j₁, j₂] (fun y => ∑ n ∈ frequencyBox ![k₁, k₂],
    UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n y) = 0
  rw [trig_frequencyBox_separated]
  exact trigTensorDifference_finset_band_eq_zero _ _ _ _ _ h
    (fun i n => if n = i then 1 else 0) (fun i m => UnitAddTorus.mFourierCoeff f ![i, m])

/-- The project sharp-block sampling bound in extended L² seminorm form. -/
theorem trigTensorDifference_fourierBlock_two_eLpNorm_le
    (j₁ j₂ k₁ k₂ : ℕ) (h₁ : j₁ ≤ k₁ + 1) (h₂ : j₂ ≤ k₂ + 1)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    eLpNorm (trigTensorDifference ![j₁, j₂] (fourierBlock ![k₁, k₂] f)) 2 volume ≤
      (4 * (2 : ℝ≥0∞) ^ (((k₁ : ℝ) - j₁) / 2)) *
      (4 * (2 : ℝ≥0∞) ^ (((k₂ : ℝ) - j₂) / 2)) *
        eLpNorm (fourierBlock ![k₁, k₂] f) 2 volume := by
  have hc : Continuous (fourierBlock ![k₁, k₂] f) := by
    unfold fourierBlock
    fun_prop
  have hci : eLpNorm (fourierBlock ![k₁, k₂] f) 2 volume ≠ ∞ :=
    (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have hco : eLpNorm (trigTensorDifference ![j₁, j₂] (fourierBlock ![k₁, k₂] f)) 2 volume ≠ ∞ :=
    ((trigTensorDifference_continuous ![j₁, j₂] _ hc).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have h := ENNReal.ofReal_le_ofReal (trigTensorDifference_fourierBlock_two_l2_le j₁ j₂ k₁ k₂ h₁ h₂ f)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_toReal hco, ENNReal.ofReal_toReal hci] at h
  simpa only [ENNReal.ofReal_ofNat] using h

/-- The half-order mixed weight exactly absorbs the geometric aliasing
factor in both coordinates. -/
theorem trig_mixed_halfWeight_balance (j k : Fin 2 → ℕ) :
    Rd.mixedWeight (1 / 2) j *
      ((2 : ℝ≥0∞) ^ (((k 0 : ℝ) - j 0) / 2) *
       (2 : ℝ≥0∞) ^ (((k 1 : ℝ) - j 1) / 2)) =
      Rd.mixedWeight (1 / 2) k := by
  simp only [Rd.mixedWeight, Fin.prod_univ_two]
  calc
    _ = (ENNReal.dyadicWeight (1 / 2) (j 0) * (2 : ℝ≥0∞) ^ (((k 0 : ℝ) - j 0) / 2)) *
        (ENNReal.dyadicWeight (1 / 2) (j 1) * (2 : ℝ≥0∞) ^ (((k 1 : ℝ) - j 1) / 2)) := by ring
    _ = _ := by rw [trig_halfWeight_balance, trig_halfWeight_balance]

/-- Half-order weighted actual two-coordinate block analysis. -/
theorem trigTensorDifference_fourierBlock_halfWeight_le (j k : Fin 2 → ℕ)
    (h : ∀ i, j i ≤ k i + 1) (f : UnitAddTorus (Fin 2) → ℂ) :
    Rd.mixedWeight (1 / 2) j * eLpNorm (trigTensorDifference j (fourierBlock k f)) 2 volume ≤
      16 * (Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume) := by
  have hj : ![j 0, j 1] = j := by funext i; fin_cases i <;> rfl
  have hk : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
  have hb := trigTensorDifference_fourierBlock_two_eLpNorm_le (j 0) (j 1) (k 0) (k 1) (h 0) (h 1) f
  rw [hj, hk] at hb
  calc
    _ ≤ Rd.mixedWeight (1 / 2) j *
        ((4 * (2 : ℝ≥0∞) ^ (((k 0 : ℝ) - j 0) / 2)) *
         (4 * (2 : ℝ≥0∞) ^ (((k 1 : ℝ) - j 1) / 2)) * eLpNorm (fourierBlock k f) 2 volume) := by gcongr
    _ = 16 * (Rd.mixedWeight (1 / 2) j *
        ((2 : ℝ≥0∞) ^ (((k 0 : ℝ) - j 0) / 2) *
         (2 : ℝ≥0∞) ^ (((k 1 : ℝ) - j 1) / 2))) * eLpNorm (fourierBlock k f) 2 volume := by ring
    _ = _ := by rw [trig_mixed_halfWeight_balance]; ring

/-- The two-coordinate overlap indicator is controlled by the product of
mixed almost-diagonal coefficients. -/
theorem trig_mixed_scaledCoeff_le (L : ℕ) (j k : Fin 2 → ℕ)
    (h : ∀ i, j i ≤ k i + 1) :
    1 ≤ ((2 : ℝ≥0∞) ^ L) ^ 2 * ∏ i, Rd.almostDiagCoeff L (j i) (k i) := by
  have h₀ := trig_one_le_scaledCoeff L (j 0) (k 0) (h 0)
  have h₁ := trig_one_le_scaledCoeff L (j 1) (k 1) (h 1)
  have hp := mul_le_mul' h₀ h₁
  simp only [Fin.prod_univ_two, Rd.almostDiagCoeff]
  convert hp using 1 <;> ring

/-- A single weighted sampled block has the mixed almost-diagonal bound,
including exact cancellation outside the overlap region. -/
theorem trigTensorDifference_block_almostDiagonal (L : ℕ) (j k : Fin 2 → ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    Rd.mixedWeight (1 / 2) j * eLpNorm (trigTensorDifference j (fourierBlock k f)) 2 volume ≤
      ((4 * (2 : ℝ≥0∞) ^ L) ^ 2) *
        ((∏ i, Rd.almostDiagCoeff L (j i) (k i)) *
          (Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume)) := by
  by_cases h : ∀ i, j i ≤ k i + 1
  · have hb := trigTensorDifference_fourierBlock_halfWeight_le j k h f
    have hc := trig_mixed_scaledCoeff_le L j k h
    calc
      _ ≤ 16 * (Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume) := hb
      _ = 16 * (1 * (Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume)) := by simp
      _ ≤ 16 * (((2 : ℝ≥0∞) ^ L) ^ 2 * (∏ i, Rd.almostDiagCoeff L (j i) (k i)) *
          (Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume)) := by
            exact mul_le_mul' le_rfl (mul_le_mul' hc le_rfl)
      _ = _ := by
        simp only [mul_pow]
        norm_num
        ac_rfl
  · have hj : ![j 0, j 1] = j := by funext i; fin_cases i <;> rfl
    have hk : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
    have hh : k 0 + 2 ≤ j 0 ∨ k 1 + 2 ≤ j 1 := by
      by_contra hn
      push Not at hn
      apply h
      intro i
      fin_cases i
      · simpa using (show j 0 ≤ k 0 + 1 by omega)
      · simpa using (show j 1 ≤ k 1 + 1 by omega)
    have hz := trigTensorDifference_fourierBlock_two_eq_zero (j 0) (j 1) (k 0) (k 1) hh f
    rw [hj, hk] at hz
    simp [hz]

/-- Mixed dyadic weights multiply when their smoothness exponents add. -/
theorem trig_mixedWeight_add {d : ℕ} (a b : ℝ) (j : Fin d → ℕ) :
    Rd.mixedWeight (a + b) j = Rd.mixedWeight a j * Rd.mixedWeight b j := by
  simp only [Rd.mixedWeight, ENNReal.dyadicWeight_add, Finset.prod_mul_distrib]

/-- The actual weighted sampling of a finite sum of project Fourier blocks
is controlled pointwise by the mixed almost-diagonal convolution. -/
theorem trigTensorDifference_finite_block_pointwise (L : ℕ)
    (K : Finset (Fin 2 → ℕ)) (j : Fin 2 → ℕ) (f : UnitAddTorus (Fin 2) → ℂ) :
    Rd.mixedWeight (1 / 2) j * eLpNorm
      (trigTensorDifference j (∑ k ∈ K, fourierBlock k f)) 2 volume ≤
      ((4 * (2 : ℝ≥0∞) ^ L) ^ 2) * ∑' k,
        (∏ i, Rd.almostDiagCoeff L (j i) (k i)) *
          ((↑K : Set (Fin 2 → ℕ)).indicator (fun k =>
            Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume) k) := by
  classical
  rw [trigTensorDifference_finset_sum]
  calc
    _ ≤ Rd.mixedWeight (1 / 2) j * ∑ k ∈ K,
        eLpNorm (trigTensorDifference j (fourierBlock k f)) 2 volume := by
      gcongr
      exact eLpNorm_sum_le (by norm_num)
    _ = ∑ k ∈ K, Rd.mixedWeight (1 / 2) j *
        eLpNorm (trigTensorDifference j (fourierBlock k f)) 2 volume := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ K, ((4 * (2 : ℝ≥0∞) ^ L) ^ 2) *
        ((∏ i, Rd.almostDiagCoeff L (j i) (k i)) *
          ((↑K : Set (Fin 2 → ℕ)).indicator (fun k =>
            Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume) k)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Set.indicator_of_mem hk]
      exact trigTensorDifference_block_almostDiagonal L j k f
    _ = ((4 * (2 : ℝ≥0∞) ^ L) ^ 2) * ∑ k ∈ K,
        (∏ i, Rd.almostDiagCoeff L (j i) (k i)) *
          ((↑K : Set (Fin 2 → ℕ)).indicator (fun k =>
            Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume) k) := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr; exact sum_le_tsum K

/-- The actual two-dimensional p=2 sampling analysis bound for every finite
sum of project sharp Fourier blocks. -/
theorem trigTensorDifference_finite_block_analysis (r : ℝ) (hr : 1 / 2 ≤ r)
    (L : ℕ) (K : Finset (Fin 2 → ℕ)) (f : UnitAddTorus (Fin 2) → ℂ) :
    ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * eLpNorm
      (trigTensorDifference j (∑ k ∈ K, fourierBlock k f)) 2 volume) ≤
      ((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ^ 2 *
        ENNReal.lqNorm 2 (fun k => (↑K : Set (Fin 2 → ℕ)).indicator (fun k =>
          Rd.mixedWeight r k * eLpNorm (fourierBlock k f) 2 volume) k) := by
  let a : (Fin 2 → ℕ) → ℝ≥0∞ := fun j => Rd.mixedWeight (1 / 2) j * eLpNorm
    (trigTensorDifference j (∑ k ∈ K, fourierBlock k f)) 2 volume
  let x : (Fin 2 → ℕ) → ℝ≥0∞ := (↑K : Set (Fin 2 → ℕ)).indicator
    (fun k => Rd.mixedWeight (1 / 2) k * eLpNorm (fourierBlock k f) 2 volume)
  have hw (j : Fin 2 → ℕ) : Rd.mixedWeight r j =
      Rd.mixedWeight (r - 1 / 2) j * Rd.mixedWeight (1 / 2) j := by
    rw [← trig_mixedWeight_add]
    congr 1
    ring
  have ha (j : Fin 2 → ℕ) : a j ≤ ((4 * (2 : ℝ≥0∞) ^ L) ^ 2) * ∑' k,
      (∏ i, Rd.almostDiagCoeff L (j i) (k i)) * x k := by
    exact trigTensorDifference_finite_block_pointwise L K j f
  have H := Rd.lqNorm_le_of_le_almostDiagonal_pi (q := 2) (s := r - 1 / 2)
    (L := L) (C := 4 * (2 : ℝ≥0∞) ^ L) (by norm_num) (by linarith) ha
  have hl : (fun j => Rd.mixedWeight (r - 1 / 2) j * a j) =
      (fun j => Rd.mixedWeight r j * eLpNorm
        (trigTensorDifference j (∑ k ∈ K, fourierBlock k f)) 2 volume) := by
    funext j
    rw [hw j]
    simp [a, mul_assoc]
  have hx : (fun k => Rd.mixedWeight (r - 1 / 2) k * x k) =
      (fun k => (↑K : Set (Fin 2 → ℕ)).indicator (fun k =>
        Rd.mixedWeight r k * eLpNorm (fourierBlock k f) 2 volume) k) := by
    funext k
    by_cases hk : k ∈ K
    · simp [x, hk, hw, mul_assoc]
    · simp [x, hk]
  rw [hl, hx] at H
  exact H

/-- The two-dimensional finite-analysis constant is finite for r > 1/2
and integer L > r - 1/2. -/
theorem trigTensorDifference_finite_analysis_const_ne_top (r : ℝ) (L : ℕ)
    (hr : 1 / 2 < r) (hL : r - 1 / 2 < L) :
    (((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ^ 2) ≠ ∞ := by
  exact ENNReal.pow_ne_top (trig_P2_analysis_const_ne_top r L hr hL)

/-- The selected project Fourier blocks reconstruct a finite band polynomial
exactly. -/
theorem trigBandPolynomial_eq_sum_fourierBlocks {d : ℕ} (K : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → (Fin d → ℤ) → ℂ) :
    (trigBandPolynomial K c : UnitAddTorus (Fin d) → ℂ) =
      ∑ k ∈ K, fourierBlock k (trigBandPolynomial K c) := by
  classical
  funext x
  simp only [Finset.sum_apply]
  rw [show (trigBandPolynomial K c) x = _ from synthesizeFourier_apply _ _ x]
  change (∑ n : trigBandUnion K, (fun m : Fin d → ℤ =>
    c ((frequencyBoxEquiv d).symm m).1 m * UnitAddTorus.mFourier m x) n.val) = _
  rw [Finset.sum_coe_sort (trigBandUnion K) (fun m : Fin d → ℤ =>
    c ((frequencyBoxEquiv d).symm m).1 m * UnitAddTorus.mFourier m x)]
  unfold trigBandUnion
  rw [Finset.sum_biUnion (fun i hi j hj hij => frequencyBox_disjoint hij)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [fourierBlock_trigBandPolynomial_of_mem K c k hk x]
  apply Finset.sum_congr rfl
  intro n hn
  have hlev : ((frequencyBoxEquiv d).symm n).1 = k := by
    have he := (frequencyBoxEquiv d).left_inv ⟨k, ⟨n, hn⟩⟩
    exact congrArg Sigma.fst he
  simp [hlev]

/-- The actual p=2 mixed sampling square function of every finite project
Fourier polynomial is bounded by its exact mixed Sobolev norm. -/
theorem trigBandPolynomial_sampling_analysis (r : ℝ) (hr : 1 / 2 ≤ r)
    (L : ℕ) (K : Finset (Fin 2 → ℕ))
    (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ) :
    trigSquareNorm 2 r (fun j => trigTensorDifference j (trigBandPolynomial K c)) ≤
      ((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ^ 2 *
        mixedSobolevNorm 2 r (trigBandPolynomial K c) := by
  have h := trigTensorDifference_finite_block_analysis r hr L K (trigBandPolynomial K c)
  rw [← trigBandPolynomial_eq_sum_fourierBlocks K c] at h
  have hn : ENNReal.lqNorm 2 (fun k => (↑K : Set (Fin 2 → ℕ)).indicator (fun k =>
      Rd.mixedWeight r k * eLpNorm (fourierBlock k (trigBandPolynomial K c)) 2 volume) k) =
      mixedSobolevNorm 2 r (trigBandPolynomial K c) := by
    rw [mixedSobolevNorm_two_trigBandPolynomial]
    congr 1
    funext k
    by_cases hk : k ∈ K
    · have he : fourierBlock k (trigBandPolynomial K c) =
          fun x => ∑ n ∈ frequencyBox k, c k n * UnitAddTorus.mFourier n x := by
        funext x
        exact fourierBlock_trigBandPolynomial_of_mem K c k hk x
      simp [hk, he]
    · simp [hk]
  rw [hn] at h
  rw [trigSquareNorm_two_eq_lq r _ (fun j =>
    (trigTensorDifference_continuous j _ (trigBandPolynomial K c).continuous).aestronglyMeasurable)]
  simp_rw [← trig_mixedWeight_eq_ofReal]
  exact h

/-- The project Fourier coefficient of a separated torus function factors
into the two ordinary circle Fourier coefficients. -/
theorem trig_mFourierCoeff_separated (f g : UnitAddCircle → ℂ) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x : UnitAddTorus (Fin 2) => f (x 0) * g (x 1)) n =
      AddCircle.fourierCoeff f (n 0) * AddCircle.fourierCoeff g (n 1) := by
  let u : Fin 2 → UnitAddCircle → ℂ := ![
    fun x => AddCircle.fourier (-(n 0)) x * f x,
    fun x => AddCircle.fourier (-(n 1)) x * g x]
  have he : (fun x : UnitAddTorus (Fin 2) =>
      UnitAddTorus.mFourier (-n) x • (f (x 0) * g (x 1))) =
      (fun x => ∏ i : Fin 2, u i (x i)) := by
    funext x
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply,
      smul_eq_mul, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  unfold UnitAddTorus.mFourierCoeff AddCircle.fourierCoeff
  rw [he, integral_fintype_prod_volume_eq_prod]
  simp [Fin.prod_univ_two, u, smul_eq_mul, TorusHaar.volume_eq_haarAddCircle]

/-- Fourier coefficients commute with finite sums of continuous torus functions. -/
theorem trig_mFourierCoeff_finset_sum {ι : Type*} (s : Finset ι)
    (u : ι → UnitAddTorus (Fin 2) → ℂ) (hu : ∀ i ∈ s, Continuous (u i))
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (∑ i ∈ s, u i) n =
      ∑ i ∈ s, UnitAddTorus.mFourierCoeff (u i) n := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  intro i hi
  exact ((UnitAddTorus.mFourier (-n)).continuous.mul (hu i hi)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The project tensor difference of a finite separated sum has rectangular
Fourier support at the corresponding dyadic sampling levels. -/
theorem trigTensorDifference_finset_separated_fourier_support {ι : Type*} (s : Finset ι)
    (j k : ℕ) (f g : ι → UnitAddCircle → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (hg : ∀ i ∈ s, Continuous (g i))
    (n : Fin 2 → ℤ) (hn : 2 ^ j < (n 0).natAbs ∨ 2 ^ k < (n 1).natAbs) :
    UnitAddTorus.mFourierCoeff
      (trigTensorDifference ![j, k] (∑ i ∈ s, fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1))) n = 0 := by
  rw [trigTensorDifference_finset_sum]
  rw [trig_mFourierCoeff_finset_sum]
  · apply Finset.sum_eq_zero
    intro i hi
    have he : trigTensorDifference ![j, k] (fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1)) =
        fun y => trigDifference j (f i) (y 0) * trigDifference k (g i) (y 1) := by
      funext y
      exact trigTensorDifference_separated j k (f i) (g i) y
    rw [he, trig_mFourierCoeff_separated]
    rcases hn with hn | hn
    · rw [trigDifference_fourierCoeff_eq_zero_of_frequency_gt j (f i) (n 0) hn, zero_mul]
    · rw [trigDifference_fourierCoeff_eq_zero_of_frequency_gt k (g i) (n 1) hn, mul_zero]
  · intro i hi
    apply trigTensorDifference_continuous
    have hfi := hf i hi
    have hgi := hg i hi
    fun_prop

/-- The actual sampling piece of any finite project band polynomial has
rectangular Fourier support at the sampling multi-index. -/
theorem trigTensorDifference_trigBandPolynomial_fourier_support
    (K : Finset (Fin 2 → ℕ)) (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ)
    (j : Fin 2 → ℕ) (n : Fin 2 → ℤ)
    (hn : ∃ i, 2 ^ (j i) < (n i).natAbs) :
    UnitAddTorus.mFourierCoeff (trigTensorDifference j (trigBandPolynomial K c)) n = 0 := by
  have hj : ![j 0, j 1] = j := by funext i; fin_cases i <;> rfl
  have hn' : 2 ^ (j 0) < (n 0).natAbs ∨ 2 ^ (j 1) < (n 1).natAbs := by
    obtain ⟨i, hi⟩ := hn
    fin_cases i
    · left; simpa using hi
    · right; simpa using hi
  rw [trigBandPolynomial_eq_sum_fourierBlocks K c, trigTensorDifference_finset_sum]
  rw [trig_mFourierCoeff_finset_sum]
  · apply Finset.sum_eq_zero
    intro k hk
    have hk' : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
    have he : fourierBlock k (trigBandPolynomial K c) = fun y =>
        ∑ m ∈ frequencyBox ![k 0, k 1], c k m * UnitAddTorus.mFourier m y := by
      funext y
      rw [hk']
      exact fourierBlock_trigBandPolynomial_of_mem K c k hk y
    rw [he, trig_frequencyBox_separated, ← hj]
    apply trigTensorDifference_finset_separated_fourier_support _ _ _ _ _ _ _ _ hn'
    · intro i hi
      exact trig_band_polynomial_continuous (k 0) _
    · intro i hi
      exact trig_band_polynomial_continuous (k 1) _
  · intro k hk
    apply trigTensorDifference_continuous
    unfold fourierBlock
    fun_prop

/-- The actual continuous sampling piece of a finite band polynomial as an
L² class on the project torus. -/
noncomputable def trigBandPieceLp (K : Finset (Fin 2 → ℕ))
    (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ) (j : Fin 2 → ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
  ((trigTensorDifference_continuous j _ (trigBandPolynomial K c).continuous).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).toLp (trigTensorDifference j (trigBandPolynomial K c))

theorem trigBandPieceLp_ae (K : Finset (Fin 2 → ℕ))
    (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ) (j : Fin 2 → ℕ) :
    trigBandPieceLp K c j =ᵐ[volume] trigTensorDifference j (trigBandPolynomial K c) := by
  exact MemLp.coeFn_toLp _

/-- Sampling pieces of a finite polynomial have the rectangular support
required by the p=2 mixed synthesis theorem. -/
theorem trigBandPieceLp_fourier_support (K : Finset (Fin 2 → ℕ))
    (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ) (j : Fin 2 → ℕ)
    (n : Fin 2 → ℤ) (hn : ∃ i, 2 ^ (j i) < (n i).natAbs) :
    UnitAddTorus.mFourierCoeff (trigBandPieceLp K c j) n = 0 := by
  calc
    _ = UnitAddTorus.mFourierCoeff (trigTensorDifference j (trigBandPolynomial K c)) n := by
      unfold UnitAddTorus.mFourierCoeff
      exact integral_congr_ae ((trigBandPieceLp_ae K c j).mono (fun x hx => by simp only [hx]))
    _ = 0 := trigTensorDifference_trigBandPolynomial_fourier_support K c j n hn

/-- Every finite sum of actual sampling pieces of a band polynomial obeys
the mixed p=2 synthesis estimate. -/
theorem trigBandPieceLp_finite_synthesis (K : Finset (Fin 2 → ℕ))
    (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ) (t : Finset (Fin 2 → ℕ))
    (s : ℝ) (hs : 0 ≤ s) :
    mixedSobolevNorm 2 s (⇑(∑ j ∈ t, trigBandPieceLp K c j)) ≤
      (2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
        ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j *
          ((↑t : Set (Fin 2 → ℕ)).indicator (fun j => ‖trigBandPieceLp K c j‖ₑ) j)) := by
  rw [mixedSobolevNorm_two_eq_sharpBlocks]
  exact torus_rectangular_finite_synthesis (trigBandPieceLp K c) t s hs
    (fun j _ n hn => trigBandPieceLp_fourier_support K c j n hn)

/-- The weighted sequence norm of finitely many sampling pieces is the
project square-function norm of those same pieces. -/
theorem trigBandPieceLp_finset_lq_eq_square (K : Finset (Fin 2 → ℕ))
    (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ) (t : Finset (Fin 2 → ℕ)) (s : ℝ) :
    ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j *
      ((↑t : Set (Fin 2 → ℕ)).indicator (fun j => ‖trigBandPieceLp K c j‖ₑ) j)) =
    trigSquareNorm 2 s (fun j => if j ∈ t then trigTensorDifference j (trigBandPolynomial K c) else 0) := by
  classical
  rw [trigSquareNorm_two_eq_lq s _]
  · congr 1
    funext j
    by_cases hj : j ∈ t
    · simp only [hj, ↓reduceIte, ← trig_mixedWeight_eq_ofReal]
      rw [Set.indicator_of_mem (show j ∈ (↑t : Set (Fin 2 → ℕ)) from hj)]
      rw [Lp.eNorm_def, eLpNorm_congr_ae (trigBandPieceLp_ae K c j)]
    · simp [hj]
  · intro j
    by_cases hj : j ∈ t
    · simp only [hj, ↓reduceIte]
      exact (trigTensorDifference_continuous j _ (trigBandPolynomial K c).continuous).aestronglyMeasurable
    · simp only [hj, ↓reduceIte]
      exact aestronglyMeasurable_zero

/-- Restricting the sampling square function to a finite set above level N
obeys the same exponential tail decay as the full high-level tail. -/
theorem trigSquareNorm_finite_tail_le {d : ℕ} (r s : ℝ) (N : ℕ)
    (hrs : s ≤ r) (t : Finset (Fin d → ℕ))
    (ht : ∀ j ∈ t, N ≤ ∑ i, j i) (u : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ) :
    trigSquareNorm 2 s (fun j => if j ∈ t then u j else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * N)) * trigSquareNorm 2 r u := by
  classical
  unfold trigSquareNorm
  apply trig_square_lp_mono volume _ _ _ ENNReal.ofReal_ne_top 2 (by norm_num)
  intro x
  have h := trig_tail_square_tsum (fun j : Fin d → ℕ => ∑ i, j i)
    (fun j => ‖u j x‖) r s N hrs (fun _ => norm_nonneg _)
  rw [ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _) 2] at h
  apply le_trans _ h
  apply tsum_le_tsum
  intro j
  by_cases hj : j ∈ t
  · have hN := ht j hj
    simp [hj, hN]
  · simp [hj]

/-- Unconditional decay for every finite sum of actual high-level sampling
pieces of a finite project polynomial, in the exact mixed Sobolev norm. -/
theorem trigBandPieceLp_finite_tail_decay (K : Finset (Fin 2 → ℕ))
    (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ) (t : Finset (Fin 2 → ℕ))
    (N : ℕ) (ht : ∀ j ∈ t, N ≤ ∑ i, j i) (r s : ℝ)
    (hr : 1 / 2 ≤ r) (hs : 0 ≤ s) (hrs : s ≤ r) (L : ℕ) :
    mixedSobolevNorm 2 s (⇑(∑ j ∈ t, trigBandPieceLp K c j)) ≤
      (2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
      (ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * N)) *
        (((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ^ 2 *
          mixedSobolevNorm 2 r (trigBandPolynomial K c))) := by
  calc
    _ ≤ (2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
        ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j *
          ((↑t : Set (Fin 2 → ℕ)).indicator (fun j => ‖trigBandPieceLp K c j‖ₑ) j)) :=
      trigBandPieceLp_finite_synthesis K c t s hs
    _ = (2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
        trigSquareNorm 2 s (fun j => if j ∈ t then trigTensorDifference j (trigBandPolynomial K c) else 0) := by
      rw [trigBandPieceLp_finset_lq_eq_square]
    _ ≤ (2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * N)) *
          trigSquareNorm 2 r (fun j => trigTensorDifference j (trigBandPolynomial K c))) := by
      gcongr
      exact trigSquareNorm_finite_tail_le r s N hrs t ht _
    _ ≤ _ := by
      gcongr
      exact trigBandPolynomial_sampling_analysis r hr L K c

/-- The finite two-dimensional index box as a Cartesian image. -/
theorem trig_indexBox_two (M : ℕ) :
    Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1)) =
      ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).image
        (fun p : ℕ × ℕ => ![p.1, p.2]) := by
  classical
  ext j
  simp only [Fintype.mem_piFinset, Finset.mem_image]
  constructor
  · intro hj
    refine ⟨(j 0, j 1), Finset.mem_product.mpr ⟨hj 0, hj 1⟩, ?_⟩
    funext i; fin_cases i <;> rfl
  · rintro ⟨⟨a, b⟩, hp, rfl⟩ i
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    fin_cases i
    · simpa using ha
    · simpa using hb

/-- The tensor hierarchy telescopes on a separated function to the product
of the two corresponding interpolants. -/
theorem trigTensorDifference_box_telescope (M : ℕ) (f g : UnitAddCircle → ℂ)
    (x : UnitAddTorus (Fin 2)) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1)),
      trigTensorDifference j (fun y : UnitAddTorus (Fin 2) => f (y 0) * g (y 1)) x =
        trigInterpolant M f (x 0) * trigInterpolant M g (x 1) := by
  classical
  rw [trig_indexBox_two, Finset.sum_image]
  · rw [Finset.sum_product]
    simp_rw [trigTensorDifference_separated]
    simp only [← Finset.mul_sum, trigDifference_telescope]
    rw [← Finset.sum_mul, trigDifference_telescope]
  · intro a ha b hb hab
    exact Prod.ext (congrFun hab 0) (congrFun hab 1)

/-- The box hierarchy reconstructs a finite separated sum when the two
univariate level-M interpolants reproduce its factors. -/
theorem trigTensorDifference_box_reconstruct_separated {ι : Type*} (s : Finset ι) (M : ℕ)
    (f g : ι → UnitAddCircle → ℂ)
    (hf : ∀ i ∈ s, trigInterpolant M (f i) = f i)
    (hg : ∀ i ∈ s, trigInterpolant M (g i) = g i) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1)),
      trigTensorDifference j (∑ i ∈ s, fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1)) =
        ∑ i ∈ s, fun y : UnitAddTorus (Fin 2) => f i (y 0) * g i (y 1) := by
  funext x
  simp only [Finset.sum_apply, trigTensorDifference_finset_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [trigTensorDifference_box_telescope, hf i hi, hg i hi]

/-- The box hierarchy exactly reconstructs a project sharp block once
both of its coordinate bands fit into the terminal interpolation modes. -/
theorem trigTensorDifference_box_reconstruct_block (M : ℕ) (k : Fin 2 → ℕ)
    (hM : ∀ i, k i + 1 ≤ M) (f : UnitAddTorus (Fin 2) → ℂ) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1)),
      trigTensorDifference j (fourierBlock k f) = fourierBlock k f := by
  have hk : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
  have he : fourierBlock k f = ∑ i ∈ frequencyBand (k 0), fun y : UnitAddTorus (Fin 2) =>
      (∑ n ∈ frequencyBand (k 0), (if n = i then (1 : ℂ) else 0) •
        (AddCircle.fourier n : UnitAddCircle → ℂ)) (y 0) *
      (∑ m ∈ frequencyBand (k 1), UnitAddTorus.mFourierCoeff f ![i, m] •
        (AddCircle.fourier m : UnitAddCircle → ℂ)) (y 1) := by
    change (fun y => ∑ n ∈ frequencyBox k, UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n y) = _
    rw [← hk]
    exact trig_frequencyBox_separated (k 0) (k 1) (UnitAddTorus.mFourierCoeff f)
  rw [he]
  apply trigTensorDifference_box_reconstruct_separated
  · intro i hi
    exact trigInterpolant_reproduces_modes M _ _ (frequencyBand_subset_trigModes (k 0) M (hM 0))
  · intro i hi
    exact trigInterpolant_reproduces_modes M _ _ (frequencyBand_subset_trigModes (k 1) M (hM 1))

/-- The box hierarchy reconstructs any finite project band polynomial once
its box contains all input bands. -/
theorem trigTensorDifference_box_reconstruct_polynomial (M : ℕ)
    (K : Finset (Fin 2 → ℕ)) (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ)
    (hM : ∀ k ∈ K, ∀ i, k i + 1 ≤ M) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1)),
      trigTensorDifference j (trigBandPolynomial K c) = (trigBandPolynomial K c : UnitAddTorus (Fin 2) → ℂ) := by
  rw [trigBandPolynomial_eq_sum_fourierBlocks K c]
  simp_rw [trigTensorDifference_finset_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  exact trigTensorDifference_box_reconstruct_block M k (hM k hk) (trigBandPolynomial K c)

/-- The project sparse index set is contained in every coordinate box
whose level is at least N. -/
theorem trigIndexSet_subset_box (N M : ℕ) (hNM : N ≤ M) :
    trigIndexSet 2 N ⊆ Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1)) := by
  intro j hj
  have hsum := (mem_trigIndexSet j).1 hj
  simp only [Fintype.mem_piFinset, Finset.mem_range]
  intro i
  have hi : j i ≤ ∑ i, j i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The exact sparse-grid error of a finite band polynomial is the finite
sum of its high-level sampling pieces inside a sufficiently large box. -/
theorem trigBandPolynomial_sparseGrid_residual (N M : ℕ) (hNM : N ≤ M)
    (K : Finset (Fin 2 → ℕ)) (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ)
    (hM : ∀ k ∈ K, ∀ i, k i + 1 ≤ M) :
    (fun x => trigBandPolynomial K c x - trigSparseGrid N (trigBandPolynomial K c) x) =
      ∑ j ∈ (Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1)) \ trigIndexSet 2 N),
        trigTensorDifference j (trigBandPolynomial K c) := by
  classical
  let B := Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1))
  have hsub : trigIndexSet 2 N ⊆ B := trigIndexSet_subset_box N M hNM
  have hrec := trigTensorDifference_box_reconstruct_polynomial M K c hM
  change (∑ j ∈ B, trigTensorDifference j (trigBandPolynomial K c)) = _ at hrec
  have hsplit := Finset.sum_sdiff hsub (f := fun j => trigTensorDifference j (trigBandPolynomial K c))
  funext x
  have hx := congrFun hrec x
  have hs := congrFun hsplit x
  simp only [Finset.sum_apply, Pi.add_apply] at hx hs ⊢
  change trigBandPolynomial K c x - (∑ j ∈ trigIndexSet 2 N,
    trigTensorDifference j (trigBandPolynomial K c) x) = _
  rw [← hx, ← hs]
  abel

/-- The actual sparse-grid residual of every finite project polynomial obeys
the manuscript's p=2 mixed recovery estimate. -/
theorem trigBandPolynomial_sparseGrid_recovery (N M : ℕ) (hNM : N ≤ M)
    (K : Finset (Fin 2 → ℕ)) (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ)
    (hM : ∀ k ∈ K, ∀ i, k i + 1 ≤ M) (r s : ℝ)
    (hr : 1 / 2 ≤ r) (hs : 0 ≤ s) (hrs : s ≤ r) (L : ℕ) :
    mixedSobolevNorm 2 s (fun x => trigBandPolynomial K c x - trigSparseGrid N (trigBandPolynomial K c) x) ≤
      (2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
      (ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * (N + 1))) *
        (((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ^ 2 *
          mixedSobolevNorm 2 r (trigBandPolynomial K c))) := by
  classical
  let t := Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1)) \ trigIndexSet 2 N
  have ht : ∀ j ∈ t, N + 1 ≤ ∑ i, j i := by
    intro j hj
    have hj' : j ∉ trigIndexSet 2 N := (Finset.mem_sdiff.mp hj).2
    have hn : ¬ (∑ i, j i) ≤ N := by simpa only [mem_trigIndexSet] using hj'
    omega
  have he := trigBandPolynomial_sparseGrid_residual N M hNM K c hM
  change (fun x => trigBandPolynomial K c x - trigSparseGrid N (trigBandPolynomial K c) x) =
    ∑ j ∈ t, trigTensorDifference j (trigBandPolynomial K c) at he
  have hae : (fun x => trigBandPolynomial K c x - trigSparseGrid N (trigBandPolynomial K c) x) =ᵐ[volume]
      ⇑(∑ j ∈ t, trigBandPieceLp K c j) := by
    rw [he]
    exact ((Lp.coeFn_finsetSum t (trigBandPieceLp K c)).trans
      (eventuallyEq_sum fun j _ => trigBandPieceLp_ae K c j)).symm
  rw [mixedSobolevNorm_congr_ae hae]
  simpa only [Nat.cast_add, Nat.cast_one] using
    trigBandPieceLp_finite_tail_decay K c t (N + 1) ht r s hr hs hrs L

/-- Unconditional finite-polynomial p=2 sparse-grid recovery, with no
terminal box parameter exposed in the statement. -/
theorem trigBandPolynomial_sparseGrid_recovery_unconditional (N : ℕ)
    (K : Finset (Fin 2 → ℕ)) (c : (Fin 2 → ℕ) → (Fin 2 → ℤ) → ℂ)
    (r s : ℝ) (hr : 1 / 2 ≤ r) (hs : 0 ≤ s) (hrs : s ≤ r) (L : ℕ) :
    mixedSobolevNorm 2 s (fun x => trigBandPolynomial K c x - trigSparseGrid N (trigBandPolynomial K c) x) ≤
      (2 * ENNReal.almostDiagonalConst s 1) ^ 2 *
      (ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * (N + 1))) *
        (((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ^ 2 *
          mixedSobolevNorm 2 r (trigBandPolynomial K c))) := by
  let M := N + ∑ k ∈ K, ∑ i : Fin 2, (k i + 1)
  have hNM : N ≤ M := by dsimp [M]; omega
  have hM : ∀ k ∈ K, ∀ i, k i + 1 ≤ M := by
    intro k hk i
    have hi : k i + 1 ≤ ∑ i : Fin 2, (k i + 1) :=
      Finset.single_le_sum (f := fun i : Fin 2 => k i + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hk' : (∑ i : Fin 2, (k i + 1)) ≤ ∑ k ∈ K, ∑ i : Fin 2, (k i + 1) :=
      Finset.single_le_sum (f := fun k : Fin 2 → ℕ => ∑ i : Fin 2, (k i + 1))
        (fun _ _ => Nat.zero_le _) hk
    dsimp [M]
    omega
  exact trigBandPolynomial_sparseGrid_recovery N M hNM K c hM r s hr hs hrs L

/-- The project mixed p=2 norm is lower semicontinuous under L² convergence. -/
theorem mixedSobolevNorm_two_le_of_tendsto {d : ℕ} (s : ℝ)
    (F : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (G : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hlim : Filter.Tendsto F Filter.atTop (𝓝 G)) (B : ℝ≥0∞)
    (hbound : ∀ m, mixedSobolevNorm 2 s (F m) ≤ B) :
    mixedSobolevNorm 2 s G ≤ B := by
  rw [mixedSobolevNorm_two_eq_sharpBlocks]
  refine ENNReal.lqNorm_le_of_tendsto
    (a := fun m k => Rd.mixedWeight s k * ‖torusSharpBlockCLM k (F m)‖ₑ)
    (d := fun _ => B) ?_ tendsto_const_nhds ?_
  · intro k
    exact ((ENNReal.continuous_const_mul (Rd.mixedWeight_ne_top s k)).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp ((torusSharpBlockCLM k).continuous.tendsto _ |>.comp hlim))
  · exact Filter.Eventually.of_forall fun m => by
      rw [← mixedSobolevNorm_two_eq_sharpBlocks]
      exact hbound m

end SparseGridCertificate
