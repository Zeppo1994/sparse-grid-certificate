import HarmonicAnalysis.VectorValued.Burkholder.Conjugate
import SparseGridCertificate.TrigVector

open MeasureTheory BanachProbability HarmonicAnalysis AddCircle
open scoped ENNReal

namespace SparseGridCertificate

/-- The periodic conjugate Fourier polynomial. -/
noncomputable def trigConjugatePolynomial (c : ℤ →₀ ℂ) (t : UnitAddCircle) : ℂ :=
  c.sum fun n x => AddCircle.fourier n t • (-Complex.I * (n.sign : ℂ)) • x

/-- The mean of a circle polynomial is bounded by its Lp norm. -/
theorem trig_circPoly_zero_coeff_le (c : ℤ →₀ ℂ) (p : ℝ) (hp : 1 ≤ p) :
    ‖c 0‖ₑ ≤ eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle := by
  have hmean : (∫ t, circPoly c t ∂haarAddCircle) = c 0 := by
    simpa using integral_fourier_smul_circPoly c 0
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
  calc
    ‖c 0‖ₑ = ‖∫ t, circPoly c t ∂haarAddCircle‖ₑ := by rw [hmean]
    _ ≤ ∫⁻ t, ‖circPoly c t‖ₑ ∂haarAddCircle := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (circPoly c) 1 haarAddCircle :=
      (eLpNorm_one_eq_lintegral_eNorm (continuous_circPoly c).aestronglyMeasurable).symm
    _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le hp'

/-- Subtracting the constant coefficient costs at most a factor two. -/
theorem trig_circPoly_centered_le (c : ℤ →₀ ℂ) (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (circPoly (c - Finsupp.single 0 (c 0))) (ENNReal.ofReal p) haarAddCircle ≤
      2 * eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp')
  have he : circPoly (c - Finsupp.single 0 (c 0)) =
      circPoly c - (fun _ => c 0) := by
    funext t
    simp only [circPoly, Finsupp.sum_sub_index (fun n x y => smul_sub _ x y),
      Finsupp.sum_single_index, AddCircle.fourier_zero, ContinuousMap.one_apply, one_smul,
      Pi.sub_apply]
  rw [he]
  calc
    _ ≤ eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle +
        eLpNorm (fun _ : UnitAddCircle => c 0) (ENNReal.ofReal p) haarAddCircle :=
      eLpNorm_sub_le hp'
    _ = eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle + ‖c 0‖ₑ := by
      rw [eLpNorm_const (c 0) hp0 (IsProbabilityMeasure.ne_zero haarAddCircle)]
      simp
    _ ≤ _ := by
      have h := trig_circPoly_zero_coeff_le c p hp
      calc
        _ ≤ eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle +
            eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle := by simpa [add_comm] using add_le_add_left h (eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle)
        _ = _ := (two_mul _).symm

/-- The conjugate operator is bounded on every circle polynomial, including
those with nonzero mean. -/
theorem trig_conjugatePolynomial_le (c : ℤ →₀ ℂ) (p : ℝ) (hp : 1 < p) :
    eLpNorm (trigConjugatePolynomial c) (ENNReal.ofReal p) haarAddCircle ≤
      (2 * (umdConst ℂ p) ^ 2) * eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle := by
  let c₀ : ℤ →₀ ℂ := c - Finsupp.single 0 (c 0)
  have hzero : c₀ 0 = 0 := by simp [c₀]
  have he : trigConjugatePolynomial c₀ = trigConjugatePolynomial c := by
    funext t
    simp only [trigConjugatePolynomial, c₀]
    rw [Finsupp.sum_sub_index (h := fun (n : ℤ) (x : ℂ) => AddCircle.fourier n t • (-Complex.I * (n.sign : ℂ)) • x) (by intros; simp only [smul_sub])]
    simp
  have h := eLpNorm_conj_circPoly_le hp (isUMDBound_umdConst hp) c₀ hzero
  change eLpNorm (trigConjugatePolynomial c₀) _ _ ≤ _ at h
  rw [he] at h
  calc
    _ ≤ (umdConst ℂ p) ^ 2 * eLpNorm (circPoly c₀) (ENNReal.ofReal p) haarAddCircle := h
    _ ≤ (umdConst ℂ p) ^ 2 *
        (2 * eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle) :=
      by gcongr; exact trig_circPoly_centered_le c p hp.le
    _ = _ := by ac_rfl

/-- The nonnegative-frequency Riesz projection in conjugate-operator form. -/
noncomputable def trigRieszPolynomial (c : ℤ →₀ ℂ) (t : UnitAddCircle) : ℂ :=
  (1 / 2 : ℂ) • (circPoly c t + Complex.I • trigConjugatePolynomial c t + c 0)

set_option maxHeartbeats 1000000 in
/-- The Riesz projection is bounded uniformly over all circle polynomials. -/
theorem trig_rieszPolynomial_le (c : ℤ →₀ ℂ) (p : ℝ) (hp : 1 < p) :
    eLpNorm (trigRieszPolynomial c) (ENNReal.ofReal p) haarAddCircle ≤
      (2 + 2 * (umdConst ℂ p) ^ 2) * eLpNorm (circPoly c) (ENNReal.ofReal p) haarAddCircle := by
  let q := ENNReal.ofReal p
  let A := eLpNorm (circPoly c) q haarAddCircle
  let H := trigConjugatePolynomial c
  have hpq : (1 : ℝ≥0∞) ≤ q := by dsimp [q]; simpa using hp.le
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hpq)
  have hc : eLpNorm (fun _ : UnitAddCircle => c 0) q haarAddCircle ≤ A := by
    rw [eLpNorm_const (c 0) hq0 (IsProbabilityMeasure.ne_zero haarAddCircle)]
    simpa [A, q] using trig_circPoly_zero_coeff_le c p hp.le
  have hH : eLpNorm H q haarAddCircle ≤ (2 * (umdConst ℂ p) ^ 2) * A := by
    simpa [H, A, q] using trig_conjugatePolynomial_le c p hp
  have hI : eLpNorm (Complex.I • H) q haarAddCircle = eLpNorm H q haarAddCircle := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    norm_num
  let G : UnitAddCircle → ℂ := circPoly c + Complex.I • H + fun _ => c 0
  have hsum : eLpNorm G q haarAddCircle ≤ (2 + 2 * (umdConst ℂ p) ^ 2) * A := by
    calc
      _ ≤ eLpNorm (circPoly c + Complex.I • H) q haarAddCircle +
          eLpNorm (fun _ : UnitAddCircle => c 0) q haarAddCircle := eLpNorm_add_le hpq
      _ ≤ (A + eLpNorm (Complex.I • H) q haarAddCircle) + A :=
        add_le_add (eLpNorm_add_le hpq) hc
      _ ≤ (A + (2 * (umdConst ℂ p) ^ 2) * A) + A := by rw [hI]; simpa [add_assoc, add_comm, add_left_comm] using add_le_add_right (add_le_add_left hH A) A
      _ = _ := by simp only [add_mul, two_mul]; ac_rfl
  have he : trigRieszPolynomial c = (1 / 2 : ℂ) • G := rfl
  rw [he, eLpNorm_const_smul]
  calc
    _ ≤ 1 * eLpNorm G q haarAddCircle := mul_le_mul_left hhalf _
    _ = _ := one_mul _
    _ ≤ _ := hsum

/-- The conjugate-operator formula is exactly the sharp projection onto
nonnegative Fourier frequencies. -/
theorem trigRieszPolynomial_eq_nonnegative (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    trigRieszPolynomial c t = c.sum (fun n x => if 0 ≤ n then AddCircle.fourier n t * x else 0) := by
  classical
  have hz : c 0 = c.sum (fun n x => if n = 0 then x else 0) := by
    symm
    simpa using (Finsupp.sum_eq_single (f := c) (g := fun n x => if n = 0 then x else 0)
      0 (by intros; simp_all) (by simp))
  rw [trigRieszPolynomial, circPoly, trigConjugatePolynomial, hz]
  simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · have hs : n.sign = -1 := Int.sign_eq_neg_one_of_neg hneg
    simp only [if_neg (ne_of_lt hneg), if_neg (not_le_of_gt hneg), hs, Int.cast_neg,
      Int.cast_one]
    have hI := Complex.I_mul_I
    ring_nf
    simp [hI]
  · subst n
    simp [AddCircle.fourier_zero]
    ring
  · have hs : n.sign = 1 := Int.sign_eq_one_of_pos hpos
    simp only [if_neg (ne_of_gt hpos), if_pos hpos.le, hs, Int.cast_one]
    have hI := Complex.I_mul_I
    ring_nf
    simp [hI]
    ring

/-- Synthesis of a finite circle Fourier polynomial as a continuous map. -/
noncomputable def trigContinuousSynthesis : (ℤ →₀ ℂ) →ₗ[ℂ] C(UnitAddCircle, ℂ) :=
  Finsupp.linearCombination ℂ (fun n => AddCircle.fourier n)

/-- Synthesis after retaining only nonnegative frequencies. -/
noncomputable def trigPositiveContinuousSynthesis : (ℤ →₀ ℂ) →ₗ[ℂ] C(UnitAddCircle, ℂ) :=
  Finsupp.linearCombination ℂ (fun n => if 0 ≤ n then AddCircle.fourier n else 0)

theorem trigContinuousSynthesis_apply (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    trigContinuousSynthesis c t = circPoly c t := by
  simp [trigContinuousSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    circPoly, Finset.sum_apply, smul_eq_mul, mul_comm]

theorem trigPositiveContinuousSynthesis_apply (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    trigPositiveContinuousSynthesis c t = trigRieszPolynomial c t := by
  rw [trigRieszPolynomial_eq_nonnegative]
  simp only [trigPositiveContinuousSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    ContinuousMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hn0 : 0 ≤ n <;> simp [hn0, smul_eq_mul, mul_comm]

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The dense Fourier-polynomial inclusion into the circle Lp space. -/
noncomputable def trigLpSynthesis : (ℤ →₀ ℂ) →ₗ[ℂ] Lp ℂ q (haarAddCircle : Measure UnitAddCircle) :=
  (ContinuousMap.toLp q (haarAddCircle : Measure UnitAddCircle) ℂ).toLinearMap.comp trigContinuousSynthesis

/-- The sharp positive-frequency map on Fourier polynomials in Lp. -/
noncomputable def trigPositiveLpSynthesis : (ℤ →₀ ℂ) →ₗ[ℂ] Lp ℂ q (haarAddCircle : Measure UnitAddCircle) :=
  (ContinuousMap.toLp q (haarAddCircle : Measure UnitAddCircle) ℂ).toLinearMap.comp trigPositiveContinuousSynthesis

theorem trigLpSynthesis_dense (hq : q ≠ ∞) : DenseRange (trigLpSynthesis q) := by
  have he : trigLpSynthesis q = Finsupp.linearCombination ℂ (AddCircle.fourierLp q) := by
    ext n
    simp [trigLpSynthesis, trigContinuousSynthesis, AddCircle.fourierLp]
  rw [he]
  change Dense (Set.range (Finsupp.linearCombination ℂ (AddCircle.fourierLp q)))
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (AddCircle.span_fourierLp_closure_eq_top hq)

/-- The project Lp polynomial maps satisfy the sharp projection estimate. -/
theorem trigPositiveLpSynthesis_eNorm_le (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (c : ℤ →₀ ℂ) :
    ‖trigPositiveLpSynthesis (ENNReal.ofReal p) c‖ₑ ≤
      (2 + 2 * (umdConst ℂ p) ^ 2) * ‖trigLpSynthesis (ENNReal.ofReal p) c‖ₑ := by
  have hpos : (trigPositiveLpSynthesis (ENNReal.ofReal p) c : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
      trigRieszPolynomial c := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (𝕜 := ℂ) (haarAddCircle : Measure UnitAddCircle)
      (trigPositiveContinuousSynthesis c)] with t ht
    exact ht.trans (trigPositiveContinuousSynthesis_apply c t)
  have hall : (trigLpSynthesis (ENNReal.ofReal p) c : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
      circPoly c := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (𝕜 := ℂ) (haarAddCircle : Measure UnitAddCircle)
      (trigContinuousSynthesis c)] with t ht
    exact ht.trans (trigContinuousSynthesis_apply c t)
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hpos, eLpNorm_congr_ae hall]
  exact trig_rieszPolynomial_le c p hp

/-- The uniform projection constant is finite for every `p > 1`. -/
theorem trigRieszConstant_ne_top (p : ℝ) (hp : 1 < p) :
    (2 + 2 * (umdConst ℂ p) ^ 2 : ℝ≥0∞) ≠ ∞ := by
  have hβ : umdConst ℂ p ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (umdConst_le_of_innerProductSpace hp)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofNat_ne_top,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top hβ)⟩

/-- A real norm form suitable for extending from Fourier polynomials. -/
theorem trigPositiveLpSynthesis_norm_le (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (c : ℤ →₀ ℂ) :
    ‖trigPositiveLpSynthesis (ENNReal.ofReal p) c‖ ≤
      (2 + 2 * (umdConst ℂ p) ^ 2).toReal * ‖trigLpSynthesis (ENNReal.ofReal p) c‖ := by
  have h := trigPositiveLpSynthesis_eNorm_le p hp c
  have hfin := trigRieszConstant_ne_top p hp
  have hh := (ENNReal.toReal_le_toReal eNorm_ne_top (ENNReal.mul_ne_top hfin eNorm_ne_top)).2 h
  simpa [ENNReal.toReal_mul, ← ofReal_norm] using hh

/-- The nonnegative-frequency Riesz projection on the full circle Lp space. -/
noncomputable def trigRieszLp (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle) :=
  (trigPositiveLpSynthesis (ENNReal.ofReal p)).extendOfNorm (trigLpSynthesis (ENNReal.ofReal p))

/-- The extended projector agrees with sharp positive frequency selection on
all finite Fourier polynomials. -/
theorem trigRieszLp_synthesis (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (c : ℤ →₀ ℂ) :
    trigRieszLp p (trigLpSynthesis (ENNReal.ofReal p) c) =
      trigPositiveLpSynthesis (ENNReal.ofReal p) c := by
  apply LinearMap.extendOfNorm_eq (trigLpSynthesis_dense (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
  exact ⟨_, trigPositiveLpSynthesis_norm_le p hp⟩

/-- A finite operator norm bound for the full periodic Riesz projection. -/
theorem trigRieszLp_norm_le (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖trigRieszLp p‖ ≤ (2 + 2 * (umdConst ℂ p) ^ 2).toReal := by
  apply LinearMap.opNorm_extendOfNorm_le (trigLpSynthesis_dense (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    ENNReal.toReal_nonneg
  exact trigPositiveLpSynthesis_norm_le p hp

/-- Modulation by a circle character as an Lp operator. -/
noncomputable def trigLpModulation (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℤ) :
    Lp ℂ q (haarAddCircle : Measure UnitAddCircle) →L[ℂ] Lp ℂ q (haarAddCircle : Measure UnitAddCircle) :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (haarAddCircle : Measure UnitAddCircle) ∞ q q)
    (AddCircle.fourierLp ∞ n)

theorem trigLpModulation_ae (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℤ)
    (f : Lp ℂ q (haarAddCircle : Measure UnitAddCircle)) :
    trigLpModulation q n f =ᵐ[haarAddCircle] fun x => AddCircle.fourier n x * f x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := q) (AddCircle.fourierLp ∞ n) f,
    AddCircle.coeFn_fourierLp ∞ n] with x hx hy
  rw [trigLpModulation, ContinuousLinearMap.holderL_apply_apply, hx, hy]
  rfl

/-- Circle modulation preserves every Lp norm. -/
theorem trigLpModulation_norm (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℤ)
    (f : Lp ℂ q (haarAddCircle : Measure UnitAddCircle)) : ‖trigLpModulation q n f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [trigLpModulation_ae q n f] with x hx
  rw [hx, norm_mul, norm_fourier_apply_eq_one, one_mul]

/-- The modulation operator has norm at most one. -/
theorem trigLpModulation_opNorm_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℤ) :
    ‖trigLpModulation q n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simp [trigLpModulation_norm]

/-- Modulating a Fourier character shifts its frequency exactly. -/
theorem trigLpModulation_fourier (q : ℝ≥0∞) [Fact (1 ≤ q)] (m n : ℤ) :
    trigLpModulation q m (AddCircle.fourierLp q n) = AddCircle.fourierLp q (m + n) := by
  apply Lp.ext
  filter_upwards [trigLpModulation_ae q m (AddCircle.fourierLp q n),
    AddCircle.coeFn_fourierLp q n, AddCircle.coeFn_fourierLp q (m + n)] with x hmod hn hmn
  rw [hmod, hn, hmn, AddCircle.fourier_add]

/-- The full Riesz projection acts by the exact frequency indicator. -/
theorem trigRieszLp_fourier (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (n : ℤ) :
    trigRieszLp p (AddCircle.fourierLp (ENNReal.ofReal p) n) =
      if 0 ≤ n then AddCircle.fourierLp (ENNReal.ofReal p) n else 0 := by
  have h := trigRieszLp_synthesis p hp (Finsupp.single n (1 : ℂ))
  by_cases hn : 0 ≤ n <;>
    simpa [hn, trigLpSynthesis, trigPositiveLpSynthesis, trigContinuousSynthesis,
      trigPositiveContinuousSynthesis, Finsupp.linearCombination_single, AddCircle.fourierLp] using h

/-- Projection onto frequencies at least `a`, obtained by modulation. -/
noncomputable def trigLpHalfLine (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (a : ℤ) :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle) :=
  (trigLpModulation (ENNReal.ofReal p) a).comp
    ((trigRieszLp p).comp (trigLpModulation (ENNReal.ofReal p) (-a)))

/-- Sharp projection onto the half-open integer interval `[a,b)`. -/
noncomputable def trigLpInterval (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (a b : ℤ) :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle) :=
  trigLpHalfLine p a - trigLpHalfLine p b

/-- Every interval projection has one uniform operator bound, independent of
its endpoints. -/
theorem trigLpInterval_norm_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (a b : ℤ) :
    ‖trigLpInterval p a b‖ ≤ 2 * ‖trigRieszLp p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have hh (k : ℤ) : ‖trigLpHalfLine p k f‖ ≤ ‖trigRieszLp p‖ * ‖f‖ := by
    change ‖trigLpModulation _ k (trigRieszLp p (trigLpModulation _ (-k) f))‖ ≤ _
    rw [trigLpModulation_norm]
    exact (trigRieszLp p).le_opNorm _ |>.trans_eq (by rw [trigLpModulation_norm])
  calc
    _ ≤ ‖trigLpHalfLine p a f‖ + ‖trigLpHalfLine p b f‖ := norm_sub_le _ _
    _ ≤ ‖trigRieszLp p‖ * ‖f‖ + ‖trigRieszLp p‖ * ‖f‖ := add_le_add (hh a) (hh b)
    _ = _ := by ring

/-- The shifted half-line projection keeps precisely the frequencies ≥ a. -/
theorem trigLpHalfLine_fourier (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (a n : ℤ) :
    trigLpHalfLine p a (AddCircle.fourierLp (ENNReal.ofReal p) n) =
      if a ≤ n then AddCircle.fourierLp (ENNReal.ofReal p) n else 0 := by
  change trigLpModulation _ a (trigRieszLp p (trigLpModulation _ (-a)
    (AddCircle.fourierLp _ n))) = _
  rw [trigLpModulation_fourier, trigRieszLp_fourier p hp]
  by_cases h : a ≤ n
  · have h' : 0 ≤ -a + n := by omega
    simp [h, h', trigLpModulation_fourier]
  · have h' : ¬ 0 ≤ -a + n := by omega
    simp [h, h']

/-- The interval operator is exactly the sharp multiplier on every character. -/
theorem trigLpInterval_fourier (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (a b n : ℤ) (hab : a ≤ b) :
    trigLpInterval p a b (AddCircle.fourierLp (ENNReal.ofReal p) n) =
      if a ≤ n ∧ n < b then AddCircle.fourierLp (ENNReal.ofReal p) n else 0 := by
  change trigLpHalfLine p a (AddCircle.fourierLp _ n) - trigLpHalfLine p b (AddCircle.fourierLp _ n) = _
  rw [trigLpHalfLine_fourier p hp, trigLpHalfLine_fourier p hp]
  by_cases ha : a ≤ n <;> by_cases hb : b ≤ n <;>
    simp [ha, hb, show (n < b) ↔ ¬ b ≤ n by omega] <;> omega

/-- The shifted sharp half-line projections obey one vector-valued Lp
estimate uniformly in the chosen endpoints. -/
theorem trigLpHalfLine_vector_le (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (a : ℕ → ℤ) (u : ℕ → Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle)) :
    eLpNorm (fun x => (∑' i, ‖trigLpHalfLine p (a i) (u i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        (ENNReal.ofReal p) haarAddCircle ≤
      3 * ‖trigRieszLp p‖ₑ * (m : ℝ≥0∞) *
        eLpNorm (fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) haarAddCircle := by
  apply trig_vector_operator_tsum_modulated ENNReal.ofReal_ne_top m hm hpm (trigRieszLp p)
    u (fun i => trigLpModulation (ENNReal.ofReal p) (-(a i)) (u i))
    (fun i => trigLpHalfLine p (a i) (u i))
  · intro i
    filter_upwards [trigLpModulation_ae (ENNReal.ofReal p) (-(a i)) (u i)] with x hx
    rw [hx, norm_mul, norm_fourier_apply_eq_one, one_mul]
  · intro i
    change ∀ᵐ x ∂haarAddCircle,
      ‖trigLpModulation _ (a i) (trigRieszLp p (trigLpModulation _ (-(a i)) (u i))) x‖ = _
    filter_upwards [trigLpModulation_ae (ENNReal.ofReal p) (a i)
      (trigRieszLp p (trigLpModulation _ (-(a i)) (u i)))] with x hx
    rw [hx, norm_mul, norm_fourier_apply_eq_one, one_mul]

/-- The infinite Euclidean square sum obeys the triangle inequality. -/
theorem trig_square_tsum_sub_le (u v : ℕ → ℂ) :
    (∑' i, ‖u i - v i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
      (∑' i, ‖u i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) + (∑' i, ‖v i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  have he (f : ℕ → ℂ) : eLpNorm f 2 Measure.count =
      (∑' i, ‖f i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (measurable_of_countable f).aestronglyMeasurable, lintegral_count]
    norm_num [ENNReal.rpow_two]
  change (∑' i, ‖(u - v) i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤ _
  rw [← he (u - v), ← he u, ← he v]
  exact eLpNorm_sub_le (by norm_num)

/-- The square-function estimate for independently chosen finite frequency
intervals, uniform in every endpoint. -/
theorem trigLpInterval_vector_le (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (a b : ℕ → ℤ) (u : ℕ → Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle)) :
    eLpNorm (fun x => (∑' i, ‖trigLpInterval p (a i) (b i) (u i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        (ENNReal.ofReal p) haarAddCircle ≤
      (2 * (3 * ‖trigRieszLp p‖ₑ * (m : ℝ≥0∞))) *
        eLpNorm (fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) haarAddCircle := by
  let A : UnitAddCircle → ℝ≥0∞ := fun x =>
    (∑' i, ‖trigLpHalfLine p (a i) (u i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  let B : UnitAddCircle → ℝ≥0∞ := fun x =>
    (∑' i, ‖trigLpHalfLine p (b i) (u i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  let C : UnitAddCircle → ℝ≥0∞ := fun x =>
    (∑' i, ‖trigLpInterval p (a i) (b i) (u i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hC : AEStronglyMeasurable C haarAddCircle :=
    ((AEMeasurable.tsum fun i => (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂haarAddCircle, C x ≤ A x + B x := by
    filter_upwards [ae_all_iff.2 (fun i => Lp.coeFn_sub (trigLpHalfLine p (a i) (u i))
      (trigLpHalfLine p (b i) (u i)))] with x hx
    dsimp [A, B, C]
    convert trig_square_tsum_sub_le (fun i => trigLpHalfLine p (a i) (u i) x)
      (fun i => trigLpHalfLine p (b i) (u i) x) using 1
    congr 2
    funext i
    rw [show trigLpInterval p (a i) (b i) (u i) =
      trigLpHalfLine p (a i) (u i) - trigLpHalfLine p (b i) (u i) from rfl, hx i]
    rfl
  calc
    eLpNorm C _ _ ≤ eLpNorm (A + B) _ _ := by
      apply eLpNorm_mono_eNorm_ae hC
      filter_upwards [hpoint] with x hx
      simpa only [eNorm_eq_self, Pi.add_apply] using hx
    _ ≤ eLpNorm A _ _ + eLpNorm B _ _ := eLpNorm_add_le Fact.out
    _ ≤ (3 * ‖trigRieszLp p‖ₑ * (m : ℝ≥0∞) *
        eLpNorm (fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) _ _) +
        (3 * ‖trigRieszLp p‖ₑ * (m : ℝ≥0∞) *
        eLpNorm (fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) _ _) :=
      add_le_add (trigLpHalfLine_vector_le p hp m hm hpm a u)
        (trigLpHalfLine_vector_le p hp m hm hpm b u)
    _ = _ := by simp [two_mul, mul_add, add_mul]

/-- The coefficient filter for a half-open interval, as a linear map. -/
noncomputable def trigIntervalFilter (a b : ℤ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) where
  toFun c := c.filter (fun n => a ≤ n ∧ n < b)
  map_add' c d := Finsupp.filter_add
  map_smul' z c := Finsupp.filter_smul

/-- The interval operator selects the corresponding coefficients of every
finite Fourier polynomial. -/
theorem trigLpInterval_synthesis (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (a b : ℤ) (hab : a ≤ b) (c : ℤ →₀ ℂ) :
    trigLpInterval p a b (trigLpSynthesis (ENNReal.ofReal p) c) =
      trigLpSynthesis (ENNReal.ofReal p) (trigIntervalFilter a b c) := by
  have h : (trigLpInterval p a b).toLinearMap.comp (trigLpSynthesis (ENNReal.ofReal p)) =
      (trigLpSynthesis (ENNReal.ofReal p)).comp (trigIntervalFilter a b) := by
    ext n
    by_cases hn : a ≤ n ∧ n < b <;>
      simp [hn, trigLpSynthesis, trigContinuousSynthesis, trigIntervalFilter,
        Finsupp.linearCombination_single, Finsupp.filter_single_of_pos,
        Finsupp.filter_single_of_neg, AddCircle.fourierLp, trigLpInterval_fourier p hp a b n hab]
  exact LinearMap.congr_fun h c

end SparseGridCertificate
