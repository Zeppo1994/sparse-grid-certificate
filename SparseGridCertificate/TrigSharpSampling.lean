import SparseGridCertificate.TrigPeriodicRiesz
import SparseGridCertificate.TrigSmoothSampling
import TauCeti.MeasureTheory.Function.LpSeminorm.SquareSum

open MeasureTheory HarmonicAnalysis AddCircle
open scoped ENNReal

namespace SparseGridCertificate

/-- Lower endpoint of the true interpolation frequency interval. -/
def trigModeLower (j : ℕ) : ℤ := if j = 0 then 0 else -(2 ^ (j - 1) : ℤ)

/-- Upper, excluded endpoint of the true interpolation frequency interval. -/
def trigModeUpper (j : ℕ) : ℤ := if j = 0 then 1 else 2 ^ (j - 1)

theorem trigModes_eq_Ico (j : ℕ) : trigModes j = Finset.Ico (trigModeLower j) (trigModeUpper j) := by
  by_cases hj : j = 0
  · subst j
    simp only [trigModes, trigModeLower, trigModeUpper, if_true]
    ext n
    simp only [Finset.mem_singleton, Finset.mem_Ico]
    omega
  · simp [trigModes, trigModeLower, trigModeUpper, hj]

theorem trigModeLower_le_upper (j : ℕ) : trigModeLower j ≤ trigModeUpper j := by
  by_cases hj : j = 0
  · simp [trigModeLower, trigModeUpper, hj]
  · simp only [trigModeLower, trigModeUpper, hj, ite_false]
    have hp : (0 : ℤ) ≤ 2 ^ (j - 1) := by positivity
    omega

/-- Fourier coefficients of the smooth sampled interpolant. -/
noncomputable def trigSmoothSampleCoeffs (j : ℕ) (f : UnitAddCircle → ℂ) : ℤ →₀ ℂ :=
  Finsupp.onFinset (trigSmoothModes j) (fun n => trigSmoothSymbol j n * trigSampleCoeff j f n)
    (fun n hn => by
      by_contra h
      exact hn (by rw [trigSmoothSymbol_eq_zero_outside j n h, zero_mul]))

@[simp] theorem trigSmoothSampleCoeffs_apply (j : ℕ) (f : UnitAddCircle → ℂ) (n : ℤ) :
    trigSmoothSampleCoeffs j f n = trigSmoothSymbol j n * trigSampleCoeff j f n := rfl

theorem trigSmoothSampleCoeffs_support (j : ℕ) (f : UnitAddCircle → ℂ) :
    (trigSmoothSampleCoeffs j f).support ⊆ trigSmoothModes j := by
  intro n hn
  have hn' := Finsupp.mem_support_iff.mp hn
  by_contra h
  exact hn' (by simp [trigSmoothSampleCoeffs_apply, trigSmoothSymbol_eq_zero_outside j n h])

/-- The coefficient synthesis is exactly the smooth sampled polynomial. -/
theorem trigSmoothSampleCoeffs_synthesis (j : ℕ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    circPoly (trigSmoothSampleCoeffs j f) x =
      trigSmoothSampleInterpolant j (trigSmoothModes j) (trigSmoothSymbol j) f x := by
  rw [circPoly, Finsupp.sum_of_support_subset _ (trigSmoothSampleCoeffs_support j f)]
  · simp [trigSmoothSampleInterpolant, trigSmoothSampleCoeffs_apply, smul_eq_mul, mul_comm]
  · simp

/-- Filtering the smooth coefficients to the true interpolation interval
recovers the exact Dirichlet interpolant. -/
theorem trigSmoothSampleCoeffs_filtered (j : ℕ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    circPoly (trigIntervalFilter (trigModeLower j) (trigModeUpper j)
      (trigSmoothSampleCoeffs j f)) x = trigInterpolant j f x := by
  have hs : (trigIntervalFilter (trigModeLower j) (trigModeUpper j)
      (trigSmoothSampleCoeffs j f)).support ⊆ trigModes j := by
    intro n hn
    have hn' := Finsupp.mem_support_iff.mp hn
    rw [trigIntervalFilter, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply] at hn'
    by_cases h : trigModeLower j ≤ n ∧ n < trigModeUpper j
    · simpa [trigModes_eq_Ico, Finset.mem_Ico] using h
    · simp [h] at hn'
  rw [circPoly, Finsupp.sum_of_support_subset _ hs]
  · simp only [trigIntervalFilter, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
    unfold trigInterpolant
    apply Finset.sum_congr rfl
    intro n hn
    have h := (trigModes_eq_Ico j).symm ▸ hn
    have hi : trigModeLower j ≤ n ∧ n < trigModeUpper j := by simpa using h
    simp [hi, trigSmoothSampleCoeffs_apply, trigSmoothSymbol_eq_one j n hn, smul_eq_mul, mul_comm]
  · simp

/-- The smooth sampled polynomial represented in circle Lp. -/
noncomputable def trigSmoothSampleLp (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (j : ℕ) (f : UnitAddCircle → ℂ) : Lp ℂ q (haarAddCircle : Measure UnitAddCircle) :=
  trigLpSynthesis q (trigSmoothSampleCoeffs j f)

/-- The Lp representative is the actual smooth sampled polynomial. -/
theorem trigSmoothSampleLp_ae (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (j : ℕ) (f : UnitAddCircle → ℂ) :
    trigSmoothSampleLp q j f =ᵐ[haarAddCircle]
      trigSmoothSampleInterpolant j (trigSmoothModes j) (trigSmoothSymbol j) f := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℂ)
    (haarAddCircle : Measure UnitAddCircle) (trigContinuousSynthesis (trigSmoothSampleCoeffs j f))] with x hx
  rw [show (trigSmoothSampleLp q j f : UnitAddCircle → ℂ) x =
    ((ContinuousMap.toLp q (haarAddCircle : Measure UnitAddCircle) ℂ)
      (trigContinuousSynthesis (trigSmoothSampleCoeffs j f)) : Lp ℂ q haarAddCircle) x from rfl, hx]
  rw [trigContinuousSynthesis_apply, trigSmoothSampleCoeffs_synthesis]

/-- Applying the actual sharp interval operator to the smooth sampled
polynomial gives the exact trigonometric interpolant. -/
theorem trigLpInterval_smoothSample_ae (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (j : ℕ) (f : UnitAddCircle → ℂ) :
    trigLpInterval p (trigModeLower j) (trigModeUpper j)
      (trigSmoothSampleLp (ENNReal.ofReal p) j f) =ᵐ[haarAddCircle] trigInterpolant j f := by
  have he : trigContinuousSynthesis (trigIntervalFilter (trigModeLower j) (trigModeUpper j)
      (trigSmoothSampleCoeffs j f)) = ⟨trigInterpolant j f, trigInterpolant_continuous j f⟩ := by
    ext x
    rw [trigContinuousSynthesis_apply, trigSmoothSampleCoeffs_filtered]
    rfl
  rw [trigSmoothSampleLp, trigLpInterval_synthesis p hp _ _ (trigModeLower_le_upper j), trigLpSynthesis]
  change (ContinuousMap.toLp (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle) ℂ)
    (trigContinuousSynthesis (trigIntervalFilter (trigModeLower j) (trigModeUpper j)
      (trigSmoothSampleCoeffs j f))) =ᵐ[haarAddCircle] trigInterpolant j f
  rw [he]
  exact ContinuousMap.coeFn_toLp (haarAddCircle : Measure UnitAddCircle) _

/-- The periodic Peetre maximal function, evaluated at the canonical circle
representative. -/
noncomputable def trigCirclePeetre (k : ℕ) (a : ℝ) (f : UnitAddCircle → ℂ)
    (x : UnitAddCircle) : ℝ≥0∞ :=
  periodicPeetre k a (trigCircleLift f) (trigRealLinePoint (AddCircle.equivIco 1 0 x))

/-- The actual smooth sampled polynomial obeys its pointwise Peetre bound
on the circle. -/
theorem trigSmoothSampleLp_peetre_ae (a : ℝ) (ha : 0 ≤ a) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)]
      (j k : ℕ) (f : UnitAddCircle → ℂ),
      ∀ᵐ x ∂haarAddCircle,
        ‖trigSmoothSampleLp q j f x‖ₑ ≤
          B * (ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) * trigCirclePeetre k a f x) := by
  obtain ⟨B, hB, hbound⟩ := trigSmoothSampleInterpolant_periodicPeetre a ha
  refine ⟨B, hB, ?_⟩
  intro q hq j k f
  filter_upwards [trigSmoothSampleLp_ae q j f] with x hx
  rw [hx]
  have h := hbound j k f (AddCircle.equivIco 1 0 x)
  rw [AddCircle.coe_equivIco] at h
  simpa only [trigCirclePeetre, mul_assoc] using h

/-- Uniform vector-valued Lp sampling analysis for the exact trigonometric
interpolants, in terms of periodic Peetre maximal functions. -/
theorem trigInterpolant_vector_peetre_le (p a : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (m : ℕ) (hm : 1 ≤ m)
    (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ → ℕ) (f : ℕ → UnitAddCircle → ℂ),
      eLpNorm (fun x => (∑' i, ‖trigInterpolant (j i) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) haarAddCircle ≤
        B * eLpNorm (fun x => (∑' i,
          (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * trigCirclePeetre (k i) a (f i) x) ^ 2) ^
            (2⁻¹ : ℝ)) (ENNReal.ofReal p) haarAddCircle := by
  obtain ⟨D, hD, hsample⟩ := trigSmoothSampleLp_peetre_ae a ha
  let K : ℝ≥0∞ := 2 * (3 * ‖trigRieszLp p‖ₑ * (m : ℝ≥0∞))
  have hK : K ≠ ∞ := by dsimp [K]; finiteness
  refine ⟨K * D, ENNReal.mul_ne_top hK hD, ?_⟩
  intro j k f
  let u : ℕ → Lp ℂ (ENNReal.ofReal p) (haarAddCircle : Measure UnitAddCircle) :=
    fun i => trigSmoothSampleLp (ENNReal.ofReal p) (j i) (f i)
  let G : UnitAddCircle → ℕ → ℝ≥0∞ := fun x i =>
    ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * trigCirclePeetre (k i) a (f i) x
  let S : UnitAddCircle → ℝ≥0∞ := fun x => (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  let T : UnitAddCircle → ℝ≥0∞ := fun x => (∑' i, G x i ^ 2) ^ (2⁻¹ : ℝ)
  have hS : AEStronglyMeasurable S haarAddCircle :=
    ((AEMeasurable.tsum fun i => (Lp.aestronglyMeasurable (u i)).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂haarAddCircle, S x ≤ D * T x := by
    filter_upwards [ae_all_iff.2 (fun i => hsample (ENNReal.ofReal p) (j i) (k i) (f i))] with x hx
    dsimp [S, T]
    calc
      _ ≤ (∑' i, (D * G x i) ^ 2) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum (fun i => ENNReal.pow_le_pow_left (hx i))) (by norm_num)
      _ = _ := ENNReal.tsum_mul_sq_rpow_inv_two D (G x)
  have hnorm : eLpNorm S (ENNReal.ofReal p) haarAddCircle ≤ D * eLpNorm T (ENNReal.ofReal p) haarAddCircle := by
    calc
      _ ≤ eLpNorm (fun x => D * T x) _ _ := by
        apply eLpNorm_mono_eNorm_ae hS
        filter_upwards [hbound] with x hx
        simpa only [eNorm_eq_self] using hx
      _ = _ := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)
  have he : (fun x => (∑' i, ‖trigLpInterval p (trigModeLower (j i)) (trigModeUpper (j i))
        (u i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[haarAddCircle]
      (fun x => (∑' i, ‖trigInterpolant (j i) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) := by
    filter_upwards [ae_all_iff.2 (fun i => trigLpInterval_smoothSample_ae p hp (j i) (f i))] with x hx
    congr 1
    apply tsum_congr
    intro i
    rw [hx i]
  have hv := trigLpInterval_vector_le p hp m hm hpm
    (fun i => trigModeLower (j i)) (fun i => trigModeUpper (j i)) u
  rw [eLpNorm_congr_ae he] at hv
  calc
    _ ≤ K * eLpNorm S (ENNReal.ofReal p) haarAddCircle := hv
    _ ≤ K * (D * eLpNorm T (ENNReal.ofReal p) haarAddCircle) := mul_le_mul_right hnorm _
    _ = _ := by dsimp [K]; ac_rfl

/-- The hierarchy differences satisfy the corresponding vector-valued
estimate, with the two adjacent sample levels shown explicitly. -/
theorem trigDifference_vector_peetre_le (p a : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (m : ℕ) (hm : 1 ≤ m)
    (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ → ℕ) (f : ℕ → UnitAddCircle → ℂ),
      eLpNorm (fun x => (∑' i, ‖trigDifference (j i) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) haarAddCircle ≤
        B * (eLpNorm (fun x => (∑' i,
          (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * trigCirclePeetre (k i) a (f i) x) ^ 2) ^
            (2⁻¹ : ℝ)) (ENNReal.ofReal p) haarAddCircle +
          eLpNorm (fun x => (∑' i,
          (ENNReal.ofReal (((2 : ℝ) ^ (k i - (j i - 1))) ^ a) * trigCirclePeetre (k i) a (f i) x) ^ 2) ^
            (2⁻¹ : ℝ)) (ENNReal.ofReal p) haarAddCircle) := by
  obtain ⟨B, hB, hinterp⟩ := trigInterpolant_vector_peetre_le p a hp ha m hm hpm
  refine ⟨B, hB, ?_⟩
  intro j k f
  let U : UnitAddCircle → ℝ≥0∞ := fun x =>
    (∑' i, ‖trigDifference (j i) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  let V : UnitAddCircle → ℝ≥0∞ := fun x =>
    (∑' i, ‖trigInterpolant (j i) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  let W : UnitAddCircle → ℝ≥0∞ := fun x =>
    (∑' i, ‖trigInterpolant (j i - 1) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hcont (i : ℕ) : Continuous (trigDifference (j i) (f i)) := by
    by_cases h : j i = 0
    · simpa [trigDifference, h] using trigInterpolant_continuous 0 (f i)
    · simp only [trigDifference, h, if_false]
      exact (trigInterpolant_continuous (j i) (f i)).sub (trigInterpolant_continuous (j i - 1) (f i))
  have hU : AEStronglyMeasurable U haarAddCircle :=
    ((AEMeasurable.tsum fun i => (hcont i).aestronglyMeasurable.eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hpoint (x : UnitAddCircle) : U x ≤ V x + W x := by
    let z : ℕ → ℂ := fun i => if j i = 0 then 0 else trigInterpolant (j i - 1) (f i) x
    have hz (i : ℕ) : ‖z i‖ₑ ≤ ‖trigInterpolant (j i - 1) (f i) x‖ₑ := by
      by_cases h : j i = 0 <;> simp [z, h]
    have he (i : ℕ) : trigDifference (j i) (f i) x = trigInterpolant (j i) (f i) x - z i := by
      by_cases h : j i = 0 <;> simp [trigDifference, z, h]
    dsimp [U, V, W]
    simp_rw [he]
    refine (trig_square_tsum_sub_le _ z).trans (add_le_add_right ?_ _)
    exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum (fun i => ENNReal.pow_le_pow_left (hz i))) (by norm_num)
  have huv : eLpNorm U (ENNReal.ofReal p) haarAddCircle ≤
      eLpNorm V (ENNReal.ofReal p) haarAddCircle + eLpNorm W (ENNReal.ofReal p) haarAddCircle := by
    calc
      _ ≤ eLpNorm (V + W) _ _ := by
        apply eLpNorm_mono_eNorm_ae hU
        exact .of_forall fun x => by simpa only [eNorm_eq_self, Pi.add_apply] using hpoint x
      _ ≤ _ := eLpNorm_add_le Fact.out
  calc
    _ ≤ eLpNorm V _ _ + eLpNorm W _ _ := huv
    _ ≤ B * _ + B * _ := add_le_add (hinterp j k f) (hinterp (fun i => j i - 1) k f)
    _ = _ := by rw [mul_add]

end SparseGridCertificate
