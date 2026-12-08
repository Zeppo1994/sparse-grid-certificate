import SparseGridCertificate.TrigTensorDifferencePolynomial
import SparseGridCertificate.TrigGeneralFinite
import SparseGridCertificate.FourierApproximation

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private noncomputable def squareApproxLevels (d m : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (m + 1)

private theorem tendsto_squareApproxLevels (d : ℕ) :
    Tendsto (squareApproxLevels d) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  let M := K.sup fun v => ∑ i, v i
  refine (eventually_atTop.2 ⟨M, ?_⟩)
  intro m hm
  intro v hv
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_range.mpr
  have hvi : v i ≤ ∑ j, v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsum : (∑ j, v j) ≤ K.sup (fun w => ∑ j, w j) := Finset.le_sup (f := fun w => ∑ j, w j) hv
  omega

private noncomputable def squarePrefix {d : ℕ} (r : ℝ) (m : ℕ)
    (f : C(X d, ℂ)) (x : X d) : ℝ≥0∞ :=
  (∑ n ∈ Finset.range m,
    (Rd.mixedWeight r (trigGeneralLevelEnum d n) *
      ‖trigTensorDifference (trigGeneralLevelEnum d n) f x‖ₑ) ^ 2) ^ (1 / 2 : ℝ)

private noncomputable def squareFunction {d : ℕ} (r : ℝ)
    (f : C(X d, ℂ)) (x : X d) : ℝ≥0∞ :=
  ENNReal.lqNorm 2 (fun v => Rd.mixedWeight r v * ‖trigTensorDifference v f x‖ₑ)

private theorem measurable_squarePrefix {d : ℕ} (r : ℝ) (m : ℕ) (f : C(X d, ℂ)) :
    Measurable (squarePrefix r m f) := by
  unfold squarePrefix
  apply (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable.comp
  apply Finset.measurable_fun_sum
  intro n hn
  exact ((trigTensorDifference_continuous _ f f.continuous).measurable.eNorm.const_mul _).pow_const 2

private theorem measurable_squareFunction {d : ℕ} (r : ℝ) (f : C(X d, ℂ)) :
    Measurable (squareFunction r f) := by
  apply measurable_lqNorm_comp
  intro v
  exact (trigTensorDifference_continuous v f f.continuous).measurable.eNorm.const_mul _

private theorem squareNorm_eq_integral {d : ℕ} {p r : ℝ} (hp : 0 < p)
    (f : C(X d, ℂ)) :
    trigSquareNorm p r (fun v => trigTensorDifference v f) =
      (∫⁻ x, squareFunction r f x ^ p ∂(volume : Measure (X d))) ^ p⁻¹ := by
  rw [trigSquareNorm_eq_vectorLp p r hp (fun v => trigTensorDifference v f)
    (fun v => (trigTensorDifference_continuous v f f.continuous).measurable)]
  change eLpNorm (squareFunction r f) (ENNReal.ofReal p) volume = _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (measurable_squareFunction r f).aestronglyMeasurable]
  simp [squareFunction, ENNReal.toReal_ofReal hp.le, one_div]

private theorem squarePrefix_tendsto {d : ℕ} (r : ℝ) (m : ℕ)
    (f : ℕ → C(X d, ℂ)) (fLimit : C(X d, ℂ))
    (hf : Tendsto f atTop (𝓝 fLimit)) :
    ∀ x, Tendsto (fun n => squarePrefix r m (f n) x) atTop (𝓝 (squarePrefix r m fLimit x)) := by
  intro x
  let e := trigGeneralLevelEnum d
  let a (n k : ℕ) := Rd.mixedWeight r (e k) *
    ‖trigTensorDifference (e k) (f n) x‖ₑ
  let b (k : ℕ) := Rd.mixedWeight r (e k) *
    ‖trigTensorDifference (e k) fLimit x‖ₑ
  have hcoord (k : ℕ) : Tendsto (fun n => a n k) atTop (𝓝 (b k)) := by
    have hD : Tendsto (fun n => trigTensorDifference (e k) (f n) x) atTop
        (𝓝 (trigTensorDifference (e k) fLimit x)) := by
      have hmap := (trigTensorDifferenceCLM (e k)).continuous.tendsto fLimit |>.comp hf
      have heval : Continuous (ContinuousMap.evalCLM (R := ℂ) (α := X d) (M := ℂ) x) :=
        (ContinuousMap.evalCLM (R := ℂ) (α := X d) (M := ℂ) x).continuous
      have h' := (heval.tendsto _).comp hmap
      have h'' : Tendsto (fun n => (trigTensorDifferenceCLM (e k) (f n)) x) atTop
          (𝓝 ((trigTensorDifferenceCLM (e k) fLimit) x)) := by
        convert h' using 1 <;> rfl
      simpa only [trigTensorDifferenceCLM_apply, ContinuousMap.coe_mk] using h''
    exact ENNReal.Tendsto.const_mul
      ((continuous_eNorm.tendsto (trigTensorDifference (e k) fLimit x)).comp hD)
      (Or.inr (Rd.mixedWeight_ne_top r (e k)))
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range m, (a n k) ^ 2) atTop
      (𝓝 (∑ k ∈ Finset.range m, b k ^ 2)) := by
    apply tendsto_finsetSum
    intro k hk
    change Tendsto (fun n => a n k ^ 2) atTop (𝓝 (b k ^ 2))
    exact ((ENNReal.continuous_pow 2).tendsto (b k)).comp (hcoord k)
  have hpow : Tendsto (fun n => (∑ k ∈ Finset.range m, a n k ^ 2) ^ (1 / 2 : ℝ)) atTop
      (𝓝 ((∑ k ∈ Finset.range m, b k ^ 2) ^ (1 / 2 : ℝ))) :=
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto _).comp hsum
  simpa [squarePrefix, a, b] using hpow

private theorem squarePrefix_le_squareFunction {d : ℕ} (r : ℝ) (m : ℕ)
    (f : C(X d, ℂ)) (x : X d) : squarePrefix r m f x ≤ squareFunction r f x := by
  let e := trigGeneralLevelEnum d
  let a (v : Fin (d + 1) → ℕ) := Rd.mixedWeight r v * ‖trigTensorDifference v f x‖ₑ
  have hsum : (∑ n ∈ Finset.range m, a (e n) ^ 2) ≤ ∑' n, a (e n) ^ 2 :=
    sum_le_tsum (Finset.range m)
  have hfull : squareFunction r f x = (∑' n, a (e n) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [squareFunction, ← ENNReal.lqNorm_comp_equiv e a,
      ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
    norm_num only [ENNReal.toReal_ofNat, one_div]
    convert rfl using 1 <;> norm_num
  rw [squarePrefix, hfull]
  exact ENNReal.rpow_le_rpow hsum (by norm_num)

private theorem squarePrefix_tendsto_full {d : ℕ} (r : ℝ) (f : C(X d, ℂ)) :
    ∀ x, Tendsto (fun m => squarePrefix r m f x) atTop (𝓝 (squareFunction r f x)) := by
  intro x
  let e := trigGeneralLevelEnum d
  let a (k : ℕ) := Rd.mixedWeight r (e k) * ‖trigTensorDifference (e k) f x‖ₑ
  have hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, a k ^ 2) atTop
      (𝓝 (∑' k, a k ^ 2)) := by
    have hmono : Monotone (fun m => ∑ k ∈ Finset.range m, a k ^ 2) := by
      intro m n hmn
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (by simp)
    simpa only [ENNReal.tsum_eq_iSup_nat] using tendsto_atTop_iSup hmono
  have hn (m : ℕ) : squarePrefix r m f x =
      (∑ k ∈ Finset.range m, a k ^ 2) ^ (1 / 2 : ℝ) := by
    rfl
  have hfull : squareFunction r f x = (∑' k, a k ^ 2) ^ (1 / 2 : ℝ) := by
    rw [squareFunction, ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
    norm_num only [ENNReal.toReal_ofNat, one_div]
    have hsumReindex := e.tsum_eq (fun v : Fin (d + 1) → ℕ =>
      (Rd.mixedWeight r v * ‖trigTensorDifference v f x‖ₑ) ^ 2)
    simpa [a, e, Function.comp_def] using congrArg (fun t : ℝ≥0∞ => t ^ (1 / 2 : ℝ)) hsumReindex.symm
  rw [hfull]
  have hpow := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto _).comp hsum
  convert hpow using 1 <;> simp [hn, Function.comp_def]

/-- Extend the finite-polynomial square-function estimate to every continuous
input of finite mixed Sobolev norm. -/
theorem trigGeneralTensorDifference_analysis {d : ℕ} (p r : ℝ) (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (f : C(X d, ℂ)), InMixedSobolev p r f →
      trigSquareNorm p r (fun v => trigTensorDifference v f) ≤
        B * mixedSobolevNorm p r f := by
  obtain ⟨B, hB, hpoly⟩ :=
    trigGeneralTensorDifference_fourierLevelPolynomial_analysis (d := d) p r hp hr
  refine ⟨B, hB, ?_⟩
  intro f hf
  let K := squareApproxLevels d
  let fseq (m : ℕ) := fourierLevelPolynomial (K m) f
  have hK : Tendsto K atTop atTop := tendsto_squareApproxLevels d
  have hlim := tendsto_fourierLevelPolynomial p r (by linarith) hr f hf
  have hfseq : Tendsto fseq atTop (𝓝 f) := by
    change Tendsto (fun m => fourierLevelPolynomial (K m) f) atTop (𝓝 f)
    exact hlim.comp hK
  let C := B * mixedSobolevNorm p r f
  have hfullI (n : ℕ) :
      (∫⁻ x, squareFunction r (fseq n) x ^ p ∂(volume : Measure (X d))) ≤ C ^ p := by
    have hpolyNorm : trigSquareNorm p r (fun v => trigTensorDifference v (fseq n)) ≤ C := by
      have hmain := hpoly (K n) f
      have hcontract := mixedSobolevNorm_fourierLevelPolynomial_le p r (by linarith) (K n) f
      exact hmain.trans (mul_le_mul_of_nonneg_left hcontract (show (0 : ℝ≥0∞) ≤ B from bot_le))
    have h := ENNReal.rpow_le_rpow hpolyNorm (le_of_lt (zero_lt_one.trans hp))
    rw [squareNorm_eq_integral (zero_lt_one.trans hp) (fseq n)] at h
    change ((∫⁻ x, squareFunction r (fseq n) x ^ p ∂(volume : Measure (X d))) ^ p⁻¹) ^ p ≤ C ^ p at h
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hp)), ENNReal.rpow_one] at h
  have hprefixI (m n : ℕ) :
      (∫⁻ x, squarePrefix r m (fseq n) x ^ p ∂(volume : Measure (X d))) ≤ C ^ p := by
    calc
      _ ≤ ∫⁻ x, squareFunction r (fseq n) x ^ p ∂(volume : Measure (X d)) :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (squarePrefix_le_squareFunction r m (fseq n) x)
          (le_of_lt (zero_lt_one.trans hp))
      _ ≤ C ^ p := hfullI n
  have hprefix_tendsto_pow (m : ℕ) : ∀ x,
      Tendsto (fun n => squarePrefix r m (fseq n) x ^ p) atTop
        (𝓝 (squarePrefix r m f x ^ p)) := by
    intro x
    exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
      (squarePrefix_tendsto r m fseq f hfseq x)
  have hprefixI (m : ℕ) :
      (∫⁻ x, squarePrefix r m f x ^ p ∂(volume : Measure (X d))) ≤ C ^ p := by
    have hFatou := lintegral_liminf_le (μ := (volume : Measure (X d))) (u := atTop) (fun n =>
      (measurable_squarePrefix r m (fseq n)).pow_const p)
    have hlim : (∫⁻ x, squarePrefix r m f x ^ p ∂(volume : Measure (X d))) =
        ∫⁻ x, Filter.liminf (fun n => squarePrefix r m (fseq n) x ^ p) atTop ∂(volume : Measure (X d)) := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      exact (hprefix_tendsto_pow m x).liminf_eq.symm
    rw [hlim]
    exact hFatou.trans (liminf_le_of_frequently_le' (Filter.Eventually.of_forall (hprefixI m)).frequently)
  have hfull_tendsto_pow : ∀ x,
      Tendsto (fun m => squarePrefix r m f x ^ p) atTop (𝓝 (squareFunction r f x ^ p)) := by
    intro x
    exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
      (squarePrefix_tendsto_full r f x)
  have hfullI : (∫⁻ x, squareFunction r f x ^ p ∂(volume : Measure (X d))) ≤ C ^ p := by
    have hFatou := lintegral_liminf_le (μ := (volume : Measure (X d))) (u := atTop)
      (fun m => (measurable_squarePrefix r m f).pow_const p)
    have hlim : (∫⁻ x, squareFunction r f x ^ p ∂(volume : Measure (X d))) =
        ∫⁻ x, Filter.liminf (fun m => squarePrefix r m f x ^ p) atTop ∂(volume : Measure (X d)) := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      exact (hfull_tendsto_pow x).liminf_eq.symm
    rw [hlim]
    exact hFatou.trans (liminf_le_of_frequently_le' (Filter.Eventually.of_forall hprefixI).frequently)
  have hpow := ENNReal.rpow_le_rpow hfullI (inv_nonneg.mpr (zero_lt_one.trans hp).le)
  have hfinal : (∫⁻ x, squareFunction r f x ^ p ∂(volume : Measure (X d))) ^ p⁻¹ ≤ C := by
    change (∫⁻ x, squareFunction r f x ^ p ∂(volume : Measure (X d))) ^ p⁻¹ ≤ C
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans hp)), ENNReal.rpow_one] at hpow
  rw [squareNorm_eq_integral (zero_lt_one.trans hp) f]
  exact hfinal

end SparseGridCertificate
