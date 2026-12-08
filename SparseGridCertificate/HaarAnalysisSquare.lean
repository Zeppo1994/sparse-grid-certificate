import SparseGridCertificate.HaarAnalysisSigns
import SparseGridCertificate.HaarAnalysisMoments
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.Lp.SquareFunction
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal unitInterval

namespace SparseGridCertificate
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Extend a finite sign vector by ones beyond its length. -/
def extendSigns (n : ℕ) (ω : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then ω ⟨j, h⟩ else 1

/-- Almost every sign vector extends to a sign sequence. -/
theorem signCube_ae_extendSigns (n : ℕ) :
    ∀ᵐ ω ∂signCubeMeasure n, ∀ j, |extendSigns n ω j| = 1 := by
  filter_upwards [signCube_ae_signs n] with ω hω j
  simp only [extendSigns]
  split_ifs with h
  · exact hω ⟨j, h⟩
  · norm_num

/-- The random finite signed Haar sum is uniformly Lp-bounded almost surely
on the concrete finite sign cube. -/
theorem ae_norm_randomHaar_le (hp1 : 1 < p) (hp : p ≠ ∞) (J : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    ∀ᵐ ω ∂signCubeMeasure (J + 1),
      ‖∑ j ∈ Finset.range (J + 1), (extendSigns (J + 1) ω j : 𝕜) • haarBlock j f‖ ≤
        2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖ := by
  filter_upwards [signCube_ae_extendSigns (J + 1)] with ω hω
  exact norm_sum_signed_haarBlocks_le hp1 hp (extendSigns (J + 1) ω) hω J f

/-- At each point, the finite Haar square function is bounded by the mean
norm of its random sign sum, with a universal constant. -/
theorem pointwise_haarSquare_le_randomMean (J : ℕ) (f : Lp 𝕜 p (volume : Measure I)) (x : I) :
    Real.sqrt (∑ j : Fin (J + 1), ‖haarBlock j.val f x‖ ^ 2) ≤
      3 * (eLpNorm (fun ω : Fin (J + 1) → ℝ =>
        ∑ j : Fin (J + 1), ω j • haarBlock j.val f x) 1 (signCubeMeasure (J + 1))).toReal := by
  exact signCube_sqrt_energy_le_three_eLpNorm_one (J + 1) (fun j => haarBlock j.val f x)

/-- The random sign mean is a genuine integral of the pointwise norms. -/
theorem pointwise_haarSquare_le_integral (J : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) (x : I) :
    Real.sqrt (∑ j : Fin (J + 1), ‖haarBlock j.val f x‖ ^ 2) ≤
      3 * ∫ ω, ‖∑ j : Fin (J + 1), ω j • haarBlock j.val f x‖ ∂signCubeMeasure (J + 1) := by
  have h := pointwise_haarSquare_le_randomMean J f x
  have hint := (signCube_sum_memLp (J + 1) (fun j => haarBlock j.val f x) 1).integrable le_rfl
  rw [hint.eLpNorm_one_eq_ofReal_integral_norm,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at h
  exact h

/-- The norm of the random Haar sum is jointly measurable in the spatial
variable and in the finite sign vector. -/
theorem haarRandomNorm_aestronglyMeasurable (J : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    AEStronglyMeasurable (fun z : I × (Fin (J + 1) → ℝ) =>
      ‖∑ j : Fin (J + 1), z.2 j • haarBlock j.val f z.1‖)
      ((volume : Measure I).prod (signCubeMeasure (J + 1))) := by
  have hb (j : Fin (J + 1)) : StronglyMeasurable (fun z : I × (Fin (J + 1) → ℝ) =>
      haarBlock j.val f z.1) := (Lp.stronglyMeasurable _).comp_measurable measurable_fst
  have he (j : Fin (J + 1)) : StronglyMeasurable (fun z : I × (Fin (J + 1) → ℝ) =>
      z.2 j) := ((continuous_apply j).comp continuous_snd).stronglyMeasurable
  exact (Finset.stronglyMeasurable_fun_sum _ (fun j _ => (he j).smul (hb j))).norm.aestronglyMeasurable

/-- The random signed partial Haar sum, as an Lp equivalence class. -/
def randomHaar (J : ℕ) (f : Lp 𝕜 p (volume : Measure I)) (ω : Fin (J + 1) → ℝ) :
    Lp 𝕜 p (volume : Measure I) :=
  ∑ j : Fin (J + 1), (ω j : 𝕜) • haarBlock j.val f

/-- The pointwise random sum represents the corresponding Lp class. -/
theorem randomHaar_coe_ae (J : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    (ω : Fin (J + 1) → ℝ) :
    ⇑(randomHaar J f ω) =ᵐ[volume] fun x => ∑ j : Fin (J + 1), ω j • haarBlock j.val f x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j : Fin (J + 1) => (ω j : 𝕜) • haarBlock j.val f),
    ae_all_iff.2 (fun j : Fin (J + 1) => Lp.coeFn_smul (ω j : 𝕜) (haarBlock j.val f))]
    with x hsum hsmul
  change (∑ j : Fin (J + 1), (ω j : 𝕜) • haarBlock j.val f) x = _
  rw [hsum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hsmul j]
  exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) (ω j) _).symm

/-- Random Haar partial sums have the uniform Lp bound almost surely. -/
theorem ae_norm_randomHaarClass_le (hp1 : 1 < p) (hp : p ≠ ∞) (J : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    ∀ᵐ ω ∂signCubeMeasure (J + 1), ‖randomHaar J f ω‖ ≤
      2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖ := by
  filter_upwards [ae_norm_randomHaar_le hp1 hp J f] with ω hω
  apply le_trans ?_ hω
  apply le_of_eq
  congr 1
  rw [randomHaar, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < J + 1 := Finset.mem_range.mp hj
  simp [extendSigns, hj']

/-- The spatial Lp seminorm of the pointwise random sum equals the norm
of its Lp class. -/
theorem eLpNorm_randomHaarNorm (J : ℕ) (f : Lp 𝕜 p (volume : Measure I))
    (ω : Fin (J + 1) → ℝ) :
    eLpNorm (fun x => ‖∑ j : Fin (J + 1), ω j • haarBlock j.val f x‖) p volume =
      ENNReal.ofReal ‖randomHaar J f ω‖ := by
  have hae := randomHaar_coe_ae J f ω
  have hm : AEStronglyMeasurable (fun x => ∑ j : Fin (J + 1), ω j • haarBlock j.val f x)
      (volume : Measure I) := (Lp.aestronglyMeasurable _).congr hae
  rw [eLpNorm_norm _ hm, ← eLpNorm_congr_ae hae, ← Lp.eNorm_def, ofReal_norm]

/-- The spatial Lp norm of the random Haar norm is uniformly bounded for
almost every sign vector. -/
theorem ae_eLpNorm_randomHaarNorm_le (hp1 : 1 < p) (hp : p ≠ ∞) (J : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    ∀ᵐ ω ∂signCubeMeasure (J + 1),
      eLpNorm (fun x => ‖∑ j : Fin (J + 1), ω j • haarBlock j.val f x‖) p volume ≤
        ENNReal.ofReal (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖) := by
  filter_upwards [ae_norm_randomHaarClass_le hp1 hp J f] with ω hω
  rw [eLpNorm_randomHaarNorm]
  exact ENNReal.ofReal_le_ofReal hω

/-- The finite one-dimensional Haar square function is bounded on Lp,
for every 1 < p < ∞, with an explicit constant independent of the cutoff. -/
theorem eLpNorm_haarSquare_le (hp1 : 1 < p) (hp : p ≠ ∞) (J : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    eLpNorm (fun x => Real.sqrt (∑ j : Fin (J + 1), ‖haarBlock j.val f x‖ ^ 2)) p volume ≤
      3 * ENNReal.ofReal (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖) := by
  let F : I → (Fin (J + 1) → ℝ) → ℝ := fun x ω =>
    ‖∑ j : Fin (J + 1), ω j • haarBlock j.val f x‖
  have hF : AEStronglyMeasurable (Function.uncurry F)
      ((volume : Measure I).prod (signCubeMeasure (J + 1))) :=
    haarRandomNorm_aestronglyMeasurable J f
  have hm : AEStronglyMeasurable
      (fun x => Real.sqrt (∑ j : Fin (J + 1), ‖haarBlock j.val f x‖ ^ 2))
      (volume : Measure I) := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ (fun j _ => (Lp.stronglyMeasurable _).measurable.norm.pow_const 2)
  have hmono : eLpNorm (fun x => Real.sqrt (∑ j : Fin (J + 1), ‖haarBlock j.val f x‖ ^ 2)) p volume ≤
      eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure (J + 1)) p volume := by
    apply eLpNorm_mono hm
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))]
    exact pointwise_haarSquare_le_integral J f x
  have hconst : eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure (J + 1)) p volume =
      3 * eLpNorm (fun x => ∫ ω, F x ω ∂signCubeMeasure (J + 1)) p volume := by
    simpa [Pi.smul_def, smul_eq_mul, ← ofReal_norm] using
      eLpNorm_const_smul (3 : ℝ) (fun x => ∫ ω, F x ω ∂signCubeMeasure (J + 1)) p volume
  calc
    _ ≤ eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂signCubeMeasure (J + 1)) p volume := hmono
    _ = 3 * eLpNorm (fun x => ∫ ω, F x ω ∂signCubeMeasure (J + 1)) p volume := hconst
    _ ≤ 3 * ∫⁻ ω, eLpNorm (fun x => F x ω) p volume ∂signCubeMeasure (J + 1) := by
      gcongr
      exact TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF Fact.out hp
    _ ≤ 3 * ENNReal.ofReal (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖) := by
      gcongr
      have h := lintegral_mono_ae (ae_eLpNorm_randomHaarNorm_le hp1 hp J f)
      simpa only [lintegral_const, measure_univ, mul_one] using h

/-- The nonnegative extended-real and ordinary real versions of a finite
Haar square function agree. -/
theorem haarSquare_trunc_eq_ofReal (N : ℕ) (f : Lp 𝕜 p (volume : Measure I)) (x : I) :
    (∑ j ∈ Finset.range N, ‖haarBlock j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ j ∈ Finset.range N, ‖haarBlock j f x‖ ^ 2)) := by
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
  simp [Real.sqrt_eq_rpow, one_div]

/-- The full one-dimensional Haar square function is bounded on Lp,
for 1 < p < ∞. -/
theorem eLpNorm_haarSquare_tsum_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure I)) :
    eLpNorm (fun x => (∑' j, ‖haarBlock j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      3 * ENNReal.ofReal (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖) := by
  rw [TauCeti.eLpNorm_tsum_enorm_sq_rpow_eq_iSup (fun j => Lp.aestronglyMeasurable _)]
  apply iSup_le
  intro N
  simp_rw [haarSquare_trunc_eq_ofReal N f]
  rw [show (fun x => ENNReal.ofReal
      (Real.sqrt (∑ j ∈ Finset.range N, ‖haarBlock j f x‖ ^ 2))) =
      ENNReal.ofReal ∘ (fun x => Real.sqrt (∑ j ∈ Finset.range N, ‖haarBlock j f x‖ ^ 2)) from rfl,
    eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)]
  cases N with
  | zero => simp
  | succ J =>
    have h := eLpNorm_haarSquare_le hp1 hp J f
    simp [Finset.sum_fin_eq_sum_range] at h
    have hs (x : I) : (∑ j ∈ Finset.range (J + 1),
        if j ≤ J then ‖haarBlock j f x‖ ^ 2 else 0) =
        ∑ j ∈ Finset.range (J + 1), ‖haarBlock j f x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
    simp_rw [hs] at h
    exact h

end
end SparseGridCertificate
