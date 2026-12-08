import SparseGridCertificate.HaarAnalysisTensor
import SparseGridCertificate.HaarAnalysisMatrix
import SparseGridCertificate.HaarAnalysisSquare
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal unitInterval

namespace SparseGridCertificate
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance : NormedSpace ℝ 𝕜 := NormedSpace.restrictScalars ℝ 𝕜 𝕜
local instance : InnerProductSpace ℝ 𝕜 := InnerProductSpace.rclikeToReal 𝕜 𝕜

/-- The tensor Haar block, formed by applying one dyadic level in each coordinate. -/
def tensorHaarBlock (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  liftFirst hp (haarBlock j) (haarBlockSecond hp k f)

/-- At each spatial point, the finite tensor square function is bounded by
nine times the mean norm of its two-parameter random sign sum. -/
theorem tensorHaarSquare_pointwise (hp : p ≠ ∞) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) (x : I × I) :
    Real.sqrt (∑ k : Fin (K + 1), ∑ j : Fin (J + 1), ‖tensorHaarBlock hp j.val k.val f x‖ ^ 2) ≤
      9 * ∫ z : (Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ),
        ‖∑ j : Fin (J + 1), (z.2 j : 𝕜) *
          (∑ k : Fin (K + 1), (z.1 k : 𝕜) * tensorHaarBlock hp j.val k.val f x)‖
        ∂(signCubeMeasure (K + 1)).prod (signCubeMeasure (J + 1)) := by
  let a : Fin (K + 1) → Fin (J + 1) → 𝕜 := fun k j => tensorHaarBlock hp j.val k.val f x
  have h := signCube_matrix_sqrt_le_double_integral (K + 1) (J + 1) a
  rw [← integral_prod _ (signCube_matrix_integrable (K + 1) (J + 1) a)] at h
  change Real.sqrt (∑ k : Fin (K + 1), ∑ j : Fin (J + 1), ‖a k j‖ ^ 2) ≤
      9 * ∫ z : (Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ),
        ‖∑ j : Fin (J + 1), (z.2 j : 𝕜) *
          (∑ k : Fin (K + 1), (z.1 k : 𝕜) * a k j)‖
        ∂(signCubeMeasure (K + 1)).prod (signCubeMeasure (J + 1)) at h
  exact h

/-- The two-parameter random tensor Haar sum as an Lp class. -/
def tensorRandomHaar (hp : p ≠ ∞) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (z : (Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ)) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  ∑ j : Fin (J + 1), ∑ k : Fin (K + 1), (z.2 j : 𝕜) •
    ((z.1 k : 𝕜) • tensorHaarBlock hp j.val k.val f)

/-- The random tensor Haar sum has the uniform two-coordinate transform
bound almost surely on the product sign space. -/
theorem ae_norm_tensorRandomHaar_le (hp1 : 1 < p) (hp : p ≠ ∞) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ∀ᵐ z ∂(signCubeMeasure (K + 1)).prod (signCubeMeasure (J + 1)),
      ‖tensorRandomHaar hp J K f z‖ ≤
        (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖ := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (signCube_ae_extendSigns (K + 1)),
    measurePreserving_snd.quasiMeasurePreserving.ae (signCube_ae_extendSigns (J + 1))]
    with z hδ hε
  have h := norm_sum_tensorHaar_signed_le hp1 hp (extendSigns (J + 1) z.2)
    (extendSigns (K + 1) z.1) hε hδ J K f
  convert h using 1
  congr 1
  simp only [tensorRandomHaar, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < J + 1 := Finset.mem_range.mp hj
  simp only [hj', ↓reduceDIte, extendSigns]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < K + 1 := Finset.mem_range.mp hk
  simp [hk', tensorHaarBlock]

/-- The pointwise signed tensor sum represents its Lp class. -/
theorem tensorRandomHaar_coe_ae (hp : p ≠ ∞) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (z : (Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ)) :
    ⇑(tensorRandomHaar hp J K f z) =ᵐ[(volume : Measure I).prod (volume : Measure I)]
      fun x => ∑ j : Fin (J + 1), (z.2 j : 𝕜) *
        (∑ k : Fin (K + 1), (z.1 k : 𝕜) * tensorHaarBlock hp j.val k.val f x) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin (J + 1) =>
      ∑ k : Fin (K + 1), (z.2 j : 𝕜) • ((z.1 k : 𝕜) • tensorHaarBlock hp j.val k.val f)),
    ae_all_iff.2 (fun j : Fin (J + 1) => Lp.coeFn_finsetSum Finset.univ
      (fun k : Fin (K + 1) => (z.2 j : 𝕜) • ((z.1 k : 𝕜) • tensorHaarBlock hp j.val k.val f))),
    ae_all_iff.2 (fun j : Fin (J + 1) => ae_all_iff.2 (fun k : Fin (K + 1) =>
      Lp.coeFn_smul (z.2 j : 𝕜) ((z.1 k : 𝕜) • tensorHaarBlock hp j.val k.val f))),
    ae_all_iff.2 (fun j : Fin (J + 1) => ae_all_iff.2 (fun k : Fin (K + 1) =>
      Lp.coeFn_smul (z.1 k : 𝕜) (tensorHaarBlock hp j.val k.val f)))]
    with x hsum hinner houter hsmul
  change (∑ j : Fin (J + 1), ∑ k : Fin (K + 1), (z.2 j : 𝕜) •
    ((z.1 k : 𝕜) • tensorHaarBlock hp j.val k.val f)) x = _
  rw [hsum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hinner j]
  simp only [Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [houter j k]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsmul j k]
  rfl

/-- The norm of the random tensor Haar sum is jointly measurable in the
spatial variable and both finite sign vectors. -/
theorem tensorRandomNorm_aestronglyMeasurable (hp : p ≠ ∞) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    AEStronglyMeasurable
      (fun z : (I × I) × ((Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ)) =>
        ‖∑ j : Fin (J + 1), (z.2.2 j : 𝕜) *
          (∑ k : Fin (K + 1), (z.2.1 k : 𝕜) * tensorHaarBlock hp j.val k.val f z.1)‖)
      (((volume : Measure I).prod (volume : Measure I)).prod
        ((signCubeMeasure (K + 1)).prod (signCubeMeasure (J + 1)))) := by
  have hb (j : Fin (J + 1)) (k : Fin (K + 1)) : StronglyMeasurable
      (fun z : (I × I) × ((Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ)) =>
        tensorHaarBlock hp j.val k.val f z.1) :=
    (Lp.stronglyMeasurable _).comp_measurable measurable_fst
  have hε (j : Fin (J + 1)) : StronglyMeasurable
      (fun z : (I × I) × ((Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ)) => (z.2.2 j : 𝕜)) := by
    apply RCLike.continuous_ofReal.comp_stronglyMeasurable
    exact (by fun_prop : Continuous (fun z : (I × I) × ((Fin (K + 1) → ℝ) ×
      (Fin (J + 1) → ℝ)) => z.2.2 j)).stronglyMeasurable
  have hδ (k : Fin (K + 1)) : StronglyMeasurable
      (fun z : (I × I) × ((Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ)) => (z.2.1 k : 𝕜)) := by
    apply RCLike.continuous_ofReal.comp_stronglyMeasurable
    exact (by fun_prop : Continuous (fun z : (I × I) × ((Fin (K + 1) → ℝ) ×
      (Fin (J + 1) → ℝ)) => z.2.1 k)).stronglyMeasurable
  exact (Finset.stronglyMeasurable_fun_sum _ (fun j _ => (hε j).mul
    (Finset.stronglyMeasurable_fun_sum _ fun k _ => (hδ k).mul (hb j k)))).norm.aestronglyMeasurable

/-- The spatial Lp seminorm of the pointwise tensor random sum is the norm
of its Lp class. -/
theorem eLpNorm_tensorRandomNorm (hp : p ≠ ∞) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (z : (Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ)) :
    eLpNorm (fun x => ‖∑ j : Fin (J + 1), (z.2 j : 𝕜) *
      (∑ k : Fin (K + 1), (z.1 k : 𝕜) * tensorHaarBlock hp j.val k.val f x)‖) p
      ((volume : Measure I).prod (volume : Measure I)) = ENNReal.ofReal ‖tensorRandomHaar hp J K f z‖ := by
  have hae := tensorRandomHaar_coe_ae hp J K f z
  have hm := (Lp.aestronglyMeasurable (tensorRandomHaar hp J K f z)).congr hae
  rw [eLpNorm_norm _ hm, ← eLpNorm_congr_ae hae, ← Lp.eNorm_def, ofReal_norm]

/-- The finite tensor Haar square function is bounded on Lp on the unit
square, uniformly in both level cutoffs. -/
theorem eLpNorm_tensorHaarSquare_le (hp1 : 1 < p) (hp : p ≠ ∞) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm (fun x => Real.sqrt (∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
      ‖tensorHaarBlock hp j.val k.val f x‖ ^ 2)) p ((volume : Measure I).prod (volume : Measure I)) ≤
      9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖) := by
  let μ := (volume : Measure I).prod (volume : Measure I)
  let ν := (signCubeMeasure (K + 1)).prod (signCubeMeasure (J + 1))
  let F : (I × I) → ((Fin (K + 1) → ℝ) × (Fin (J + 1) → ℝ)) → ℝ := fun x z =>
    ‖∑ j : Fin (J + 1), (z.2 j : 𝕜) *
      (∑ k : Fin (K + 1), (z.1 k : 𝕜) * tensorHaarBlock hp j.val k.val f x)‖
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) :=
    tensorRandomNorm_aestronglyMeasurable hp J K f
  have hm : AEStronglyMeasurable (fun x => Real.sqrt
      (∑ k : Fin (K + 1), ∑ j : Fin (J + 1), ‖tensorHaarBlock hp j.val k.val f x‖ ^ 2)) μ := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ (fun k _ => Finset.measurable_fun_sum _
      (fun j _ => (Lp.stronglyMeasurable _).measurable.norm.pow_const 2))
  have hmono : eLpNorm (fun x => Real.sqrt (∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
      ‖tensorHaarBlock hp j.val k.val f x‖ ^ 2)) p μ ≤
      eLpNorm (fun x => (9 : ℝ) * ∫ z, F x z ∂ν) p μ := by
    apply eLpNorm_mono hm
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))]
    exact tensorHaarSquare_pointwise hp J K f x
  have hconst : eLpNorm (fun x => (9 : ℝ) * ∫ z, F x z ∂ν) p μ =
      9 * eLpNorm (fun x => ∫ z, F x z ∂ν) p μ := by
    simpa [Pi.smul_def, smul_eq_mul, ← ofReal_norm] using
      eLpNorm_const_smul (9 : ℝ) (fun x => ∫ z, F x z ∂ν) p μ
  have hbound : ∀ᵐ z ∂ν, eLpNorm (fun x => F x z) p μ ≤
      ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖) := by
    filter_upwards [ae_norm_tensorRandomHaar_le hp1 hp J K f] with z hz
    rw [eLpNorm_tensorRandomNorm]
    exact ENNReal.ofReal_le_ofReal hz
  calc
    _ ≤ eLpNorm (fun x => (9 : ℝ) * ∫ z, F x z ∂ν) p μ := hmono
    _ = 9 * eLpNorm (fun x => ∫ z, F x z ∂ν) p μ := hconst
    _ ≤ 9 * ∫⁻ z, eLpNorm (fun x => F x z) p μ ∂ν := by
      gcongr
      exact TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF Fact.out hp
    _ ≤ 9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖) := by
      gcongr
      have h := lintegral_mono_ae hbound
      simpa only [lintegral_const, measure_univ, mul_one] using h

/-- The diagonal rectangular truncations satisfy the tensor square bound. -/
theorem eLpNorm_tensorHaarSquare_range_le (hp1 : 1 < p) (hp : p ≠ ∞) (N : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm (fun x => Real.sqrt (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      ‖tensorHaarBlock hp j k f x‖ ^ 2)) p ((volume : Measure I).prod (volume : Measure I)) ≤
      9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖) := by
  have h := eLpNorm_tensorHaarSquare_le hp1 hp N N f
  have heq (x : I × I) : (∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
      ‖tensorHaarBlock hp j.val k.val f x‖ ^ 2) =
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ‖tensorHaarBlock hp j k f x‖ ^ 2 := by
    simp only [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < N + 1 := Finset.mem_range.mp hk
    simp only [hk', ↓reduceDIte]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < N + 1 := Finset.mem_range.mp hj
    simp [hj']
  simp_rw [heq] at h
  exact h

/-- The nonnegative and real versions of a rectangular tensor square
truncation agree pointwise. -/
theorem tensorHaarSquare_range_eq_ofReal (hp : p ≠ ∞) (N : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) (x : I × I) :
    (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      ‖tensorHaarBlock hp j k f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ‖tensorHaarBlock hp j k f x‖ ^ 2)) := by
  have hsum : (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      ‖tensorHaarBlock hp j k f x‖ₑ ^ 2) = ENNReal.ofReal
      (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ‖tensorHaarBlock hp j k f x‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  rw [hsum, ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
  simp [Real.sqrt_eq_rpow, one_div]

/-- The full tensor Haar square function is bounded on Lp of the unit
square for every 1 < p < ∞. -/
theorem eLpNorm_tensorHaarSquare_tsum_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm (fun x => (∑' u : ℕ × ℕ, ‖tensorHaarBlock hp u.2 u.1 f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
      ((volume : Measure I).prod (volume : Measure I)) ≤
      9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖) := by
  let s : ℕ → Finset (ℕ × ℕ) := fun N => (Finset.range (N + 1)).product (Finset.range (N + 1))
  have hs : ∀ t : Finset (ℕ × ℕ), ∃ N, t ⊆ s N := by
    intro t
    refine ⟨t.sup (fun u => max u.1 u.2), ?_⟩
    intro u hu
    rcases u with ⟨i, j⟩
    have hb := Finset.le_sup (f := fun u : ℕ × ℕ => max u.1 u.2) hu
    change (i, j) ∈ (Finset.range (t.sup (fun u => max u.1 u.2) + 1)).product
      (Finset.range (t.sup (fun u => max u.1 u.2) + 1))
    simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((le_max_left _ _).trans hb),
      Nat.lt_succ_of_le ((le_max_right _ _).trans hb)⟩
  have hmono : Monotone s := by
    intro a b hab u hu
    rcases u with ⟨i, j⟩
    change (i, j) ∈ (Finset.range (a + 1)).product (Finset.range (a + 1)) at hu
    change (i, j) ∈ (Finset.range (b + 1)).product (Finset.range (b + 1))
    simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hu ⊢
    omega
  simp_rw [tsum_eq_iSup_sum' s hs, ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm
    (f := fun N x => (∑ u ∈ s N, ‖tensorHaarBlock hp u.2 u.1 f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
    (fun N => (Finset.aemeasurable_fun_sum _ fun u _ =>
      (Lp.aestronglyMeasurable (tensorHaarBlock hp u.2 u.1 f)).eNorm.pow_const 2).pow_const _)
    (.of_forall fun x a b hab => ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (hmono hab)) (by norm_num))]
  apply iSup_le
  intro N
  simp only [s, Finset.product_eq_sprod, Finset.sum_product]
  simp_rw [tensorHaarSquare_range_eq_ofReal hp N f]
  rw [show (fun x => ENNReal.ofReal (Real.sqrt
      (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ‖tensorHaarBlock hp j k f x‖ ^ 2))) = ENNReal.ofReal ∘
      (fun x => Real.sqrt (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ‖tensorHaarBlock hp j k f x‖ ^ 2)) from rfl,
    eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)]
  exact eLpNorm_tensorHaarSquare_range_le hp1 hp N f

end
end SparseGridCertificate
