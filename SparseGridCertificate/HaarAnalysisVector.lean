import SparseGridCertificate.HaarAnalysisOverlap
import SparseGridCertificate.HaarAnalysisKhintchine
import TauCeti.MeasureTheory.Function.Lp.Iterated

open MeasureTheory
open scoped ENNReal RealInnerProductSpace unitInterval

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]


/-- A random signed sum of a finite Lp family. -/
def randomLpFamily {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (n : ℕ) (f : Fin n → Lp 𝕜 p μ) (ω : Fin n → ℝ) : Lp 𝕜 p μ :=
  ∑ i, (ω i : 𝕜) • f i

/-- Pointwise representatives of a random Lp family. -/
theorem randomLpFamily_coe_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (n : ℕ) (f : Fin n → Lp 𝕜 p μ) (ω : Fin n → ℝ) :
    randomLpFamily n f ω =ᵐ[μ] fun x => ∑ i, (ω i : 𝕜) * f i x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin n => (ω i : 𝕜) • f i),
    ae_all_iff.2 fun i : Fin n => Lp.coeFn_smul (ω i : 𝕜) (f i)] with x hs hm
  change (∑ i, (ω i : 𝕜) • f i) x = _
  rw [hs]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hm i]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- Random signed family values are jointly measurable in the spatial and
sign variables. -/
theorem randomLpFamily_joint_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (n : ℕ) (f : Fin n → Lp 𝕜 p μ) :
    AEStronglyMeasurable (fun z : α × (Fin n → ℝ) => ∑ i, (z.2 i : 𝕜) * f i z.1)
      (μ.prod (signCubeMeasure n)) := by
  have hf (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => f i z.1) :=
    (Lp.stronglyMeasurable _).comp_measurable measurable_fst
  have hω (i : Fin n) : StronglyMeasurable (fun z : α × (Fin n → ℝ) => (z.2 i : 𝕜)) := by
    apply RCLike.continuous_ofReal.comp_stronglyMeasurable
    exact ((continuous_apply i).measurable.comp measurable_snd).stronglyMeasurable
  exact (Finset.stronglyMeasurable_fun_sum _ fun i _ => (hω i).mul (hf i)).aestronglyMeasurable

/-- The spatial Lp seminorm of the pointwise sign sum is the norm of its
corresponding Lp class. -/
theorem eLpNorm_randomLpFamily {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (n : ℕ) (f : Fin n → Lp 𝕜 p μ) (ω : Fin n → ℝ) :
    eLpNorm (fun x => ∑ i, (ω i : 𝕜) * f i x) p μ = ‖randomLpFamily n f ω‖ₑ := by
  rw [← eLpNorm_congr_ae (randomLpFamily_coe_ae n f ω), ← Lp.eNorm_def]

/-- Uniform Khintchine control of the Lp norms of random signed Lp families. -/
theorem eLpNorm_randomLpFamily_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] (n m : ℕ) (hm : 0 < m) (hp : p ≤ (2 * m : ℕ))
    (f : Fin n → Lp 𝕜 p μ) :
    eLpNorm (fun ω : Fin n → ℝ => ‖randomLpFamily n f ω‖ₑ) p (signCubeMeasure n) ≤
      (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ)) *
        eLpNorm (fun x => Real.sqrt (∑ i, ‖f i x‖ ^ 2)) p μ := by
  let F : α × (Fin n → ℝ) → 𝕜 := fun z => ∑ i, (z.2 i : 𝕜) * f i z.1
  have hF : AEStronglyMeasurable F (μ.prod (signCubeMeasure n)) :=
    randomLpFamily_joint_aestronglyMeasurable n f
  have hleft := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left (p := p) hF
  have hright := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := p) hF
  have hpoint (x : α) : eLpNorm (fun ω : Fin n → ℝ => F (x, ω)) p (signCubeMeasure n) ≤
      (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ)) *
        ENNReal.ofReal (Real.sqrt (∑ i, ‖f i x‖ ^ 2)) :=
    by simpa only [F, RCLike.real_smul_eq_coe_mul] using
      signCube_eLpNorm_le_sqrt_energy n m hm hp (fun i => f i x)
  have hmono : eLpNorm (fun x => eLpNorm (fun ω : Fin n → ℝ => F (x, ω)) p (signCubeMeasure n)) p μ ≤
      eLpNorm (fun x => (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ)) *
        ENNReal.ofReal (Real.sqrt (∑ i, ‖f i x‖ ^ 2))) p μ := by
    apply eLpNorm_mono_eNorm_ae (hF.eLpNorm_prod_right)
    exact Filter.Eventually.of_forall fun x => by simpa only [eNorm_eq_self] using hpoint x
  rw [← hright, hleft] at hmono
  have he : (fun ω : Fin n → ℝ => eLpNorm (fun x => F (x, ω)) p μ) =
      fun ω => ‖randomLpFamily n f ω‖ₑ := by
    funext ω
    exact eLpNorm_randomLpFamily n f ω
  rw [he] at hmono
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  rw [eLpNorm_const_mul_ennreal_of_pos hp0] at hmono
  rw [show (fun x => ENNReal.ofReal (Real.sqrt (∑ i, ‖f i x‖ ^ 2))) =
    ENNReal.ofReal ∘ (fun x => Real.sqrt (∑ i, ‖f i x‖ ^ 2)) from rfl,
    eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)] at hmono
  exact hmono


/-- Randomizing a finite family controls its total square energy by the
Lp norm of the resulting Hilbert-valued sign sum. -/
theorem signCube_matrix_energy_le (n : ℕ) {β : Type*} [Fintype β] {r : ℝ≥0∞} (hr : 1 ≤ r)
    (a : Fin n → β → 𝕜) :
    ENNReal.ofReal (Real.sqrt (∑ i, ∑ j, ‖a i j‖ ^ 2)) ≤
      3 * eLpNorm (fun ω : Fin n → ℝ =>
        Real.sqrt (∑ j, ‖∑ i, (ω i : 𝕜) * a i j‖ ^ 2)) r (signCubeMeasure n) := by
  let v : Fin n → EuclideanSpace 𝕜 β := fun i => WithLp.toLp 2 (fun j => a i j)
  have hv : (∑ i, ‖v i‖ ^ 2) = ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [v, EuclideanSpace.norm_sq_eq]
  have hnorm (ω : Fin n → ℝ) :
      ‖∑ i, ω i • v i‖ = Real.sqrt (∑ j, ‖∑ i, (ω i : 𝕜) * a i j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [v, RCLike.real_smul_eq_coe_mul]
  have h := signCube_sqrt_energy_le_three_eLpNorm_one n v
  rw [hv] at h
  have hfin : eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • v i) 1 (signCubeMeasure n) ≠ ∞ :=
    (signCube_sum_memLp n v 1).eLpNorm_ne_top
  have hnonneg : 0 ≤ (eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • v i) 1 (signCubeMeasure n)).toReal := ENNReal.toReal_nonneg
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin] at h'
  have hnormeq : eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • v i) 1 (signCubeMeasure n) =
      eLpNorm (fun ω : Fin n → ℝ => Real.sqrt (∑ j, ‖∑ i, (ω i : 𝕜) * a i j‖ ^ 2)) 1 (signCubeMeasure n) := by
    rw [← eLpNorm_norm _ (signCube_sum_memLp n v 1).aestronglyMeasurable]
    congr 1
    funext ω
    exact hnorm ω
  rw [hnormeq] at h'
  apply h'.trans
  gcongr
  exact eLpNorm_le_eLpNorm_of_exponent_le hr


/-- Vector-valued extension of a finite scalar square-function estimate,
with constants independent of both finite index sets. -/
theorem eLpNorm_vectorSquare_le {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] [Fintype β] (n m : ℕ) (hm : 0 < m) (hp : p ≤ (2 * m : ℕ))
    (B : β → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ) (C : ℝ≥0∞)
    (hB : ∀ g : Lp 𝕜 p μ,
      eLpNorm (fun x => Real.sqrt (∑ j, ‖B j g x‖ ^ 2)) p μ ≤ C * ‖g‖ₑ)
    (f : Fin n → Lp 𝕜 p μ) :
    eLpNorm (fun x => Real.sqrt (∑ i, ∑ j, ‖B j (f i) x‖ ^ 2)) p μ ≤
      (3 * C * (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))) *
        eLpNorm (fun x => Real.sqrt (∑ i, ‖f i x‖ ^ 2)) p μ := by
  let ν := signCubeMeasure n
  let F : α × (Fin n → ℝ) → ℝ := fun z =>
    Real.sqrt (∑ j, ‖∑ i, (z.2 i : 𝕜) * B j (f i) z.1‖ ^ 2)
  have hF : AEStronglyMeasurable F (μ.prod ν) := by
    have hFj (j : β) := randomLpFamily_joint_aestronglyMeasurable n (fun i => B j (f i))
    apply AEMeasurable.aestronglyMeasurable
    have hm := Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hFj j).aemeasurable.norm.pow_const 2
    exact Real.continuous_sqrt.measurable.comp_aemeasurable hm
  have hV : AEStronglyMeasurable
      (fun x => Real.sqrt (∑ i, ∑ j, ‖B j (f i) x‖ ^ 2)) μ := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (Lp.stronglyMeasurable (B j (f i))).measurable.norm.pow_const 2
  have hpoint (x : α) : ENNReal.ofReal (Real.sqrt (∑ i, ∑ j, ‖B j (f i) x‖ ^ 2)) ≤
      3 * eLpNorm (fun ω : Fin n → ℝ => F (x, ω)) p ν :=
    signCube_matrix_energy_le n Fact.out (fun i j => B j (f i) x)
  have hmono : eLpNorm (fun x => Real.sqrt (∑ i, ∑ j, ‖B j (f i) x‖ ^ 2)) p μ ≤
      3 * eLpNorm (fun x => eLpNorm (fun ω : Fin n → ℝ => F (x, ω)) p ν) p μ := by
    have h := eLpNorm_mono_eNorm_ae (p := p)
      (g := fun x => 3 * eLpNorm (fun ω : Fin n → ℝ => F (x, ω)) p ν) hV
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self]
          using hpoint x)
    rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)] at h
    exact h
  have hspatial (ω : Fin n → ℝ) : eLpNorm (fun x => F (x, ω)) p μ ≤
      C * ‖randomLpFamily n f ω‖ₑ := by
    have hcoe (j : β) : B j (randomLpFamily n f ω) =ᵐ[μ]
        fun x => ∑ i, (ω i : 𝕜) * B j (f i) x := by
      have he : B j (randomLpFamily n f ω) = randomLpFamily n (fun i => B j (f i)) ω := by
        simp [randomLpFamily, map_sum]
      rw [he]
      exact randomLpFamily_coe_ae n (fun i => B j (f i)) ω
    have hsquare : (fun x => Real.sqrt (∑ j, ‖B j (randomLpFamily n f ω) x‖ ^ 2)) =ᵐ[μ]
        (fun x => F (x, ω)) := by
      filter_upwards [ae_all_iff.2 hcoe] with x hx
      simp only [F, hx]
    rw [← eLpNorm_congr_ae hsquare]
    exact hB _
  rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF] at hmono
  have hbound : eLpNorm (fun ω => eLpNorm (fun x => F (x, ω)) p μ) p ν ≤
      C * eLpNorm (fun ω => ‖randomLpFamily n f ω‖ₑ) p ν := by
    have h := eLpNorm_mono_eNorm_ae (p := p)
      (g := fun ω => C * ‖randomLpFamily n f ω‖ₑ) (hF.eLpNorm_prod_left)
      (Filter.Eventually.of_forall fun ω => by simpa only [eNorm_eq_self] using hspatial ω)
    rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)] at h
    exact h
  calc
    _ ≤ 3 * eLpNorm (fun ω => eLpNorm (fun x => F (x, ω)) p μ) p ν := hmono
    _ ≤ 3 * (C * eLpNorm (fun ω => ‖randomLpFamily n f ω‖ₑ) p ν) := by gcongr
    _ ≤ _ := by
      have h := eLpNorm_randomLpFamily_le n m hm hp f
      calc
        _ ≤ 3 * (C * ((ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ)) *
          eLpNorm (fun x => Real.sqrt (∑ i, ‖f i x‖ ^ 2)) p μ)) := by gcongr
        _ = _ := by ring


/-- The finite rectangular tensor Haar square estimate, expressed through a
finite product index. -/
theorem eLpNorm_tensorHaarRectangle_le (hp1 : 1 < p) (hp : p ≠ ∞) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm (fun x => Real.sqrt (∑ u : Fin (K + 1) × Fin (J + 1),
      ‖tensorHaarBlock hp u.2.val u.1.val f x‖ ^ 2)) p
        ((volume : Measure I).prod (volume : Measure I)) ≤
      (9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2)) * ‖f‖ₑ := by
  have h := eLpNorm_tensorHaarSquare_le hp1 hp J K f
  simp only [Fintype.sum_prod_type] at ⊢
  have hC : 0 ≤ (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 := sq_nonneg _
  rw [ENNReal.ofReal_mul hC, ofReal_norm] at h
  simpa only [mul_assoc] using h

/-- The rectangular tensor Haar square function extends uniformly to finite
families, with a bound independent of the number of functions and levels. -/
theorem eLpNorm_vectorTensorHaarRectangle_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (n m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ)) (J K : ℕ)
    (f : Fin n → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm (fun x => Real.sqrt (∑ i, ∑ u : Fin (K + 1) × Fin (J + 1),
      ‖tensorHaarBlock hp u.2.val u.1.val (f i) x‖ ^ 2)) p
      ((volume : Measure I).prod (volume : Measure I)) ≤
      (3 * (9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2)) *
        (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))) *
      eLpNorm (fun x => Real.sqrt (∑ i, ‖f i x‖ ^ 2)) p
        ((volume : Measure I).prod (volume : Measure I)) := by
  exact eLpNorm_vectorSquare_le n m hm hpm
    (fun u : Fin (K + 1) × Fin (J + 1) => tensorHaarBlockL hp u.2.val u.1.val)
    (9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2))
    (fun g => by simpa only [tensorHaarBlockL_apply] using
      eLpNorm_tensorHaarRectangle_le hp1 hp J K g) f

end
end SparseGridCertificate
