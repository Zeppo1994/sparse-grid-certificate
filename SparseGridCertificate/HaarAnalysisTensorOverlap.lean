import SparseGridCertificate.HaarAnalysisTensorReverse
import SparseGridCertificate.BlockError

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A finite family of actual all-axis Haar projections on the torus. -/
def torusTensorHaarFamily {ι : Type*} (hp : p ≠ ∞) (s : Finset ι)
    (U : ι → Finset (Fin (d + 1) → ℕ))
    (f : ι → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
  ∑ γ ∈ s, ∑ u ∈ U γ, torusTensorHaarProjection hp (List.finRange (d + 1)) u (f γ)

/-- A tensor level selects exactly those projected family members that
contain that level. -/
theorem torusTensorHaarProjection_family {ι : Type*} [DecidableEq ι]
    (hp : p ≠ ∞) (s : Finset ι) (U : ι → Finset (Fin (d + 1) → ℕ))
    (f : ι → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) (u : Fin (d + 1) → ℕ) :
    torusTensorHaarProjection hp (List.finRange (d + 1)) u (torusTensorHaarFamily hp s U f) =
      ∑ γ ∈ s.filter (fun γ => u ∈ U γ), torusTensorHaarProjection hp (List.finRange (d + 1)) u (f γ) := by
  classical
  unfold torusTensorHaarFamily
  simp only [map_sum, ← ContinuousLinearMap.comp_apply, torusTensorHaarProjection_comp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro γ hγ
  by_cases hu : u ∈ U γ
  · simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem u hu]
    · simp
    · intro v hv hne
      simp [Ne.symm hne]
  · simp only [hu, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro v hv
    have hne : u ≠ v := by intro h; apply hu; simpa [h] using hv
    simp [hne]

/-- Weighted pointwise overlap inequality at one tensor Haar level. -/
theorem torusTensorHaarFamily_overlap_pointwise {ι : Type*} [DecidableEq ι]
    (hp : p ≠ ∞) (s : Finset ι) (U : ι → Finset (Fin (d + 1) → ℕ)) (w : ι → ℝ)
    (f : ι → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hw : ∀ γ ∈ s, 0 < w γ) (B : ℝ) (hB : 0 ≤ B)
    (hoverlap : ∀ u, ∑ γ ∈ s.filter (fun γ => u ∈ U γ), w γ ≤ B)
    (u : Fin (d + 1) → ℕ) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))),
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (torusTensorHaarFamily hp s U f) x‖ ^ 2 ≤
        B * ∑ γ ∈ s.filter (fun γ => u ∈ U γ),
          ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (f γ) x‖ ^ 2 / w γ := by
  classical
  rw [torusTensorHaarProjection_family]
  filter_upwards [Lp.coeFn_finsetSum (s.filter (fun γ => u ∈ U γ))
    (fun γ => torusTensorHaarProjection hp (List.finRange (d + 1)) u (f γ))] with x hx
  rw [hx, Finset.sum_apply]
  exact (weighted_sum_norm_sq_le (s.filter (fun γ => u ∈ U γ)) w
    (fun γ => torusTensorHaarProjection hp (List.finRange (d + 1)) u (f γ) x)
    (fun γ hγ => hw γ (Finset.mem_filter.mp hγ).1)).trans
      (mul_le_mul_of_nonneg_right (hoverlap u) (Finset.sum_nonneg fun γ hγ =>
        div_nonneg (sq_nonneg _) (hw γ (Finset.mem_filter.mp hγ).1).le))

/-- The full square of a finite-level family equals its finite rectangle square. -/
theorem torusTensorHaarFamily_square_eq_rectangle {ι : Type*} [DecidableEq ι]
    (hp : p ≠ ∞) (s : Finset ι) (U : ι → Finset (Fin (d + 1) → ℕ)) (N : ℕ)
    (f : ι → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hU : ∀ i ∈ s, ∀ u ∈ U i, ∀ a, u a ≤ N) :
    (fun x => (∑' u : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (torusTensorHaarFamily hp s U f) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
      fun x => ENNReal.ofReal (Real.sqrt (∑ levels : Fin (d + 1) → Fin (N + 1),
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) (fun a => (levels a).val)
          (torusTensorHaarFamily hp s U f) x‖ ^ 2)) := by
  let R := torusHaarLevelRectangle d N
  have hz (u : Fin (d + 1) → ℕ) (hu : u ∉ R) :
      torusTensorHaarProjection hp (List.finRange (d + 1)) u (torusTensorHaarFamily hp s U f) = 0 := by
    rw [torusTensorHaarProjection_family]
    have he : s.filter (fun i => u ∈ U i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      apply hu
      exact (mem_torusHaarLevelRectangle d N u).2 (hU i hi'.1 u hi'.2)
    simp [he]
  have hae : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ u : Fin (d + 1) → ℕ,
      u ∉ R → torusTensorHaarProjection hp (List.finRange (d + 1)) u (torusTensorHaarFamily hp s U f) x = 0 := by
    filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))] with x hx u hu
    rw [hz u hu]
    simpa using hx
  filter_upwards [hae] with x hx
  rw [tsum_eq_sum (s := R) (fun u hu => by rw [hx u hu]; simp)]
  rw [← sum_torusHaarLevelRectangle]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
  simp [Real.sqrt_eq_rpow, one_div]

/-- The normalized tensor projections have the desired weighted energy. -/
theorem torusTensorHaarProjection_weight_normalize {ι : Type*} [Countable ι]
    (hp : p ≠ ∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : ι → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ (i : ι) (u : Fin (d + 1) → ℕ),
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u
        ((((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i) x‖ ^ 2 =
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (f i) x‖ ^ 2 / w i := by
  have hcoe (i : ι) (u : Fin (d + 1) → ℕ) :
      torusTensorHaarProjection hp (List.finRange (d + 1)) u ((((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i) =ᵐ[volume]
      fun x => (((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) * torusTensorHaarProjection hp (List.finRange (d + 1)) u (f i) x := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (((Real.sqrt (w i))⁻¹ : ℝ) : ℂ)
      (torusTensorHaarProjection hp (List.finRange (d + 1)) u (f i))] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun u => hcoe i u] with x hx i u
  rw [hx i u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (hw i).le]
  ring

/-- The weighted pointwise overlap inequality summed over a finite level rectangle. -/
theorem torusTensorHaarFamily_rectangle_overlap_pointwise (hp : p ≠ ∞) (n N : ℕ)
    (U : Fin n → Finset (Fin (d + 1) → ℕ)) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (f : Fin n → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (B : ℝ) (hB : 0 ≤ B)
    (hoverlap : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))),
      (∑ levels : Fin (d + 1) → Fin (N + 1),
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) (fun a => (levels a).val)
          (torusTensorHaarFamily hp Finset.univ U f) x‖ ^ 2) ≤
      B * ∑ i : Fin n, ∑ levels : Fin (d + 1) → Fin (N + 1),
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) (fun a => (levels a).val)
          ((((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i) x‖ ^ 2 := by
  let R := torusHaarLevelRectangle d N
  have hlevel : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ u : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (torusTensorHaarFamily hp Finset.univ U f) x‖ ^ 2 ≤
        B * ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i),
          ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (f i) x‖ ^ 2 / w i :=
    ae_all_iff.2 fun u => torusTensorHaarFamily_overlap_pointwise hp Finset.univ U w f
      (fun i _ => hw i) B hB hoverlap u
  filter_upwards [hlevel, torusTensorHaarProjection_weight_normalize hp w hw f] with x hx hn
  have hbound : ∑ u ∈ R,
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (torusTensorHaarFamily hp Finset.univ U f) x‖ ^ 2 ≤
      B * ∑ i : Fin n, ∑ u ∈ R,
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u
          ((((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i) x‖ ^ 2 := by
    calc
      _ ≤ ∑ u ∈ R, B * ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i),
          ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (f i) x‖ ^ 2 / w i := Finset.sum_le_sum fun u _ => hx u
      _ = B * ∑ u ∈ R, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i),
          ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (f i) x‖ ^ 2 / w i := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ∑ u ∈ R, ∑ i : Fin n,
          ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u
            ((((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i) x‖ ^ 2 := by
        gcongr with u hu
        simp_rw [← hn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by rw [Finset.sum_comm]
  have hrect (g : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
      (∑ levels : Fin (d + 1) → Fin (N + 1),
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) (fun a => (levels a).val) g x‖ ^ 2) =
      ∑ u ∈ R, ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u g x‖ ^ 2 :=
    sum_torusHaarLevelRectangle (d := d) (N := N)
      (fun u => ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u g x‖ ^ 2)
  simp_rw [hrect]
  exact hbound

/-- The weighted all-dimensional Haar-overlap inequality on a finite level rectangle. -/
theorem eLpNorm_torusTensorHaarFamily_overlap_le (hp1 : 1 < p) (hp : p ≠ ∞)
    {q : ℝ≥0∞} [p.HolderConjugate q] (hq1 : 1 < q) (hq : q ≠ ∞)
    (n N mp mq : ℕ) (hmp : 0 < mp) (hmq : 0 < mq)
    (hpm : p ≤ (2 * mp : ℕ)) (hqm : q ≤ (2 * mq : ℕ))
    (U : Fin n → Finset (Fin (d + 1) → ℕ)) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (f : Fin n → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (B : ℝ) (hB : 0 ≤ B)
    (hoverlap : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B)
    (hU : ∀ i, ∀ u ∈ U i, ∀ a, u a ≤ N) :
    eLpNorm (torusTensorHaarFamily hp Finset.univ U f) p volume ≤
      ((1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)) * ENNReal.ofReal (Real.sqrt B) *
        (3 * (torusAxisVectorSquareConstant p mp) ^ (d + 1) *
          (ENNReal.ofReal ((mp : ℝ) ^ mp)) ^ (1 / (2 * mp : ℝ)))) *
      eLpNorm (fun x => Real.sqrt (∑ i : Fin n,
        ‖((((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i) x‖ ^ 2)) p volume := by
  let μ := (volume : Measure (UnitAddTorus (Fin (d + 1))))
  let F := torusTensorHaarFamily hp Finset.univ U f
  let g : Fin n → Lp ℂ p μ := fun i => (((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i
  let Cq : ℝ≥0∞ := 1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)
  let Cp : ℝ≥0∞ := 3 * (torusAxisVectorSquareConstant p mp) ^ (d + 1) *
      (ENNReal.ofReal ((mp : ℝ) ^ mp)) ^ (1 / (2 * mp : ℝ))
  let V (x : UnitAddTorus (Fin (d + 1))) := Real.sqrt (∑ levels : Fin (d + 1) → Fin (N + 1),
    ‖torusTensorHaarProjection hp (List.finRange (d + 1)) (fun a => (levels a).val) F x‖ ^ 2)
  let W (x : UnitAddTorus (Fin (d + 1))) := Real.sqrt (∑ i : Fin n, ∑ levels : Fin (d + 1) → Fin (N + 1),
    ‖torusTensorHaarProjection hp (List.finRange (d + 1)) (fun a => (levels a).val) (g i) x‖ ^ 2)
  have hrev : eLpNorm F p μ ≤ Cq * eLpNorm V p μ := by
    have h := eLpNorm_le_torusTensorHaarSquare hp1 hp hq1 hq mp mq hmp hmq hpm hqm F
    rw [eLpNorm_congr_ae (torusTensorHaarFamily_square_eq_rectangle hp Finset.univ U N f
      (fun i _ u hu => hU i u hu))] at h
    rw [show (fun x => ENNReal.ofReal (V x)) = ENNReal.ofReal ∘ V from rfl,
      eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)] at h
    exact h
  have hV : AEStronglyMeasurable V μ := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun levels _ =>
      (Lp.stronglyMeasurable (torusTensorHaarProjection hp (List.finRange (d + 1))
        (fun a => (levels a).val) F)).measurable.norm.pow_const 2
  have hpoint : ∀ᵐ x ∂μ, V x ≤ Real.sqrt B * W x := by
    filter_upwards [torusTensorHaarFamily_rectangle_overlap_pointwise hp n N U w hw f B hB hoverlap] with x hx
    have h := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_mul hB] at h
    exact h
  have hVW : eLpNorm V p μ ≤ ENNReal.ofReal (Real.sqrt B) * eLpNorm W p μ := by
    have h := eLpNorm_mono_ae (p := p) (g := fun x => Real.sqrt B * W x) hV (hpoint.mono fun x hx => by
      have hv : 0 ≤ V x := Real.sqrt_nonneg _
      have hw : 0 ≤ W x := Real.sqrt_nonneg _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hv,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hw)] using hx)
    have heq : (fun x => Real.sqrt B * W x) = (Real.sqrt B) • W := by funext x; rfl
    rw [heq, eLpNorm_const_smul] at h
    simpa [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h
  have hvec : eLpNorm W p μ ≤ Cp * eLpNorm (fun x => Real.sqrt (∑ i, ‖g i x‖ ^ 2)) p μ :=
    eLpNorm_vectorTorusTensorHaarSquare_le hp1 hp n mp hmp hpm N g
  calc
    _ ≤ Cq * eLpNorm V p μ := hrev
    _ ≤ Cq * (ENNReal.ofReal (Real.sqrt B) * eLpNorm W p μ) := by gcongr
    _ ≤ Cq * (ENNReal.ofReal (Real.sqrt B) *
        (Cp * eLpNorm (fun x => Real.sqrt (∑ i, ‖g i x‖ ^ 2)) p μ)) := by gcongr
    _ = _ := by dsimp only [Cq, Cp, g]; ring

/-- Dividing each function by the square root of its weight gives exactly
the manuscript's weighted square energy. -/
theorem torusWeightNormalized_square_ae {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : ι → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    (fun x => Real.sqrt (∑ i, ‖((((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i) x‖ ^ 2)) =ᵐ[volume]
      fun x => Real.sqrt (∑ i, ‖f i x‖ ^ 2 / w i) := by
  have hcoe (i : ι) : ((((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) • f i) =ᵐ[volume]
      fun x => (((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) * f i x := by
    filter_upwards [Lp.coeFn_smul (((Real.sqrt (w i))⁻¹ : ℝ) : ℂ) (f i)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [ae_all_iff.2 hcoe] with x hx
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hx i, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (hw i).le]
  ring

/-- Weighted all-dimensional Haar overlap with the finite containing
rectangle selected internally. -/
theorem eLpNorm_torusTensorHaarFamily_overlap_weighted (hp1 : 1 < p) (hp : p ≠ ∞)
    {q : ℝ≥0∞} [p.HolderConjugate q] (hq1 : 1 < q) (hq : q ≠ ∞)
    (n mp mq : ℕ) (hmp : 0 < mp) (hmq : 0 < mq)
    (hpm : p ≤ (2 * mp : ℕ)) (hqm : q ≤ (2 * mq : ℕ))
    (U : Fin n → Finset (Fin (d + 1) → ℕ)) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (f : Fin n → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (B : ℝ) (hB : 0 ≤ B)
    (hoverlap : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B) :
    eLpNorm (torusTensorHaarFamily hp Finset.univ U f) p volume ≤
      ((1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)) * ENNReal.ofReal (Real.sqrt B) *
        (3 * (torusAxisVectorSquareConstant p mp) ^ (d + 1) *
          (ENNReal.ofReal ((mp : ℝ) ^ mp)) ^ (1 / (2 * mp : ℝ)))) *
      eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ‖f i x‖ ^ 2 / w i)) p volume := by
  let N := Finset.univ.sup (fun i : Fin n => (U i).sup (fun u => Finset.univ.sup u))
  have hU : ∀ i, ∀ u ∈ U i, ∀ a, u a ≤ N := by
    intro i u hu a
    have h₀ : u a ≤ Finset.univ.sup u := Finset.le_sup (f := u) (Finset.mem_univ a)
    have h₁ := Finset.le_sup (f := fun u : Fin (d + 1) → ℕ => Finset.univ.sup u) hu
    have h₂ : (U i).sup (fun u => Finset.univ.sup u) ≤ N :=
      Finset.le_sup (f := fun i : Fin n => (U i).sup (fun u => Finset.univ.sup u)) (Finset.mem_univ i)
    exact h₀.trans (h₁.trans h₂)
  have h := eLpNorm_torusTensorHaarFamily_overlap_le hp1 hp hq1 hq n N mp mq hmp hmq hpm hqm
    U w hw f B hB hoverlap hU
  rw [eLpNorm_congr_ae (torusWeightNormalized_square_ae w hw f)] at h
  exact h

/-- The all-dimensional weighted Haar overlap constant depends only on p
and the dimension, uniformly over all finite families and level sets. -/
theorem exists_torusTensorHaarFamily_overlap_constant (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : ℕ) (U : Fin n → Finset (Fin (d + 1) → ℕ))
      (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
      (f : Fin n → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
      (B : ℝ), 0 ≤ B →
      (∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B) →
      eLpNorm (torusTensorHaarFamily hp Finset.univ U f) p volume ≤
        C * ENNReal.ofReal (Real.sqrt B) * eLpNorm (fun x =>
          Real.sqrt (∑ i : Fin n, ‖f i x‖ ^ 2 / w i)) p volume := by
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  letI : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp1.le
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp.lt_top
  have hq : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1.ne'
  have hpR : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hqR : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq).2 hq1
  obtain ⟨mp, hmp⟩ := exists_nat_gt p.toReal
  obtain ⟨mq, hmq⟩ := exists_nat_gt q.toReal
  have hmp0 : 0 < mp := by
    have : (0 : ℝ) < mp := by linarith
    exact_mod_cast this
  have hmq0 : 0 < mq := by
    have : (0 : ℝ) < mq := by linarith
    exact_mod_cast this
  have hpm : p ≤ (2 * mp : ℕ) := by
    apply (ENNReal.toReal_le_toReal hp (ENNReal.natCast_ne_top _)).1
    have h : p.toReal ≤ ((2 * mp : ℕ) : ℝ) := by push_cast; nlinarith
    simpa using h
  have hqm : q ≤ (2 * mq : ℕ) := by
    apply (ENNReal.toReal_le_toReal hq (ENNReal.natCast_ne_top _)).1
    have h : q.toReal ≤ ((2 * mq : ℕ) : ℝ) := by push_cast; nlinarith
    simpa using h
  let Cq : ℝ≥0∞ := 1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)
  let Cp : ℝ≥0∞ := 3 * (torusAxisVectorSquareConstant p mp) ^ (d + 1) *
    (ENNReal.ofReal ((mp : ℝ) ^ mp)) ^ (1 / (2 * mp : ℝ))
  refine ⟨Cq * Cp, ?_, ?_⟩
  · simp [Cq, Cp, ENNReal.mul_eq_top, torusAxisVectorSquareConstant_ne_top _ hmp0,
      torusAxisVectorSquareConstant_ne_top _ hmq0, ENNReal.rpow_ne_top_of_nonneg (by positivity)]
  · intro n U w hw f B hB hoverlap
    have h := eLpNorm_torusTensorHaarFamily_overlap_weighted hp1 hp hq1 hq n mp mq hmp0 hmq0 hpm hqm
      U w hw f B hB hoverlap
    convert h using 1 <;> dsimp only [Cq, Cp] <;> ring

end
end SparseGridCertificate
