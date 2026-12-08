import SparseGridCertificate.HaarAnalysisVector
import SparseGridCertificate.HaarAnalysisTorus

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A projected family has no Haar levels outside the union of its level sets. -/
theorem tensorHaarFamily_block_eq_zero {ι : Type*} [DecidableEq ι]
    (hp : p ≠ ∞) (s : Finset ι) (U : ι → Finset (ℕ × ℕ))
    (f : ι → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (u : ℕ × ℕ) (hu : ∀ i ∈ s, u ∉ U i) :
    tensorHaarBlock hp u.2 u.1 (tensorHaarFamily hp s U f) = 0 := by
  rw [tensorHaarBlock_tensorHaarFamily]
  have he : s.filter (fun i => u ∈ U i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro i hi
    exact hu i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  simp [he]

/-- For finite-level input families, the full square function is the finite
rectangular square function containing all levels. -/
theorem tensorHaarFamily_square_eq_rectangle {ι : Type*} [DecidableEq ι]
    (hp : p ≠ ∞) (s : Finset ι) (U : ι → Finset (ℕ × ℕ)) (N : ℕ)
    (f : ι → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (hU : ∀ i ∈ s, ∀ u ∈ U i, u.1 ≤ N ∧ u.2 ≤ N) :
    (fun x => (∑' u : ℕ × ℕ,
      ‖tensorHaarBlock hp u.2 u.1 (tensorHaarFamily hp s U f) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[
        (volume : Measure I).prod (volume : Measure I)]
      fun x => ENNReal.ofReal (Real.sqrt (∑ k ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (N + 1), ‖tensorHaarBlock hp j k (tensorHaarFamily hp s U f) x‖ ^ 2)) := by
  let R : Finset (ℕ × ℕ) := (Finset.range (N + 1)).product (Finset.range (N + 1))
  have hz (u : ℕ × ℕ) (hu : u ∉ R) :
      tensorHaarBlock hp u.2 u.1 (tensorHaarFamily hp s U f) = 0 := by
    apply tensorHaarFamily_block_eq_zero
    intro i hi hui
    apply hu
    change u ∈ (Finset.range (N + 1)).product (Finset.range (N + 1))
    simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hU i hi u hui).1, Nat.lt_succ_of_le (hU i hi u hui).2⟩
  have hae : ∀ᵐ x ∂((volume : Measure I).prod (volume : Measure I)), ∀ u : ℕ × ℕ,
      u ∉ R → tensorHaarBlock hp u.2 u.1 (tensorHaarFamily hp s U f) x = 0 := by
    filter_upwards [Lp.coeFn_zero 𝕜 p ((volume : Measure I).prod (volume : Measure I))] with x hx u hu
    rw [hz u hu]
    simpa using hx
  filter_upwards [hae] with x hx
  rw [tsum_eq_sum (s := R) (fun u hu => by rw [hx u hu]; simp)]
  simp only [R, Finset.product_eq_sprod, Finset.sum_product]
  exact tensorHaarSquare_range_eq_ofReal hp N (tensorHaarFamily hp s U f) x


/-- Dividing each function by the square root of its weight converts the
weighted block energy to ordinary square energy. -/
theorem tensorHaarBlock_weight_normalize {ι : Type*} [Countable ι]
    (hp : p ≠ ∞) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : ι → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ∀ᵐ x ∂((volume : Measure I).prod (volume : Measure I)), ∀ (i : ι) (u : ℕ × ℕ),
      ‖tensorHaarBlock hp u.2 u.1 ((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) x‖ ^ 2 =
        ‖tensorHaarBlock hp u.2 u.1 (f i) x‖ ^ 2 / w i := by
  have hcoe (i : ι) (u : ℕ × ℕ) :
      tensorHaarBlock hp u.2 u.1 ((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) =ᵐ[
        (volume : Measure I).prod (volume : Measure I)]
      fun x => (((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) * tensorHaarBlock hp u.2 u.1 (f i) x := by
    have he : tensorHaarBlock hp u.2 u.1 ((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) =
        (((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • tensorHaarBlock hp u.2 u.1 (f i) := by
      change tensorHaarBlockL hp u.2 u.1 _ = _
      exact map_smul (tensorHaarBlockL hp u.2 u.1) _ _
    rw [he]
    filter_upwards [Lp.coeFn_smul (((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜)
      (tensorHaarBlock hp u.2 u.1 (f i))] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun u => hcoe i u] with x hx i u
  rw [hx i u, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (hw i).le]
  ring


/-- The weighted overlap estimate summed over a finite Haar rectangle,
pointwise on the unit square. -/
theorem tensorHaarFamily_rectangle_overlap_pointwise (hp : p ≠ ∞) (n N : ℕ)
    (U : Fin n → Finset (ℕ × ℕ)) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (f : Fin n → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (B : ℝ) (hB : 0 ≤ B)
    (hoverlap : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B) :
    ∀ᵐ x ∂((volume : Measure I).prod (volume : Measure I)),
      (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ‖tensorHaarBlock hp j k (tensorHaarFamily hp Finset.univ U f) x‖ ^ 2) ≤
      B * ∑ i : Fin n, ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ‖tensorHaarBlock hp j k ((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) x‖ ^ 2 := by
  let R : Finset (ℕ × ℕ) := (Finset.range (N + 1)).product (Finset.range (N + 1))
  have hlevel : ∀ᵐ x ∂((volume : Measure I).prod (volume : Measure I)), ∀ u : ℕ × ℕ,
      ‖tensorHaarBlock hp u.2 u.1 (tensorHaarFamily hp Finset.univ U f) x‖ ^ 2 ≤
        B * ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i),
          ‖tensorHaarBlock hp u.2 u.1 (f i) x‖ ^ 2 / w i :=
    ae_all_iff.2 fun u => tensorHaarFamily_overlap_pointwise hp Finset.univ U w f
      (fun i _ => hw i) B hB hoverlap u
  filter_upwards [hlevel, tensorHaarBlock_weight_normalize hp w hw f] with x hx hn
  have hbound : ∑ u ∈ R, ‖tensorHaarBlock hp u.2 u.1 (tensorHaarFamily hp Finset.univ U f) x‖ ^ 2 ≤
      B * ∑ i : Fin n, ∑ u ∈ R,
        ‖tensorHaarBlock hp u.2 u.1 ((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) x‖ ^ 2 := by
    calc
      _ ≤ ∑ u ∈ R, B * ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i),
          ‖tensorHaarBlock hp u.2 u.1 (f i) x‖ ^ 2 / w i := Finset.sum_le_sum fun u _ => hx u
      _ = B * ∑ u ∈ R, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i),
          ‖tensorHaarBlock hp u.2 u.1 (f i) x‖ ^ 2 / w i := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ∑ u ∈ R, ∑ i : Fin n,
          ‖tensorHaarBlock hp u.2 u.1 ((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) x‖ ^ 2 := by
        gcongr with u hu
        simp_rw [← hn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by rw [Finset.sum_comm]
  simpa only [R, Finset.product_eq_sprod, Finset.sum_product] using hbound


/-- Weighted finite Haar-overlap inequality on the square, with explicit
constants and an arbitrary even moment dominating the Lp exponent. -/
theorem eLpNorm_tensorHaarFamily_overlap_le (hp1 : 1 < p) (hp : p ≠ ∞)
    {q : ℝ≥0∞} [p.HolderConjugate q] (hq1 : 1 < q) (hq : q ≠ ∞)
    (n N m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (U : Fin n → Finset (ℕ × ℕ)) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (f : Fin n → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (B : ℝ) (hB : 0 ≤ B)
    (hoverlap : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B)
    (hU : ∀ i, ∀ u ∈ U i, u.1 ≤ N ∧ u.2 ≤ N) :
    eLpNorm (tensorHaarFamily hp Finset.univ U f) p ((volume : Measure I).prod (volume : Measure I)) ≤
      ((1 + 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)) *
        ENNReal.ofReal (Real.sqrt B) *
        (3 * (9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2)) *
          (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ)))) *
      eLpNorm (fun x => Real.sqrt (∑ i : Fin n,
        ‖((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) x‖ ^ 2)) p
        ((volume : Measure I).prod (volume : Measure I)) := by
  let μ := (volume : Measure I).prod (volume : Measure I)
  let F := tensorHaarFamily hp Finset.univ U f
  let g : Fin n → Lp 𝕜 p μ := fun i => (((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i
  let Cq : ℝ≥0∞ := 1 + 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)
  let Cp : ℝ≥0∞ := 3 * (9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2)) *
      (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))
  let V : (I × I) → ℝ := fun x => Real.sqrt (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    ‖tensorHaarBlock hp j k F x‖ ^ 2)
  let W : (I × I) → ℝ := fun x => Real.sqrt (∑ i : Fin n,
    ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), ‖tensorHaarBlock hp j k (g i) x‖ ^ 2)
  have hrev : eLpNorm F p μ ≤ Cq * eLpNorm V p μ := by
    have h := eLpNorm_le_tensorHaarSquare hp1 hp hq1 hq F
    rw [eLpNorm_congr_ae (tensorHaarFamily_square_eq_rectangle hp Finset.univ U N f
      (fun i _ u hu => hU i u hu))] at h
    rw [show (fun x => ENNReal.ofReal (V x)) = ENNReal.ofReal ∘ V from rfl,
      eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)] at h
    exact h
  have hV : AEStronglyMeasurable V μ := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun j _ =>
      (Lp.stronglyMeasurable (tensorHaarBlock hp j k F)).measurable.norm.pow_const 2
  have hpoint : ∀ᵐ x ∂μ, V x ≤ Real.sqrt B * W x := by
    filter_upwards [tensorHaarFamily_rectangle_overlap_pointwise hp n N U w hw f B hB hoverlap] with x hx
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
  have hvec : eLpNorm W p μ ≤ Cp * eLpNorm (fun x => Real.sqrt (∑ i, ‖g i x‖ ^ 2)) p μ := by
    have h := eLpNorm_vectorTensorHaarRectangle_le hp1 hp n m hm hpm N N g
    simp only [Fintype.sum_prod_type] at h
    have heq (x : I × I) (i : Fin n) : (∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
        ‖tensorHaarBlock hp j.val k.val (g i) x‖ ^ 2) =
        ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          ‖tensorHaarBlock hp j k (g i) x‖ ^ 2 := by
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
    simpa only [W, Cp] using h
  calc
    _ ≤ Cq * eLpNorm V p μ := hrev
    _ ≤ Cq * (ENNReal.ofReal (Real.sqrt B) * eLpNorm W p μ) := by gcongr
    _ ≤ Cq * (ENNReal.ofReal (Real.sqrt B) *
        (Cp * eLpNorm (fun x => Real.sqrt (∑ i, ‖g i x‖ ^ 2)) p μ)) := by gcongr
    _ = _ := by dsimp only [Cq, Cp, g]; ring


/-- The normalized family has exactly the manuscript's weighted pointwise
square energy. -/
theorem weightNormalized_square_ae {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : ι → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    (fun x => Real.sqrt (∑ i, ‖((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) x‖ ^ 2)) =ᵐ[
      (volume : Measure I).prod (volume : Measure I)]
    fun x => Real.sqrt (∑ i, ‖f i x‖ ^ 2 / w i) := by
  have hcoe (i : ι) : ((((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) • f i) =ᵐ[
        (volume : Measure I).prod (volume : Measure I)]
      fun x => (((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) * f i x := by
    filter_upwards [Lp.coeFn_smul (((Real.sqrt (w i))⁻¹ : ℝ) : 𝕜) (f i)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [ae_all_iff.2 hcoe] with x hx
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hx i, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (hw i).le]
  ring

/-- The explicit weighted overlap estimate in the paper's `|fᵢ|²/wᵢ`
form. The rectangle containing the finite level sets is selected internally. -/
theorem eLpNorm_tensorHaarFamily_overlap_weighted (hp1 : 1 < p) (hp : p ≠ ∞)
    {q : ℝ≥0∞} [p.HolderConjugate q] (hq1 : 1 < q) (hq : q ≠ ∞)
    (n m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (U : Fin n → Finset (ℕ × ℕ)) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (f : Fin n → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (B : ℝ) (hB : 0 ≤ B)
    (hoverlap : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B) :
    eLpNorm (tensorHaarFamily hp Finset.univ U f) p ((volume : Measure I).prod (volume : Measure I)) ≤
      ((1 + 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)) *
        ENNReal.ofReal (Real.sqrt B) *
        (3 * (9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2)) *
          (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ)))) *
      eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ‖f i x‖ ^ 2 / w i)) p
        ((volume : Measure I).prod (volume : Measure I)) := by
  let N := Finset.univ.sup (fun i : Fin n => (U i).sup (fun u => max u.1 u.2))
  have hU : ∀ i, ∀ u ∈ U i, u.1 ≤ N ∧ u.2 ≤ N := by
    intro i u hu
    have h₁ := Finset.le_sup (f := fun u : ℕ × ℕ => max u.1 u.2) hu
    have h₂ : (U i).sup (fun u => max u.1 u.2) ≤ N :=
      Finset.le_sup (f := fun i : Fin n => (U i).sup (fun u => max u.1 u.2)) (Finset.mem_univ i)
    exact ⟨(le_max_left _ _).trans (h₁.trans h₂), (le_max_right _ _).trans (h₁.trans h₂)⟩
  have h := eLpNorm_tensorHaarFamily_overlap_le hp1 hp hq1 hq n N m hm hpm U w hw f B hB hoverlap hU
  rw [eLpNorm_congr_ae (weightNormalized_square_ae w hw f)] at h
  exact h


/-- Lemma 15: the weighted Haar overlap constant depends only on p, not on
the finite family, its level sets, weights, or the overlap bound. -/
theorem exists_tensorHaarFamily_overlap_constant (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : ℕ) (U : Fin n → Finset (ℕ × ℕ))
      (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
      (f : Fin n → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
      (B : ℝ), 0 ≤ B →
      (∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B) →
      eLpNorm (tensorHaarFamily hp Finset.univ U f) p ((volume : Measure I).prod (volume : Measure I)) ≤
        C * ENNReal.ofReal (Real.sqrt B) * eLpNorm (fun x =>
          Real.sqrt (∑ i : Fin n, ‖f i x‖ ^ 2 / w i)) p
          ((volume : Measure I).prod (volume : Measure I)) := by
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  letI : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp1.le
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp.lt_top
  have hq : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1.ne'
  have hpR : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  obtain ⟨m, hm⟩ := exists_nat_gt p.toReal
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hpm : p ≤ (2 * m : ℕ) := by
    apply (ENNReal.toReal_le_toReal hp (ENNReal.natCast_ne_top _)).1
    have h : p.toReal ≤ ((2 * m : ℕ) : ℝ) := by push_cast; nlinarith
    simpa using h
  let Cq : ℝ≥0∞ := 1 + 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)
  let Cp : ℝ≥0∞ := 3 * (9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2)) *
      (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))
  refine ⟨Cq * Cp, ?_, ?_⟩
  · simp [Cq, Cp, ENNReal.mul_eq_top, ENNReal.rpow_ne_top_of_nonneg (by positivity)]
  · intro n U w hw f B hB hoverlap
    have h := eLpNorm_tensorHaarFamily_overlap_weighted hp1 hp hq1 hq n m hm0 hpm U w hw f B hB hoverlap
    convert h using 1 <;> dsimp only [Cq, Cp] <;> ring


/-- The weighted Haar overlap estimate for torus inputs, with the torus
square-function norm on the right and the projected pullbacks on the square. -/
theorem exists_torusHaarFamily_overlap_constant (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : ℕ) (U : Fin n → Finset (ℕ × ℕ))
      (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
      (f : Fin n → Lp 𝕜 p (volume : Measure (UnitAddTorus (Fin 2))))
      (B : ℝ), 0 ≤ B →
      (∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), w i ≤ B) →
      eLpNorm (tensorHaarFamily hp Finset.univ U (fun i => torusToSquareLp (f i))) p
        ((volume : Measure I).prod (volume : Measure I)) ≤
        C * ENNReal.ofReal (Real.sqrt B) * eLpNorm (fun z =>
          Real.sqrt (∑ i : Fin n, ‖f i z‖ ^ 2 / w i)) p volume := by
  obtain ⟨C, hC, hCbound⟩ := exists_tensorHaarFamily_overlap_constant (𝕜 := 𝕜) hp1 hp
  refine ⟨C, hC, ?_⟩
  intro n U w hw f B hB hoverlap
  have h := hCbound n U w hw (fun i => torusToSquareLp (f i)) B hB hoverlap
  have hae : (fun x => Real.sqrt (∑ i : Fin n, ‖torusToSquareLp (f i) x‖ ^ 2 / w i)) =ᵐ[
      (volume : Measure I).prod (volume : Measure I)]
      (fun z => Real.sqrt (∑ i : Fin n, ‖f i z‖ ^ 2 / w i)) ∘ squareToTorus := by
    filter_upwards [ae_all_iff.2 fun i : Fin n =>
      Lp.coeFn_compMeasurePreserving (f i) measurePreserving_squareToTorus] with x hx
    simp only [Function.comp_def, torusToSquareLp, hx]
  rw [eLpNorm_congr_ae hae] at h
  have hm : AEStronglyMeasurable (fun z => Real.sqrt (∑ i : Fin n, ‖f i z‖ ^ 2 / w i)) volume := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((Lp.stronglyMeasurable (f i)).measurable.norm.pow_const 2).div measurable_const
  rw [eLpNorm_comp_squareToTorus hm] at h
  exact h

end
end SparseGridCertificate
