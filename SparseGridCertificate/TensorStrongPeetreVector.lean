import SparseGridCertificate.TensorStrongPeetreBandwidth
import SparseGridCertificate.TensorMaximalPower

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- The product Peetre envelope is measurable for finite-valued inputs.
The supremum is lower semicontinuous in independent real base coordinates. -/
theorem measurable_torusProductPeetreAtBandwidth {d : ℕ}
    (b : Fin (d + 1) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (G : X d → ℝ≥0∞) (hG : ∀ x, G x ≠ ∞) :
    Measurable (torusProductPeetreAtBandwidth b a G) := by
  let H (u : Fin (d + 1) → Line) : ℝ≥0∞ := ⨆ y : Fin (d + 1) → Line,
    G (fun i => Torus.quotientProj (y i) 0) * ∏ i, torusBandwidthPeetreWeight (b i) a (u i) (y i)
  have hH : Measurable H := by
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro y
    have hw (i : Fin (d + 1)) : Continuous (fun u : Fin (d + 1) → Line =>
        torusBandwidthPeetreWeight (b i) a (u i) (y i)) := by
      have hd : Continuous (fun u : Fin (d + 1) → Line =>
          (1 + ENNReal.ofReal (b i) * ‖u i - y i‖ₑ : ℝ≥0∞)) :=
        continuous_const.add ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
          (((continuous_apply i).sub continuous_const).enorm))
      exact continuous_inv.comp (ENNReal.continuous_rpow_const.comp hd)
    have hp : Continuous (fun u : Fin (d + 1) → Line =>
        ∏ i, torusBandwidthPeetreWeight (b i) a (u i) (y i)) := by
      apply continuous_iff_continuousAt.mpr
      intro u
      apply ENNReal.tendsto_finsetProd_of_ne_top
      · intro i _
        exact (hw i).continuousAt
      · intro i _
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (torusBandwidthPeetreWeight_le_one (b i) ha _ _)
    exact ((ENNReal.continuous_const_mul (hG _)).comp hp).lowerSemicontinuous
  have hlift : Measurable (fun x : X d => fun i => torusCoordinateLift (fun _ => x i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_torusCoordinateLift.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply i)
  exact hH.comp hlift

/-- Vector-valued product Peetre estimate with independently chosen real
bandwidths and the full scalar endpoint range. -/
theorem torusPolynomial_productPeetreAtBandwidth_vector {d : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (has : 1 ≤ a * σ)
    (b : ℕ → Fin (d + 1) → ℝ) (S : ℕ → Finset (Fin (d + 1) → ℤ))
    (c : ℕ → (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ l n, n ∈ S l → ∀ i, |(n i : ℝ)| ≤ b l i) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun l =>
        torusProductPeetreAtBandwidth (b l) a (fun z => ‖torusFinitePolynomial (S l) (c l) z‖ₑ) x))
          (p * ENNReal.ofReal σ) volume ≤
      B * eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ)
        (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (p * ENNReal.ofReal σ) volume := by
  obtain ⟨C, hC, hpoint⟩ := torusPolynomial_productPeetreAtBandwidth_endpoint (d := d) ha hσ has
  let is : List (Fin (d + 1)) := List.finRange (d + 1)
  let F (l : ℕ) (x : X d) := ‖torusFinitePolynomial (S l) (c l) x‖ₑ
  let P (l : ℕ) (x : X d) := torusProductPeetreAtBandwidth (b l) a (F l) x
  let M (l : ℕ) := torusAxesMaxPower is σ (F l)
  let C₁ := C ^ σ⁻¹
  let C₂ := ((2 * Torus.periodicFSConst (Fin 1) p q) ^ is.length) ^ σ⁻¹
  have hC₁ : C₁ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ.le) hC
  have hC₂ : C₂ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ.le)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) (Torus.periodicFSConst_ne_top hp1 hp hq1)))
  refine ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, ?_⟩
  have hF (l : ℕ) : Measurable (F l) := (continuous_torusFinitePolynomial (S l) (c l)).measurable.eNorm
  have hP (l : ℕ) : Measurable (P l) :=
    measurable_torusProductPeetreAtBandwidth (b l) ha (F l) (fun _ => eNorm_ne_top)
  have hdom (l : ℕ) (x : X d) : P l x ≤ C₁ * M l x := by
    have hs := (hpoint (b l) (S l) (c l) (hS l) x).trans
      (mul_le_mul_right (torusStrongMax_le_axesMax (fun z => F l z ^ σ) ((hF l).pow_const _) x) C)
    have hh := ENNReal.rpow_le_rpow hs (inv_nonneg.mpr hσ.le)
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hσ.le)] at hh
    exact hh
  have hmono : eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun l => P l x))
      (p * ENNReal.ofReal σ) volume ≤
      C₁ * eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun l => M l x))
        (p * ENNReal.ofReal σ) volume := by
    calc
      _ ≤ eLpNorm (fun x => C₁ * ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun l => M l x)) _ _ := by
        apply eLpNorm_mono_eNorm (measurable_lqNorm_comp hP _).aestronglyMeasurable
        intro x
        simp only [eNorm_eq_self, ← ENNReal.lqNorm_const_mul]
        exact ENNReal.lqNorm_mono (fun l => hdom l x)
      _ = _ := eLpNorm_const_mul_ennreal_of_pos (ENNReal.mul_pos (zero_lt_one.trans hp1).ne' (ENNReal.ofReal_pos.mpr hσ).ne')
  have hm := torusAxesMaxPower_sequence_bound is hp1 hp hq1 hσ F hF
  simpa only [P, F, C₂, mul_assoc] using hmono.trans (mul_le_mul_right hm C₁)

/-- The vector endpoint in the usual Lp(ℓq) exponents. The auxiliary power
may be below one, provided it is smaller than both exponents. -/
theorem torusPolynomial_productPeetreAtBandwidth_vector_real {d : ℕ} {p q a σ : ℝ}
    (hσ : 0 < σ) (hσp : σ < p) (hσq : σ < q) (ha : 0 ≤ a) (has : 1 ≤ a * σ)
    (b : ℕ → Fin (d + 1) → ℝ) (S : ℕ → Finset (Fin (d + 1) → ℤ))
    (c : ℕ → (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ l n, n ∈ S l → ∀ i, |(n i : ℝ)| ≤ b l i) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      eLpNorm (fun x => ENNReal.lqNorm (ENNReal.ofReal q) (fun l =>
        torusProductPeetreAtBandwidth (b l) a (fun z => ‖torusFinitePolynomial (S l) (c l) z‖ₑ) x))
          (ENNReal.ofReal p) volume ≤
      B * eLpNorm (fun x => ENNReal.lqNorm (ENNReal.ofReal q)
        (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (ENNReal.ofReal p) volume := by
  have hp : 1 < ENNReal.ofReal (p / σ) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (hσ.trans hσp) hσ)).2 ((one_lt_div hσ).mpr hσp)
  have hq : 1 < ENNReal.ofReal (q / σ) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (hσ.trans hσq) hσ)).2 ((one_lt_div hσ).mpr hσq)
  have heP : ENNReal.ofReal (p / σ) * ENNReal.ofReal σ = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg (hσ.trans hσp).le hσ.le), div_mul_cancel₀ _ hσ.ne']
  have heQ : ENNReal.ofReal (q / σ) * ENNReal.ofReal σ = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (div_nonneg (hσ.trans hσq).le hσ.le), div_mul_cancel₀ _ hσ.ne']
  have h := torusPolynomial_productPeetreAtBandwidth_vector (p := ENNReal.ofReal (p / σ))
    (q := ENNReal.ofReal (q / σ)) hp ENNReal.ofReal_ne_top hq ha hσ has b S c hS
  simpa only [heP, heQ] using h

/-- Choose a power below both exponents that reaches the rectangle endpoint. -/
theorem exists_productPeetre_power {p q a : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : max p⁻¹ q⁻¹ < a) : ∃ σ : ℝ, 0 < σ ∧ σ < p ∧ σ < q ∧ 1 ≤ a * σ := by
  have ha0 : 0 < a := (inv_pos.mpr hp).trans ((le_max_left _ _).trans_lt ha)
  have hap : 1 / a < p := by
    apply (div_lt_iff₀ ha0).mpr
    have hh := (le_max_left p⁻¹ q⁻¹).trans_lt ha
    have hh' : 1 < a * p := by
      have ht : (1 : ℝ) / p < a := by simpa only [one_div] using hh
      have := (div_lt_iff₀ hp).mp ht
      nlinarith
    linarith
  have haq : 1 / a < q := by
    apply (div_lt_iff₀ ha0).mpr
    have hh := (le_max_right p⁻¹ q⁻¹).trans_lt ha
    have hh' : 1 < a * q := by
      have ht : (1 : ℝ) / q < a := by simpa only [one_div] using hh
      have := (div_lt_iff₀ hq).mp ht
      nlinarith
    linarith
  obtain ⟨σ, hlow, hhigh⟩ := exists_between (lt_min hap haq)
  refine ⟨σ, (div_pos zero_lt_one ha0).trans hlow,
    hhigh.trans_le (min_le_left _ _), hhigh.trans_le (min_le_right _ _), ?_⟩
  simpa only [mul_comm] using ((div_lt_iff₀ ha0).mp hlow).le

/-- Appendix A's vector inequality for finite real p and q. -/
theorem torusPolynomial_productPeetre_vector_corollary {d : ℕ} {p q a : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : max p⁻¹ q⁻¹ < a)
    (b : ℕ → Fin (d + 1) → ℝ) (S : ℕ → Finset (Fin (d + 1) → ℤ))
    (c : ℕ → (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ l n, n ∈ S l → ∀ i, |(n i : ℝ)| ≤ b l i) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      eLpNorm (fun x => ENNReal.lqNorm (ENNReal.ofReal q) (fun l =>
        torusProductPeetreAtBandwidth (b l) a (fun z => ‖torusFinitePolynomial (S l) (c l) z‖ₑ) x))
          (ENNReal.ofReal p) volume ≤
      B * eLpNorm (fun x => ENNReal.lqNorm (ENNReal.ofReal q)
        (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (ENNReal.ofReal p) volume := by
  obtain ⟨σ, hσ, hσp, hσq, has⟩ := exists_productPeetre_power hp hq ha
  have ha0 : 0 ≤ a := (inv_pos.mpr hp).le.trans ((le_max_left _ _).trans_lt ha).le
  exact torusPolynomial_productPeetreAtBandwidth_vector_real hσ hσp hσq ha0 has b S c hS

/-- Appendix A's vector inequality with the supremum sequence exponent. -/
theorem torusPolynomial_productPeetre_vector_corollary_top {d : ℕ} {p a : ℝ}
    (hp : 0 < p) (ha : p⁻¹ < a)
    (b : ℕ → Fin (d + 1) → ℝ) (S : ℕ → Finset (Fin (d + 1) → ℤ))
    (c : ℕ → (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ l n, n ∈ S l → ∀ i, |(n i : ℝ)| ≤ b l i) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      eLpNorm (fun x => ENNReal.lqNorm ∞ (fun l =>
        torusProductPeetreAtBandwidth (b l) a (fun z => ‖torusFinitePolynomial (S l) (c l) z‖ₑ) x))
          (ENNReal.ofReal p) volume ≤
      B * eLpNorm (fun x => ENNReal.lqNorm ∞
        (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (ENNReal.ofReal p) volume := by
  have ha0 : 0 < a := (inv_pos.mpr hp).trans ha
  have hap : 1 / a < p := by
    apply (div_lt_iff₀ ha0).mpr
    have ht : (1 : ℝ) / p < a := by simpa only [one_div] using ha
    have hh := (div_lt_iff₀ hp).mp ht
    nlinarith
  obtain ⟨σ, hlow, hσp⟩ := exists_between hap
  have hσ : 0 < σ := (div_pos zero_lt_one ha0).trans hlow
  have has : 1 ≤ a * σ := by simpa only [mul_comm] using ((div_lt_iff₀ ha0).mp hlow).le
  have hp' : 1 < ENNReal.ofReal (p / σ) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hp hσ)).2 ((one_lt_div hσ).mpr hσp)
  have heP : ENNReal.ofReal (p / σ) * ENNReal.ofReal σ = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp.le hσ.le), div_mul_cancel₀ _ hσ.ne']
  have heQ : (∞ : ℝ≥0∞) * ENNReal.ofReal σ = ∞ := ENNReal.top_mul (ENNReal.ofReal_pos.mpr hσ).ne'
  have h := torusPolynomial_productPeetreAtBandwidth_vector (p := ENNReal.ofReal (p / σ))
    (q := ∞) hp' ENNReal.ofReal_ne_top (by simp) ha0.le hσ has b S c hS
  simpa only [heP, heQ] using h


end SparseGridCertificate
