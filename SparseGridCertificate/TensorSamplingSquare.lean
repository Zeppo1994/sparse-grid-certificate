import SparseGridCertificate.TensorPeetreMaximal
import SparseGridCertificate.SamplingSquare

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private theorem continuous_coordinateSamplingPieceList_eval {d : ℕ} (is : List (Fin d))
    (j : Fin d → ℕ) {G : Type*} [TopologicalSpace G] (f : G → UnitAddTorus (Fin d) → ℂ)
    (hf : ∀ x, Continuous (fun g => f g x)) (x : UnitAddTorus (Fin d)) :
    Continuous (fun g => coordinateSamplingPieceList is j (f g) x) := by
  induction is generalizing x with
  | nil => exact hf x
  | cons i is ih =>
    generalize hji : j i = k
    change Continuous (fun g => coordinateSamplingPiece i (j i) (coordinateSamplingPieceList is j (f g)) x)
    rw [hji]
    cases k with
    | zero => exact ih _
    | succ k =>
      exact (ih (Function.update x i (dyadicLeftEndpoint (k + 1) (x i)))).sub
        (ih (Function.update x i (dyadicLeftEndpoint k (x i))))

/-- The anisotropic Peetre bound for a sampling piece of any continuous
input with finite mixed Sobolev norm. -/
theorem tensorSamplingPieceList_le_tsum_axesPeetre {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (hr : max p⁻¹ (1 / 2) < r) (f : C(UnitAddTorus (Fin d), ℂ)) (hf : InMixedSobolev p r f)
    (j : Fin d → ℕ) (M : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (x : UnitAddTorus (Fin d)) :
    ‖coordinateSamplingPieceList (List.finRange d) j f x‖ₑ ≤
      samplingBandConstant M ^ d * ∑' k : Fin d → ℕ,
        (∏ i, samplingBandFactor a (j i) (k i)) *
          torusAxesPeetre (List.finRange d) k a (fun z => ‖fourierBlock k f z‖ₑ) x := by
  have hlim := tendsto_fourierLevelPolynomial p r hp hr f hf
  have hcont : Continuous (fun g : C(UnitAddTorus (Fin d), ℂ) =>
      coordinateSamplingPieceList (List.finRange d) j g x) :=
    continuous_coordinateSamplingPieceList_eval _ _ (fun g : C(UnitAddTorus (Fin d), ℂ) => ⇑g) continuous_eval_const _
  apply le_of_tendsto ((hcont.enorm.tendsto f).comp hlim)
  apply Eventually.of_forall
  intro K
  simp only [Function.comp_apply, coe_fourierLevelPolynomial_eq_sum, coordinateSamplingPieceList_sum, Finset.sum_apply]
  refine (enorm_sum_le _ _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine (Finset.sum_le_sum (fun k _ => ?_)).trans (ENNReal.sum_le_tsum K)
  have h := coordinateSamplingPieceList_le_axesPeetre (List.finRange d) (List.nodup_finRange _) j k M
    ha ha₁ (fourierBlock k f) (fun i _ => torusHasAxisBand_fourierBlock k f i) x
  rw [← List.prod_toFinset _ (List.nodup_finRange d), List.toFinset_finRange,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans_eq (mul_assoc _ _ _)

/-- The strong maximal constant at the integrability and square exponents
required by the sampling analysis. -/
noncomputable def tensorStrongFactor (d : ℕ) (p σ : ℝ) : ℝ≥0∞ :=
  ((2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal (p / σ)) (ENNReal.ofReal (2 / σ))) ^ d) ^ σ⁻¹

theorem tensorStrongFactor_ne_top (d : ℕ) {p σ : ℝ} (hσ : 0 < σ) (hσp : σ < p) (hσ₂ : σ < 2) :
    tensorStrongFactor d p σ ≠ ∞ := by
  apply ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ.le)
  apply ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top _)
  exact Torus.periodicFSConst_ne_top (ofReal_one_lt ((one_lt_div hσ).mpr hσp)) ENNReal.ofReal_ne_top
    (ofReal_one_lt ((one_lt_div hσ).mpr hσ₂))

theorem torusAxesMaxPower_two_sequence_bound {d : ℕ} (is : List (Fin (d + 1)))
    {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [Infinite I] {p σ : ℝ} (hσ : 0 < σ) (hσp : σ < p) (hσ₂ : σ < 2)
    (g : I → X d → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => torusAxesMaxPower is σ (g j) x)) (ENNReal.ofReal p) volume ≤
      tensorStrongFactor is.length p σ * eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => g j x)) (ENNReal.ofReal p) volume := by
  let p₀ := ENNReal.ofReal (p / σ)
  let q₀ := ENNReal.ofReal (2 / σ)
  let w := ENNReal.ofReal σ
  have hp₁ : 1 < p₀ := ofReal_one_lt ((one_lt_div hσ).mpr hσp)
  have hq₁ : 1 < q₀ := ofReal_one_lt ((one_lt_div hσ).mpr hσ₂)
  have hpw : p₀ * w = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg (hσ.trans hσp).le hσ.le), div_mul_cancel₀ _ hσ.ne']
  have hqw : q₀ * w = 2 := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) hσ.le), div_mul_cancel₀ _ hσ.ne', ENNReal.ofReal_ofNat]
  have h := torusAxesMaxPower_countable_sequence_bound is hp₁ ENNReal.ofReal_ne_top hq₁ hσ g hg
  rwa [hpw, hqw] at h

/-- Proposition 3's weighted sampling square estimate for actual tensor
pieces in arbitrary positive dimension. -/
theorem exists_tensorSamplingSquare_bound {d : ℕ} {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : C(X d, ℂ), InMixedSobolev p r f →
      trigSquareNorm p r (fun j => coordinateSamplingPieceList (List.finRange (d + 1)) j f) ≤
        C * mixedSobolevNorm p r f := by
  obtain ⟨a, σ, ha, har, hσ, hs, hσp, hσ₂⟩ := samplingSquare_parameters hp hr
  obtain ⟨M, hM⟩ := exists_nat_gt (a * σ)
  have hM₁ : 1 < M := by exact_mod_cast hs.trans hM
  have hp₀ := zero_lt_one.trans hp
  have hσ₀ := zero_lt_one.trans hσ
  let is := List.finRange (d + 1)
  let S := (samplingBandConstant M * ENNReal.almostDiagonalConst (r - a) (1 - a)) ^ (d + 1)
  let D := (periodicPeetreConst (Fin 1) M (a * σ) σ ^ (d + 1)) ^ σ⁻¹
  let F := tensorStrongFactor (d + 1) p σ
  have hS : S ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (samplingBandConstant_ne_top hM₁)
      (ENNReal.almostDiagonalConst_ne_top (sub_pos.mpr har) (by linarith)))
  have hD : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ₀.le)
    (ENNReal.pow_ne_top (periodicPeetreConst_ne_top (d := Fin 1) M (by simpa using hs) hσ))
  refine ⟨(S * D) * F, ENNReal.mul_ne_top (ENNReal.mul_ne_top hS hD)
    (tensorStrongFactor_ne_top _ hσ₀ hσp hσ₂), ?_⟩
  intro f hf
  let U (j : Fin (d + 1) → ℕ) := coordinateSamplingPieceList is j f
  let G (j : Fin (d + 1) → ℕ) (x : X d) := Rd.mixedWeight r j * ‖fourierBlock j f x‖ₑ
  let H (j : Fin (d + 1) → ℕ) := torusAxesMaxPower is σ (G j)
  have hU (j : Fin (d + 1) → ℕ) : Measurable (U j) := measurable_coordinateSamplingPieceList j f
  have hB (j : Fin (d + 1) → ℕ) : Measurable (fourierBlock j f) := by
    have hc : Continuous (fourierBlock j f) := by unfold fourierBlock; fun_prop
    exact hc.measurable
  have hG (j : Fin (d + 1) → ℕ) : Measurable (G j) := (hB j).eNorm.const_mul _
  have hpoint (x : X d) :
      ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖U j x‖ₑ) ≤
        (S * D) * ENNReal.lqNorm 2 (fun j => H j x) := by
    let V (k : Fin (d + 1) → ℕ) := torusAxesMaxPower is σ (fun z => ‖fourierBlock k f z‖ₑ) x
    have hu (j : Fin (d + 1) → ℕ) : ‖U j x‖ₑ ≤ samplingBandConstant M ^ (d + 1) * ∑' k,
        (∏ i, samplingBandFactor a (j i) (k i)) * (D * V k) := by
      refine (tensorSamplingPieceList_le_tsum_axesPeetre p r hp₀ hr f hf j M ha.le (har.trans hr₁).le x).trans ?_
      refine mul_le_mul_right (tsum_le_tsum fun k => mul_le_mul_right ?_ _) _
      have hh := torusAxesPeetre_le_maxPower is (List.nodup_finRange _) k a σ M hs hσ hM.le
        (fourierBlock k f) (fun i _ => torusHasAxisBand_fourierBlock k f i) x
      simpa only [is, List.length_finRange, D, V] using hh
    refine (sampling_weighted_lqNorm_le har.le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu).trans_eq ?_
    have he (k : Fin (d + 1) → ℕ) : Rd.mixedWeight r k * (D * V k) = D * H k x := by
      rw [mul_left_comm]
      congr 1
      symm
      exact torusAxesMaxPower_const_mul is hσ₀ (Rd.mixedWeight_ne_top _ _) _ _
    simp_rw [he]
    rw [ENNReal.lqNorm_const_mul, ← mul_assoc]
  have hmeas : Measurable (fun x : X d => ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖U j x‖ₑ)) :=
    measurable_lqNorm_comp (fun j => (hU j).eNorm.const_mul _) 2
  have hmain := eLpNorm_mono_eNorm (μ := (volume : Measure (X d))) (p := ENNReal.ofReal p)
    (g := fun x : X d => (S * D) * ENNReal.lqNorm 2 (fun j => H j x))
    hmeas.aestronglyMeasurable (fun x => by simpa only [eNorm_eq_self] using hpoint x)
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp₀),
    ← trigSquareNorm_eq_vectorLp p r hp₀ U hU] at hmain
  letI : Infinite (Fin (d + 1) → ℕ) := Infinite.of_injective (fun n _ => n) (fun _ _ h => congrFun h 0)
  have hv := torusAxesMaxPower_two_sequence_bound is hσ₀ hσp hσ₂ G hG
  have hlen : is.length = d + 1 := List.length_finRange
  rw [hlen] at hv
  change eLpNorm (fun x : X d => ENNReal.lqNorm 2 (fun j => H j x)) (ENNReal.ofReal p) volume ≤
    F * eLpNorm (fun x : X d => ENNReal.lqNorm 2 (fun j => G j x)) (ENNReal.ofReal p) volume at hv
  rw [← trigSquareNorm_eq_vectorLp p r hp₀ _ hB, trigSquareNorm_fourierBlock] at hv
  exact hmain.trans ((mul_le_mul_right hv _).trans_eq (mul_assoc _ _ _).symm)

end SparseGridCertificate
