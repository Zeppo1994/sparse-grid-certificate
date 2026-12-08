import SparseGridCertificate.FourierEmbedding
import SparseGridCertificate.TrigBandComponents
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

/-- Retain exactly the sharp Fourier blocks in a finite set of levels. -/
noncomputable def fourierLevelPolynomial {d : ℕ} (K : Finset (Fin d → ℕ))
    (f : C(UnitAddTorus (Fin d), ℂ)) : C(UnitAddTorus (Fin d), ℂ) :=
  trigBandPolynomial K (fun _ => mFourierCoeff f)

/-- The selected common sharp Fourier blocks are reproduced exactly. -/
theorem fourierBlock_fourierLevelPolynomial {d : ℕ} (K : Finset (Fin d → ℕ))
    (f : C(UnitAddTorus (Fin d), ℂ)) (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    fourierBlock k (fourierLevelPolynomial K f) x = if k ∈ K then fourierBlock k f x else 0 := by
  by_cases hk : k ∈ K
  · rw [if_pos hk, fourierLevelPolynomial, fourierBlock_trigBandPolynomial_of_mem _ _ _ hk]
    rfl
  · rw [if_neg hk, fourierLevelPolynomial, fourierBlock_trigBandPolynomial_of_notMem _ _ _ hk]

theorem mFourierCoeff_continuous_sub {d : ℕ} (f g : C(UnitAddTorus (Fin d), ℂ))
    (n : Fin d → ℤ) : mFourierCoeff (⇑f - ⇑g) n = mFourierCoeff f n - mFourierCoeff g n := by
  unfold mFourierCoeff
  simp only [Pi.sub_apply, smul_sub]
  exact integral_sub
    (((mFourier (-n)).continuous.smul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((mFourier (-n)).continuous.smul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem fourierBlock_continuous_sub {d : ℕ} (f g : C(UnitAddTorus (Fin d), ℂ))
    (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    fourierBlock k (⇑f - ⇑g) x = fourierBlock k f x - fourierBlock k g x := by
  simp only [fourierBlock, mFourierCoeff_continuous_sub, sub_mul, Finset.sum_sub_distrib]

/-- The error keeps exactly the omitted sharp blocks. -/
theorem fourierBlock_sub_fourierLevelPolynomial {d : ℕ} (K : Finset (Fin d → ℕ))
    (f : C(UnitAddTorus (Fin d), ℂ)) (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    fourierBlock k (⇑f - ⇑(fourierLevelPolynomial K f)) x = if k ∈ K then 0 else fourierBlock k f x := by
  rw [fourierBlock_continuous_sub, fourierBlock_fourierLevelPolynomial]
  split_ifs <;> simp

/-- Removing sharp blocks is contractive in the exact mixed Sobolev norm. -/
theorem mixedSobolevNorm_fourierLevelPolynomial_le {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (K : Finset (Fin d → ℕ)) (f : C(UnitAddTorus (Fin d), ℂ)) :
    mixedSobolevNorm p r (fourierLevelPolynomial K f) ≤ mixedSobolevNorm p r f := by
  unfold mixedSobolevNorm
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply tsum_le_tsum
  intro k
  dsimp only [Pi.le_def] at *
  simp only [fourierBlock_fourierLevelPolynomial]
  split_ifs <;> simp

/-- Sharp finite Fourier polynomials converge to an input in its mixed Sobolev
norm as the retained finite sets exhaust the sharp levels. -/
theorem tendsto_mixedSobolevNorm_sub_fourierLevelPolynomial {d : ℕ} (p r : ℝ)
    (hp : 0 < p) (f : C(UnitAddTorus (Fin d), ℂ)) (hf : mixedSobolevNorm p r f < ∞) :
    Tendsto (fun K => mixedSobolevNorm p r (⇑f - ⇑(fourierLevelPolynomial K f))) atTop (𝓝 0) := by
  let w (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :=
    ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ i, k i : ℕ)) * ‖fourierBlock k f x‖ ^ 2)
  let W (x : UnitAddTorus (Fin d)) := ∑' k, w k x
  let U (K : Finset (Fin d → ℕ)) (x : UnitAddTorus (Fin d)) := ∑' k : {k // k ∉ K}, w k x
  have hw (k : Fin d → ℕ) : Measurable (w k) := by
    have hc : Continuous (fourierBlock k f) := by unfold fourierBlock; fun_prop
    exact (continuous_const.mul (hc.norm.pow 2)).measurable.ennreal_ofReal
  have hW : Measurable (fun x => W x ^ (p / 2)) := (Measurable.tsum hw).pow_const _
  have hU (K : Finset (Fin d → ℕ)) : Measurable (fun x => U K x ^ (p / 2)) :=
    (Measurable.tsum (fun k : {k // k ∉ K} => hw k)).pow_const _
  have hlimit : (∫⁻ x, W x ^ (p / 2)) ≠ ∞ := by
    intro h
    change (∫⁻ x, W x ^ (p / 2)) ^ p⁻¹ < ∞ at hf
    rw [h, ENNReal.top_rpow_of_pos (by positivity)] at hf
    exact (lt_irrefl ∞) hf
  have htend : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Tendsto (fun K => U K x ^ (p / 2)) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top hW hlimit] with x hx
    have hfin : W x ≠ ∞ := by
      intro h
      rw [h, ENNReal.top_rpow_of_pos (by positivity)] at hx
      exact (lt_irrefl ∞) hx
    have h := ENNReal.tendsto_tsum_compl_atTop_zero hfin
    simpa only [Function.comp_def, U, ENNReal.zero_rpow_of_pos (show 0 < p / 2 by positivity)] using
      (ENNReal.continuous_rpow_const (y := p / 2)).tendsto 0 |>.comp h
  have hdom (K : Finset (Fin d → ℕ)) (x : UnitAddTorus (Fin d)) : U K x ^ (p / 2) ≤ W x ^ (p / 2) :=
    ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective Subtype.val_injective (fun k => w k x)) (by positivity)
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := volume)
    (fun x => W x ^ (p / 2)) (Eventually.of_forall hU)
    (Eventually.of_forall fun K => Eventually.of_forall (hdom K)) hlimit htend
  rw [lintegral_zero] at h
  have hn : ∀ K, mixedSobolevNorm p r (⇑f - ⇑(fourierLevelPolynomial K f)) =
      (∫⁻ x, U K x ^ (p / 2)) ^ p⁻¹ := by
    intro K
    unfold mixedSobolevNorm
    congr 1
    apply lintegral_congr
    intro x
    congr 1
    let s : Set (Fin d → ℕ) := (↑K : Set (Fin d → ℕ))ᶜ
    change _ = ∑' k : s, (fun k => w k x) k
    rw [tsum_subtype s (fun k => w k x)]
    apply tsum_congr
    intro k
    rw [fourierBlock_sub_fourierLevelPolynomial]
    by_cases hk : k ∈ K <;> simp [hk, w, s, Set.indicator]
  simp_rw [hn]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] using
      (ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0 |>.comp h

/-- In the continuous input range the same approximation also converges uniformly. -/
theorem tendsto_fourierLevelPolynomial {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (hr : max p⁻¹ (1 / 2) < r) (f : C(UnitAddTorus (Fin d), ℂ)) (hf : InMixedSobolev p r f) :
    Tendsto (fun K => fourierLevelPolynomial K f) atTop (𝓝 f) := by
  have hK : Tendsto (trigBandUnion (d := d)) atTop atTop := by
    refine tendsto_atTop.2 fun F => eventually_atTop.2 ⟨F.image (fun n => ((frequencyBoxEquiv d).symm n).1), ?_⟩
    intro K hK n hn
    exact Finset.mem_biUnion.mpr ⟨_, hK (Finset.mem_image_of_mem _ hn),
      by
        have he : ((frequencyBoxEquiv d).symm n).2.val = n := (frequencyBoxEquiv d).apply_symm_apply n
        conv_lhs => rw [← he]
        exact ((frequencyBoxEquiv d).symm n).2.2⟩
  have h := (hasSum_fourier_of_inMixedSobolev p r hp hr f hf).comp hK
  refine h.congr fun K => ?_
  ext x
  rw [fourierLevelPolynomial, trigBandPolynomial, synthesizeFourier_apply]
  simp only [Function.comp_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact (Finset.sum_coe_sort _ _).symm

end SparseGridCertificate
