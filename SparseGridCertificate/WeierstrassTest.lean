import SparseGridCertificate.TrigAlias
import SparseGridCertificate.TrigSampling
import Mathlib.MeasureTheory.Integral.Pi
import FunctionSpaces.Rd.MixedSmoothness.MixedSequences
import FunctionSpaces.Torus.LpFourierCoefficients

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

noncomputable section

/-- The nonnegative one-dimensional atom in the shifted Weierstrass example,
expressed by the two Fourier characters of frequency `±2^j`. -/
def shiftedWeierstrassAtom (j : ℕ) (x : UnitAddCircle) : ℂ :=
  (1 - (AddCircle.fourier (2 ^ j) x + AddCircle.fourier (-(2 ^ j)) x) / 2) / 2

theorem shiftedWeierstrassAtom_apply_real (j : ℕ) (x : ℝ) :
    shiftedWeierstrassAtom j (x : UnitAddCircle) =
      ((Real.sin (Real.pi * (2 : ℝ) ^ j * x)) ^ 2 : ℝ) := by
  let t := Real.pi * (2 : ℝ) ^ j * x
  have hp : (2 : ℂ) * ↑Real.pi * Complex.I * ((2 ^ j : ℤ) : ℂ) * ↑x / 1 =
      ((2 * t : ℝ) : ℂ) * Complex.I := by dsimp [t]; push_cast; ring
  have hn : (2 : ℂ) * ↑Real.pi * Complex.I * ((-(2 ^ j : ℤ) : ℤ) : ℂ) * ↑x / 1 =
      ((-(2 * t) : ℝ) : ℂ) * Complex.I := by dsimp [t]; push_cast; ring
  rw [shiftedWeierstrassAtom, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  simp only [Complex.ofReal_one]
  rw [hp, hn, Complex.exp_mul_I, Complex.exp_mul_I]
  have hcos : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  change _ = (↑(Real.sin t ^ 2) : ℂ)
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos]
  push_cast
  ring

/-- A shifted Weierstrass atom vanishes at every coarser dyadic grid node. -/
theorem shiftedWeierstrassAtom_dyadicNode {j l : ℕ} (h : l ≤ j) (k : Fin (2 ^ l)) :
    shiftedWeierstrassAtom j (dyadicNode l k) = 0 := by
  let : NeZero (2 ^ l) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hz : (((2 : ℤ) ^ j : ℤ) : ZMod (2 ^ l)) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    push_cast
    have hn : (2 : ZMod (2 ^ l)) ^ l = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ l)
    rw [hn, zero_mul]
  rw [shiftedWeierstrassAtom, ← trigNode_eq_dyadicNode, trigNode_fourier_eq_zmod,
    trigNode_fourier_eq_zmod, hz, Int.cast_neg, hz]
  norm_num

private theorem integral_fourier_ne_zero (n : ℤ) (hn : n ≠ 0) :
    (∫ x : UnitAddCircle, AddCircle.fourier n x) = 0 := by
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := 1) n) 0
  rw [Pi.single_apply, ite_eq_right (Ne.symm hn)] at h
  rw [TorusHaar.volume_eq_haarAddCircle]
  simpa [AddCircle.fourierCoeff] using h

/-- The atom has Haar probability mean `1/2`. -/
theorem integral_shiftedWeierstrassAtom (j : ℕ) :
    (∫ x, shiftedWeierstrassAtom j x) = (1 / 2 : ℂ) := by
  have hi (n : ℤ) : Integrable (fun x : UnitAddCircle => AddCircle.fourier n x) :=
    (AddCircle.fourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun _ : UnitAddCircle => (1 : ℂ)) := integrable_const _
  have hn : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  let f (x : UnitAddCircle) := AddCircle.fourier (2 ^ j) x + AddCircle.fourier (-(2 ^ j)) x
  have hf : Integrable f volume := (hi _).add (hi _)
  have hdiv : Integrable (fun x => f x / 2) volume := hf.div_const 2
  have hsum : (∫ x, f x) = 0 := by
    unfold f
    rw [integral_add (hi _) (hi _), integral_fourier_ne_zero _ hn,
      integral_fourier_ne_zero _ (neg_ne_zero.mpr hn), add_zero]
  change (∫ x : UnitAddCircle, ((fun _ : UnitAddCircle => (1 : ℂ)) x - f x / 2) / 2) = _
  rw [integral_div, integral_sub hc hdiv, integral_div, hsum]
  simp

/-- A single tensor summand of the shifted Weierstrass test function. -/
def shiftedWeierstrassTerm {d : ℕ} (r : ℝ) (j : Fin d → ℕ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ((2 : ℝ) ^ (-r * (∑ i, j i : ℕ)) : ℝ) * ∏ i, shiftedWeierstrassAtom (j i) (x i)

/-- Every discarded tensor term is invisible on all the original sparse-grid
sites. The argument applies to the actual tensor sparse grid in every dimension. -/
theorem shiftedWeierstrassTerm_eq_zero_on_sparseGrid {d N : ℕ} {j : Fin d → ℕ} (r : ℝ)
    (hj : N < ∑ i, j i) {x : UnitAddTorus (Fin d)} (hx : x ∈ tensorSparseGridNodes d N) :
    shiftedWeierstrassTerm r j x = 0 := by
  obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  have hsum : ∑ i, l i ≤ N := (Finset.mem_filter.mp hl).2
  have hcoord : ∃ i, l i ≤ j i := by
    by_contra! h
    exact (not_lt_of_ge ((Finset.sum_le_sum fun i _ => (h i).le).trans hsum)) hj
  obtain ⟨i, hi⟩ := hcoord
  have hz := shiftedWeierstrassAtom_dyadicNode hi (k i)
  unfold shiftedWeierstrassTerm
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

/-- The exact positive mean of a tensor summand, even though its sparse-grid
samples vanish above the cutoff. -/
theorem integral_shiftedWeierstrassTerm {d : ℕ} (r : ℝ) (j : Fin d → ℕ) :
    (∫ x, shiftedWeierstrassTerm r j x) =
      ((2 : ℝ) ^ (-r * (∑ i, j i : ℕ)) : ℝ) * ((1 / 2 : ℂ) ^ d) := by
  unfold shiftedWeierstrassTerm
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod]
  simp [integral_shiftedWeierstrassAtom]


private theorem continuous_shiftedWeierstrassAtom (j : ℕ) :
    Continuous (shiftedWeierstrassAtom j) := by
  unfold shiftedWeierstrassAtom
  fun_prop

private theorem norm_shiftedWeierstrassAtom_le (j : ℕ) (x : UnitAddCircle) :
    ‖shiftedWeierstrassAtom j x‖ ≤ 1 := by
  have h (n : ℤ) : ‖AddCircle.fourier n x‖ = 1 := by simp
  unfold shiftedWeierstrassAtom
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_one (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  have hs := norm_add_le (AddCircle.fourier (2 ^ j) x) (AddCircle.fourier (-(2 ^ j)) x)
  rw [h, h] at hs
  linarith

/-- Each tensor summand, as a continuous map on the torus. -/
def shiftedWeierstrassTermContinuous {d : ℕ} (r : ℝ) (j : Fin d → ℕ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ⟨shiftedWeierstrassTerm r j, continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous_shiftedWeierstrassAtom (j i)).comp (continuous_apply i))⟩

/-- The tensor series converges absolutely in the uniform norm. -/
theorem summable_shiftedWeierstrassTermContinuous {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Summable (fun j : Fin d → ℕ => shiftedWeierstrassTermContinuous r j) := by
  let q := (2 : ℝ≥0∞) ^ (-r)
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hr)
  have hpoint (j : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
      ‖shiftedWeierstrassTerm r j x‖ ≤ (2 : ℝ) ^ (-r * (∑ i, j i : ℕ)) := by
    unfold shiftedWeierstrassTerm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_prod]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_shiftedWeierstrassAtom_le _ _)
  have hmajor (j : Fin d → ℕ) : ‖shiftedWeierstrassTermContinuous r j‖ₑ ≤ q ^ (∑ i, j i) := by
    rw [← ofReal_norm]
    have hn : ‖shiftedWeierstrassTermContinuous r j‖ ≤ (2 : ℝ) ^ (-r * (∑ i, j i : ℕ)) :=
      (ContinuousMap.norm_le _ (by positivity)).mpr (hpoint j)
    calc
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-r * (∑ i, j i : ℕ))) := ENNReal.ofReal_le_ofReal hn
      _ = _ := by
        dsimp only [q]
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul_natCast]
  apply Summable.of_eNorm
  have hbound : (∑' j : Fin d → ℕ, ‖shiftedWeierstrassTermContinuous r j‖ₑ) ≤ ((1 - q)⁻¹) ^ d := by
    refine (tsum_le_tsum hmajor).trans ?_
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    refine (Rd.tsum_prod_le_prod_tsum (fun _ n => q ^ n)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.tsum_geometric]
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne')) hbound

/-- The discarded shifted Weierstrass series as a continuous function. -/
def shiftedWeierstrassTail {d : ℕ} (r : ℝ) (N : ℕ) : C(UnitAddTorus (Fin d), ℂ) :=
  ∑' j : {j : Fin d → ℕ // (∀ i, 0 < j i) ∧ N < ∑ i, j i},
    shiftedWeierstrassTermContinuous r j.val

/-- The whole discarded series is invisible to linear sampling on the original sparse grid. -/
theorem shiftedWeierstrassTail_eq_zero_on_sparseGrid {d N : ℕ} {r : ℝ} (hr : 0 < r)
    {x : UnitAddTorus (Fin d)} (hx : x ∈ tensorSparseGridNodes d N) :
    shiftedWeierstrassTail r N x = 0 := by
  have hs : Summable (fun j : {j : Fin d → ℕ // (∀ i, 0 < j i) ∧ N < ∑ i, j i} =>
      shiftedWeierstrassTermContinuous r j.val) :=
    (summable_shiftedWeierstrassTermContinuous hr).comp_injective Subtype.val_injective
  change ContinuousMap.evalCLM ℂ x (shiftedWeierstrassTail r N) = _
  unfold shiftedWeierstrassTail
  rw [ContinuousLinearMap.map_tsum _ hs]
  simp only [ContinuousMap.evalCLM_apply]
  have h (j : {j : Fin d → ℕ // (∀ i, 0 < j i) ∧ N < ∑ i, j i}) :
      shiftedWeierstrassTermContinuous r j.val x = 0 :=
    shiftedWeierstrassTerm_eq_zero_on_sparseGrid r j.property.2 hx
  simp [h]


/-- All omitted tensor means survive in the integral of the uniformly
convergent tail. -/
theorem integral_shiftedWeierstrassTail {d N : ℕ} {r : ℝ} (hr : 0 < r) :
    (∫ x, shiftedWeierstrassTail (d := d) r N x) =
      ∑' j : {j : Fin d → ℕ // (∀ i, 0 < j i) ∧ N < ∑ i, j i},
        ((2 : ℝ) ^ (-r * (∑ i, j.val i : ℕ)) : ℝ) * ((1 / 2 : ℂ) ^ d) := by
  let T : C(UnitAddTorus (Fin d), ℂ) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := ContinuousMap.toLp _ volume ℂ
  let A := (Torus.coeffCLM 2 (0 : Fin d → ℤ)).comp T
  have hA (f : C(UnitAddTorus (Fin d), ℂ)) : A f = ∫ x, f x := by
    change mFourierCoeff (T f) 0 = _
    rw [Torus.mFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp volume f), mFourierCoeff, neg_zero,
      mFourier_zero]
    simp
  have hs : Summable (fun j : {j : Fin d → ℕ // (∀ i, 0 < j i) ∧ N < ∑ i, j i} =>
      shiftedWeierstrassTermContinuous r j.val) :=
    (summable_shiftedWeierstrassTermContinuous hr).comp_injective Subtype.val_injective
  rw [← hA]
  unfold shiftedWeierstrassTail
  rw [ContinuousLinearMap.map_tsum _ hs]
  apply tsum_congr
  intro j
  rw [hA]
  exact integral_shiftedWeierstrassTerm r j.val


/-- Uniform bound for the univariate tail after keeping the first `M`
positive levels of the shifted Weierstrass series. -/
theorem shiftedWeierstrass_univariate_tail_le (M : ℕ) (r : ℝ)
    (x : UnitAddCircle) :
    ‖∑' j : ℕ, (((2 : ℝ) ^ (-r * (M + 1 + j : ℕ)) : ℝ) : ℂ) *
      shiftedWeierstrassAtom (M + 1 + j) x‖ₑ ≤
      ((2 : ℝ≥0∞) ^ (-r)) ^ (M + 1) * (1 - (2 : ℝ≥0∞) ^ (-r))⁻¹ := by
  let q := (2 : ℝ≥0∞) ^ (-r)
  have h (j : ℕ) :
      ‖(((2 : ℝ) ^ (-r * (M + 1 + j : ℕ)) : ℝ) : ℂ) *
        shiftedWeierstrassAtom (M + 1 + j) x‖ₑ ≤ q ^ (M + 1) * q ^ j := by
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
      (norm_shiftedWeierstrassAtom_le _ _))).trans_eq ?_
    dsimp only [q]
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← pow_add,
      ← ENNReal.rpow_mul_natCast]
  refine eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum h).trans_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- At the two smoothness values used in the blended experiments, the
discarded tail after 48 univariate terms is uniformly below `2⁻⁷¹`. -/
theorem shiftedWeierstrass_univariate_tail48_le {r : ℝ} (hr : 3 / 2 ≤ r) (x : UnitAddCircle) :
    ‖∑' j : ℕ, (((2 : ℝ) ^ (-r * (49 + j : ℕ)) : ℝ) : ℂ) *
      shiftedWeierstrassAtom (49 + j) x‖ₑ ≤ (2 : ℝ≥0∞) ^ (-71 : ℝ) := by
  let q := (2 : ℝ≥0∞) ^ (-r)
  have hq : q ≤ (2 : ℝ≥0∞) ^ (-1 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hq2 : q ≤ 1 / 2 := by simpa [ENNReal.rpow_neg_one, one_div] using hq
  have hpower : q ^ (48 + 1) ≤ (2 : ℝ≥0∞) ^ (-72 : ℝ) := by
    dsimp only [q]
    rw [← ENNReal.rpow_mul_natCast]
    apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
    linarith
  have hgeom : (1 - q)⁻¹ ≤ 2 := by
    have hh : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      calc
        _ = ENNReal.ofReal (1 - (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_sub _ (by norm_num)]
          norm_num [ENNReal.ofReal_div_of_pos]
        _ = _ := by norm_num [ENNReal.ofReal_div_of_pos]
    have hl : 1 / 2 ≤ 1 - q := hh.symm.le.trans (tsub_le_tsub_left hq2 1)
    have hi := ENNReal.inv_le_inv.mpr hl
    simpa [one_div] using hi
  refine (shiftedWeierstrass_univariate_tail_le 48 r x).trans ?_
  calc
    _ ≤ (2 : ℝ≥0∞) ^ (-72 : ℝ) * 2 := mul_le_mul' hpower hgeom
    _ = _ := by
      nth_rw 2 [← ENNReal.rpow_one (2 : ℝ≥0∞)]
      rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
      norm_num

end

end SparseGridCertificate
