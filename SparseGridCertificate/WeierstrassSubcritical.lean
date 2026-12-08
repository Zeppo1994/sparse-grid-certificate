import SparseGridCertificate.WeierstrassRegularity

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

noncomputable section

private def spectralWeight {d : ℕ} (s : ℝ) (n : Fin d → ℤ) : ℝ :=
  ∏ i, ((max 1 (n i).natAbs : ℕ) : ℝ) ^ s

private theorem spectralWeight_nonneg {d : ℕ} (s : ℝ) (n : Fin d → ℤ) : 0 ≤ spectralWeight s n :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _

private theorem square_spectralWeight {d : ℕ} (s : ℝ) (n : Fin d → ℤ) :
    spectralWeight s n ^ 2 = mixedFractionalPowerWeight s n := by
  unfold spectralWeight mixedFractionalPowerWeight
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [mul_comm]

private theorem weighted_coeff_term_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (r : ℝ)
    (j : Fin d → ℕ) :
    (∑' n : Fin d → ℤ, ENNReal.ofReal
      (spectralWeight s n * ‖mFourierCoeff (shiftedWeierstrassTerm r j) n‖)) ≤
      (3 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ ((s - r) * (∑ i, j i : ℕ)) := by
  let S (i : Fin d) : Finset ℤ := {0, 2 ^ j i, -(2 ^ j i)}
  have hz (n : Fin d → ℤ) (hn : n ∉ Fintype.piFinset S) :
      ENNReal.ofReal (spectralWeight s n * ‖mFourierCoeff (shiftedWeierstrassTerm r j) n‖) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hn)
    have hzero : shiftedWeierstrassAtomCoefficient (j i) (n i) = 0 := by
      unfold shiftedWeierstrassAtomCoefficient
      split_ifs with h₁ h₂
      · exact (hi (by simp [S, h₁])).elim
      · rw [← show ((2 : ℤ) ^ j i).natAbs = 2 ^ j i by simp, Int.natAbs_eq_natAbs_iff] at h₂
        exact (hi (by rcases h₂ with h | h <;> simp [S, h])).elim
      · rfl
    have hprod : (∏ k, shiftedWeierstrassAtomCoefficient (j k) (n k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [mFourierCoeff_shiftedWeierstrassTerm, hprod]
  rw [tsum_eq_sum (s := Fintype.piFinset S) hz]
  have hbound (n : Fin d → ℤ) (hn : n ∈ Fintype.piFinset S) :
      spectralWeight s n * ‖mFourierCoeff (shiftedWeierstrassTerm r j) n‖ ≤
        (2 : ℝ) ^ ((s - r) * (∑ i, j i : ℕ)) := by
    have hweight : spectralWeight s n ≤ (2 : ℝ) ^ (s * (∑ i, j i : ℕ)) := by
      have he : (s * (∑ i, j i : ℕ) : ℝ) = ∑ i, s * (j i : ℝ) := by push_cast; rw [Finset.mul_sum]
      rw [he, Real.rpow_sum_of_pos (by norm_num)]
      apply Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _)
      intro i _
      have h := Fintype.mem_piFinset.mp hn i
      have hni : (n i).natAbs ≤ 2 ^ j i := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h <;> simp [h, Int.natAbs_pow]
      have hNat : max 1 (n i).natAbs ≤ 2 ^ j i :=
        max_le (one_le_pow₀ (by decide)) hni
      rw [mul_comm s, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNat) hs
    have hcoeff : ‖mFourierCoeff (shiftedWeierstrassTerm r j) n‖ ≤
        (2 : ℝ) ^ (-r * (∑ i, j i : ℕ)) := by
      rw [mFourierCoeff_shiftedWeierstrassTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_prod]
      apply mul_le_of_le_one_right (by positivity)
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro i _
      unfold shiftedWeierstrassAtomCoefficient
      split_ifs <;> norm_num
    refine (mul_le_mul hweight hcoeff (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hcard : (Fintype.piFinset S).card ≤ 3 ^ d := by
    rw [Fintype.card_piFinset]
    have hi (i : Fin d) : (S i).card ≤ 3 := by
      unfold S
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans_eq (by simp)) 1)
    simpa using Finset.prod_le_prod fun i (_ : i ∈ Finset.univ) => hi i
  calc
    _ ≤ ∑ _n ∈ Fintype.piFinset S, (2 : ℝ≥0∞) ^ ((s - r) * (∑ i, j i : ℕ)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_rpow_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hbound n hn)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast hcard) _

private theorem mixedSobolevNorm_lt_top_of_weighted_fourier_series {ι : Type*} {d : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (v : ι → C(UnitAddTorus (Fin d), ℂ)) (hV : Summable v)
    (hcoeff : (∑' j, ∑' n : Fin d → ℤ, ENNReal.ofReal
      (spectralWeight s n * ‖mFourierCoeff (v j) n‖)) < ∞) :
    mixedSobolevNorm 2 s (∑' j, v j : C(UnitAddTorus (Fin d), ℂ)) < ∞ := by
  let W := ∑' j, v j
  let F := W.toLp 2 volume ℂ
  have hF : F =ᵐ[volume] W := W.coeFn_toAEEqFun _
  rw [← mixedSobolevNorm_congr_ae hF]
  refine (mixedSobolevNorm_two_le_mixedFractionalHilbertNorm hs F).trans_lt ?_
  apply ENNReal.mul_lt_top (by finiteness)
  let a (n : Fin d → ℤ) := ENNReal.ofReal (spectralWeight s n * ‖mFourierCoeff F n‖)
  let b (j : ι) (n : Fin d → ℤ) :=
    ENNReal.ofReal (spectralWeight s n * ‖mFourierCoeff (v j) n‖)
  have ha (n : Fin d → ℤ) : a n ≤ ∑' j, b j n := by
    let T : C(UnitAddTorus (Fin d), ℂ) →L[ℂ]
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := ContinuousMap.toLp _ volume ℂ
    let A := (Torus.coeffCLM 2 n).comp T
    have hA (f : C(UnitAddTorus (Fin d), ℂ)) : A f = mFourierCoeff f n :=
      Torus.mFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp volume f) n
    have hAF : mFourierCoeff F n = ∑' j, A (v j) := by
      change A W = _
      change A (∑' j, v j) = _
      exact ContinuousLinearMap.map_tsum _ hV
    have hsum : ‖mFourierCoeff F n‖ₑ ≤ ∑' j, ‖A (v j)‖ₑ :=
      hAF ▸ eNorm_tsum_le_tsum_eNorm
    simpa only [a, b, ENNReal.ofReal_mul (spectralWeight_nonneg s n), ofReal_norm,
      ENNReal.tsum_mul_left, hA] using mul_le_mul_right hsum (ENNReal.ofReal (spectralWeight s n))
  have hsa : (∑' n, a n) < ∞ := by
    refine (tsum_le_tsum ha).trans_lt ?_
    rw [tsum_comm]
    exact hcoeff
  have he (n : Fin d → ℤ) :
      ENNReal.ofReal (mixedFractionalPowerWeight s n * ‖mFourierCoeff F n‖ ^ 2) = a n ^ (2 : ℝ) := by
    dsimp only [a]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg (spectralWeight_nonneg s n) (norm_nonneg _)),
      mul_pow, square_spectralWeight]
  unfold mixedFractionalHilbertNorm
  simp_rw [he]
  have h := ENNReal.rpow_tsum_rpow_le a (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
  simp only [one_div, inv_one, ENNReal.rpow_one] at h
  exact h.trans_lt hsa

/-- The shifted Weierstrass product belongs to each nonnegative mixed
(L^2) Sobolev space below its endpoint. -/
theorem mixedSobolevNorm_shiftedWeierstrassProduct_lt_top {d : ℕ} {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) :
    mixedSobolevNorm 2 s (shiftedWeierstrassProduct d r) < ∞ := by
  have hr : 0 < r := hs.trans_lt hsr
  unfold shiftedWeierstrassProduct
  let jplus (j : Fin d → ℕ) := fun i => j i + 1
  let v (j : Fin d → ℕ) := shiftedWeierstrassTermContinuous r (jplus j)
  let b (j : Fin d → ℕ) (n : Fin d → ℤ) :=
    ENNReal.ofReal (spectralWeight s n * ‖mFourierCoeff (v j) n‖)
  have hV : Summable v := (summable_shiftedWeierstrassTermContinuous hr).comp_injective
    (fun j k h => funext (fun i => Nat.succ.inj (congrFun h i)))
  apply mixedSobolevNorm_lt_top_of_weighted_fourier_series hs v hV
  change (∑' j, ∑' n, b j n) < ∞
  let q := (2 : ℝ≥0∞) ^ (s - r)
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hsr)
  have hb (j : Fin d → ℕ) : (∑' n, b j n) ≤ (3 : ℝ≥0∞) ^ d * q ^ (∑ i, j i) := by
    refine (weighted_coeff_term_le hs r (jplus j)).trans ?_
    simp only [q, ← ENNReal.rpow_mul_natCast]
    apply mul_le_mul_right
    apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    have hsum : (∑ i, j i) ≤ ∑ i, jplus j i :=
      Finset.sum_le_sum fun _ _ => Nat.le_succ _
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hsum) (sub_nonpos.mpr hsr.le)
  have hq' := ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne'
  have hg : (∑' j : Fin d → ℕ, q ^ (∑ i, j i)) ≤ ((1 - q)⁻¹) ^ d := by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    refine (Rd.tsum_prod_le_prod_tsum (fun _ n => q ^ n)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.tsum_geometric]
  refine (tsum_le_tsum hb).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (by finiteness) (hg.trans_lt (ENNReal.pow_lt_top hq'.lt_top))


private def weierstrassMode (j : ℕ) : Fin 1 → ℤ := fun _ => 2 ^ j

private def weierstrassModes (j : ℕ) : Finset (Fin 1 → ℤ) := {weierstrassMode j, -weierstrassMode j}

private def weierstrassCosineTerm (r : ℝ) (j : ℕ) : C(UnitAddTorus (Fin 1), ℂ) :=
  synthesizeFourier (weierstrassModes j) (fun _ => (((2 : ℝ) ^ (-r * j) : ℝ) : ℂ) / 2)

/-- The ordinary Weierstrass series on the circle, in its cosine Fourier form. -/
def weierstrassCosine (r : ℝ) : C(UnitAddTorus (Fin 1), ℂ) := ∑' j, weierstrassCosineTerm r j

private theorem weierstrassMode_ne_neg (j : ℕ) : weierstrassMode j ≠ -weierstrassMode j := by
  intro h
  have H := congrFun h 0
  change (2 : ℤ) ^ j = -((2 : ℤ) ^ j) at H
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  omega

private theorem norm_weierstrassCosineTerm_le (r : ℝ) (j : ℕ) :
    ‖weierstrassCosineTerm r j‖ ≤ (2 : ℝ) ^ (-r * j) := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  unfold weierstrassCosineTerm
  rw [synthesizeFourier_apply, Finset.sum_coe_sort (weierstrassModes j)
    (fun n : Fin 1 → ℤ => (((2 : ℝ) ^ (-r * j) : ℝ) : ℂ) / 2 * mFourier n x)]
  have hm : weierstrassMode j ∉ ({-weierstrassMode j} : Finset (Fin 1 → ℤ)) :=
    fun h => weierstrassMode_ne_neg j (Finset.mem_singleton.mp h)
  rw [weierstrassModes, Finset.sum_insert hm, Finset.sum_singleton]
  refine (norm_add_le _ _).trans ?_
  have hp : 0 ≤ (2 : ℝ) ^ (-r * j) := by positivity
  simp only [norm_mul, norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hp]
  have he (n : Fin 1 → ℤ) : ‖mFourier n x‖ = 1 := by simp [mFourier]
  simp only [he, mul_one]
  linarith

/-- The ordinary Weierstrass cosine series has Sobolev regularity (s<r). -/
theorem mixedSobolevNorm_weierstrassCosine_lt_top {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    mixedSobolevNorm 2 s (weierstrassCosine r) < ∞ := by
  let q := (2 : ℝ≥0∞) ^ (-r)
  have hr : 0 < r := hs.trans_lt hsr
  have hq : q < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hr)
  have hv : Summable (weierstrassCosineTerm r) := by
    apply Summable.of_eNorm
    have H (j : ℕ) : ‖weierstrassCosineTerm r j‖ₑ ≤ q ^ j := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (norm_weierstrassCosineTerm_le r j)).trans_eq ?_
      dsimp only [q]
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul_natCast]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum H)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne'
  apply mixedSobolevNorm_lt_top_of_weighted_fourier_series hs _ hv
  let q' := (2 : ℝ≥0∞) ^ (s - r)
  have hq' : q' < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hsr)
  have hterm (j : ℕ) : (∑' n : Fin 1 → ℤ, ENNReal.ofReal
      (spectralWeight s n * ‖mFourierCoeff (weierstrassCosineTerm r j) n‖)) ≤ 2 * q' ^ j := by
    have hc (n : Fin 1 → ℤ) : mFourierCoeff (weierstrassCosineTerm r j) n =
        if n ∈ weierstrassModes j then (((2 : ℝ) ^ (-r * j) : ℝ) : ℂ) / 2 else 0 := by
      rw [weierstrassCosineTerm, mFourierCoeff_synthesizeFourier]
      split_ifs <;> rfl
    rw [tsum_eq_sum (s := weierstrassModes j)]
    · have hbound (n : Fin 1 → ℤ) (hn : n ∈ weierstrassModes j) :
          ENNReal.ofReal (spectralWeight s n * ‖mFourierCoeff (weierstrassCosineTerm r j) n‖) ≤
            q' ^ j := by
        have hNat : (n 0).natAbs = 2 ^ j := by
          simp only [weierstrassModes, Finset.mem_insert, Finset.mem_singleton] at hn
          rcases hn with h | h <;> simp [h, weierstrassMode, Int.natAbs_pow]
        have hweight : spectralWeight s n = (2 : ℝ) ^ (s * j) := by
          simp only [spectralWeight, Fin.prod_univ_one, hNat, max_eq_right (show 1 ≤ (2 : ℕ) ^ j by exact one_le_pow₀ (by decide))]
          push_cast
          rw [mul_comm s, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hc, ite_eq_left hn, norm_div, Complex.norm_real, Complex.norm_ofNat,
          Real.norm_of_nonneg (by positivity), hweight]
        have h : (2 : ℝ) ^ (s * j) * ((2 : ℝ) ^ (-r * j) / 2) ≤ (2 : ℝ) ^ ((s - r) * j) := by
          rw [← mul_div_assoc, ← Real.rpow_add (by norm_num)]
          have he : s * (j : ℝ) + -r * (j : ℝ) = (s - r) * (j : ℝ) := by ring
          rw [he]
          exact div_le_self (by positivity) (by norm_num)
        refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
        dsimp only [q']
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul_natCast]
      refine (Finset.sum_le_sum hbound).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (weierstrassModes j).card = 2 := by
        simp [weierstrassModes, weierstrassMode_ne_neg j]
      simp [hcard]
    · intro n hn
      simp only [hc, ite_eq_right hn, norm_zero, mul_zero, ENNReal.ofReal_zero]
  refine (tsum_le_tsum hterm).trans_lt ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq').ne').lt_top

end

end SparseGridCertificate
