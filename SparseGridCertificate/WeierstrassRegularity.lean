import SparseGridCertificate.WeierstrassTest
import SparseGridCertificate.HaarAnalysisMixedFractionalHilbert

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar Classical Topology

namespace SparseGridCertificate

noncomputable section

private def positiveLevel {d : ℕ} (j : Fin d → ℕ) : Fin d → ℕ := fun i => j i + 1

private theorem positiveLevel_injective (d : ℕ) : Function.Injective (positiveLevel (d := d)) := by
  intro j k h
  funext i
  exact Nat.succ.inj (congrFun h i)

/-- The shifted Weierstrass test function, expanded over positive tensor levels. -/
def shiftedWeierstrassProduct (d : ℕ) (r : ℝ) : C(UnitAddTorus (Fin d), ℂ) :=
  ∑' j : Fin d → ℕ, shiftedWeierstrassTermContinuous r (positiveLevel j)


/-- The expanded shifted series is the product of the one-dimensional
sine-square series in the manuscript. -/
theorem shiftedWeierstrassProduct_apply {d : ℕ} {r : ℝ} (hr : 0 < r)
    (x : UnitAddTorus (Fin d)) :
    shiftedWeierstrassProduct d r x = ∏ i, ∑' n : ℕ,
      ((2 : ℝ) ^ (-r * (n + 1 : ℕ)) : ℝ) * shiftedWeierstrassAtom (n + 1) (x i) := by
  let B (i : Fin d) (n : ℕ) :=
    ((2 : ℝ) ^ (-r * (n + 1 : ℕ)) : ℝ) * shiftedWeierstrassAtom (n + 1) (x i)
  have hB (i : Fin d) : Summable (B i) := by
    let e (n : ℕ) : Fin 1 → ℕ := fun _ => n + 1
    have he : Function.Injective e := fun _ _ h => Nat.succ.inj (congrFun h 0)
    have hs : Summable (fun n => shiftedWeierstrassTermContinuous r (e n)) :=
      (summable_shiftedWeierstrassTermContinuous hr).comp_injective he
    let pt : UnitAddTorus (Fin 1) := fun _ => x i
    have H := ((ContinuousMap.evalCLM ℂ pt).hasSum hs.hasSum).summable
    have hfun (n : ℕ) : shiftedWeierstrassTermContinuous r (e n) pt = B i n := by
      change shiftedWeierstrassTerm r (e n) pt = _
      simp only [shiftedWeierstrassTerm, e, Fin.sum_univ_one, Fin.prod_univ_one, pt, B]
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, hfun] using H
  let box (M : ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range M)
  have hbox : Tendsto box atTop atTop := by
    refine tendsto_atTop.2 fun s => ?_
    let bound := s.sup (fun j => Finset.univ.sup j)
    filter_upwards [eventually_ge_atTop (bound + 1)] with M hM
    intro j hj
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
    have hi := (Finset.le_sup (f := j) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun j => Finset.univ.sup j) hj)
    exact hi.trans_lt (Nat.lt_of_succ_le hM)
  have hterm (j : Fin d → ℕ) :
      shiftedWeierstrassTermContinuous r (positiveLevel j) x = ∏ i, B i (j i) := by
    have he : (-r * (∑ i, (j i + 1) : ℕ) : ℝ) = ∑ i, -r * (j i + 1 : ℕ) := by
      push_cast
      rw [Finset.mul_sum]
    change shiftedWeierstrassTerm r (positiveLevel j) x = _
    simp only [shiftedWeierstrassTerm, positiveLevel, B, he, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), Complex.ofReal_prod,
      Finset.prod_mul_distrib]
  have hs : Summable (fun j : Fin d → ℕ => shiftedWeierstrassTermContinuous r (positiveLevel j)) :=
    (summable_shiftedWeierstrassTermContinuous hr).comp_injective (positiveLevel_injective d)
  have hsum : HasSum (fun j : Fin d → ℕ => shiftedWeierstrassTermContinuous r (positiveLevel j) x)
      (shiftedWeierstrassProduct d r x) :=
    (ContinuousMap.evalCLM ℂ x).hasSum hs.hasSum
  change Tendsto (fun s : Finset (Fin d → ℕ) => ∑ j ∈ s,
    shiftedWeierstrassTermContinuous r (positiveLevel j) x) atTop
    (𝓝 (shiftedWeierstrassProduct d r x)) at hsum
  have hl := hsum.comp hbox
  have hr' : Tendsto (fun M : ℕ => ∏ i, ∑ n ∈ Finset.range M, B i n)
      atTop (𝓝 (∏ i, ∑' n, B i n)) :=
    tendsto_finsetProd Finset.univ fun i _ =>
      ((hB i).hasSum : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, B i n) atTop (𝓝 (∑' n, B i n)))
        |>.comp tendsto_finset_range
  have he (M : ℕ) : (∑ j ∈ box M, shiftedWeierstrassTermContinuous r (positiveLevel j) x) =
      ∏ i, ∑ n ∈ Finset.range M, B i n := by
    simp_rw [hterm]
    exact (Finset.prod_univ_sum (fun _ : Fin d => Finset.range M) B).symm
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall he)) hr'

/-- The three possible nonzero Fourier coefficients of a shifted Weierstrass atom. -/
def shiftedWeierstrassAtomCoefficient (j : ℕ) (n : ℤ) : ℂ :=
  if n = 0 then 1 / 2 else if n.natAbs = 2 ^ j then -(1 / 4) else 0

private theorem integral_fourier_atom (j : ℕ) (n : ℤ) :
    (∫ x : UnitAddCircle, AddCircle.fourier (-n) x * shiftedWeierstrassAtom j x) = shiftedWeierstrassAtomCoefficient j n := by
  let F (k : ℤ) := fun x : UnitAddCircle => AddCircle.fourier k x
  have intF (k : ℤ) : (∫ x, F k x) = if k = 0 then 1 else 0 := by
    have H := congrFun (AddCircle.fourierCoeff_fourier (T := 1) k) 0
    rw [Pi.single_apply] at H
    rw [TorusHaar.volume_eq_haarAddCircle]
    by_cases h : k = 0
    · simp [F, h]
    · simpa [F, AddCircle.fourierCoeff, h, Ne.symm h] using H
  have hi (k : ℤ) : Integrable (F k) volume :=
    (AddCircle.fourier k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : UnitAddCircle) :
      AddCircle.fourier (-n) x * shiftedWeierstrassAtom j x =
        F (-n) x / 2 - (F (-n + 2 ^ j) x / 4 + F (-n - 2 ^ j) x / 4) := by
    unfold shiftedWeierstrassAtom F
    rw [AddCircle.fourier_add, sub_eq_add_neg (-n), AddCircle.fourier_add]
    ring
  simp_rw [he]
  have h_add := integral_add ((hi (-n + 2 ^ j)).div_const (4 : ℂ))
    ((hi (-n - 2 ^ j)).div_const (4 : ℂ))
  have hsub :
      (∫ x, F (-n) x / 2 - (F (-n + 2 ^ j) x / 4 + F (-n - 2 ^ j) x / 4)) =
        (∫ x, F (-n) x / 2) - ∫ x, (F (-n + 2 ^ j) x / 4 + F (-n - 2 ^ j) x / 4) := by
    simpa only [Pi.add_apply] using
      integral_sub ((hi (-n)).div_const (2 : ℂ))
        (((hi (-n + 2 ^ j)).div_const (4 : ℂ)).add ((hi (-n - 2 ^ j)).div_const (4 : ℂ)))
  rw [hsub, h_add]
  simp only [intF, integral_div, neg_eq_zero, shiftedWeierstrassAtomCoefficient]
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  have hpow : ((2 : ℤ) ^ j).natAbs = 2 ^ j := by simp
  by_cases hn : n = 0
  · subst n
    simp [hp.ne', neg_ne_zero.mpr hp.ne']
  · have hs : n.natAbs = 2 ^ j ↔ n = (2 : ℤ) ^ j ∨ n = -(2 ^ j) := by
      rw [← hpow, Int.natAbs_eq_natAbs_iff]
    simp only [ite_eq_right hn, hs]
    have hpos : -n + (2 : ℤ) ^ j = 0 ↔ n = (2 : ℤ) ^ j := by omega
    have hneg : -n - (2 : ℤ) ^ j = 0 ↔ n = -(2 : ℤ) ^ j := by omega
    simp only [hpos, hneg]
    split_ifs <;> first | omega | ring

theorem mFourierCoeff_shiftedWeierstrassTerm {d : ℕ} (j : Fin d → ℕ) (n : Fin d → ℤ) (r : ℝ) :
    mFourierCoeff (shiftedWeierstrassTerm r j) n =
      ((2 : ℝ) ^ (-r * (∑ i, j i : ℕ)) : ℝ) * ∏ i, shiftedWeierstrassAtomCoefficient (j i) (n i) := by
  have he (x : UnitAddTorus (Fin d)) :
      mFourier (-n) x • shiftedWeierstrassTerm r j x =
        ((2 : ℝ) ^ (-r * (∑ i, j i : ℕ)) : ℝ) *
          ∏ i, (AddCircle.fourier (-n i) (x i) * shiftedWeierstrassAtom (j i) (x i)) := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, smul_eq_mul, shiftedWeierstrassTerm,
      Finset.prod_mul_distrib]
    ring
  unfold mFourierCoeff
  simp_rw [he]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun i (x : UnitAddCircle) => AddCircle.fourier (-n i) x * shiftedWeierstrassAtom (j i) x)]
  simp_rw [integral_fourier_atom]

private theorem mFourierCoeff_shiftedWeierstrassTerm_positive {d : ℕ}
    (j : Fin d → ℕ) {n : Fin d → ℤ} (hn : ∀ i, 0 < n i) (r : ℝ) :
    mFourierCoeff (shiftedWeierstrassTerm r j) n =
      ((2 : ℝ) ^ (-r * (∑ i, j i : ℕ)) : ℝ) *
        ∏ i, if n i = 2 ^ j i then -(1 / 4 : ℂ) else 0 := by
  rw [mFourierCoeff_shiftedWeierstrassTerm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have habs : (n i).natAbs = 2 ^ j i ↔ n i = (2 : ℤ) ^ j i := by
    have hc : (↑((n i).natAbs) : ℤ) = n i := Int.natAbs_of_nonneg (hn i).le
    constructor
    · intro h
      rw [← hc, h]
      norm_cast
    · intro h
      rw [h]
      simp
  simp only [shiftedWeierstrassAtomCoefficient, ite_eq_right (hn i).ne', habs]

private def positiveDiagonal (d k : ℕ) : Fin (d + 1) → ℤ := fun _ => 2 ^ (k + 1)

private theorem positiveDiagonal_injective (d : ℕ) : Function.Injective (positiveDiagonal d) := by
  intro k l h
  have he := congrFun h 0
  exact Nat.succ.inj ((pow_right_injective₀ (by norm_num : (0 : ℤ) < 2) (by norm_num : (2 : ℤ) ≠ 1)) he)

private theorem coeff_shiftedWeierstrassProduct_diagonal (d k : ℕ) {r : ℝ} (hr : 0 < r) :
    mFourierCoeff (shiftedWeierstrassProduct (d + 1) r) (positiveDiagonal d k) =
      ((2 : ℝ) ^ (-r * ((d + 1) * (k + 1) : ℕ)) : ℝ) * (-(1 / 4 : ℂ)) ^ (d + 1) := by
  let n := positiveDiagonal d k
  let T : C(UnitAddTorus (Fin (d + 1)), ℂ) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1)))) := ContinuousMap.toLp _ volume ℂ
  let A := (Torus.coeffCLM 2 n).comp T
  have hA (f : C(UnitAddTorus (Fin (d + 1)), ℂ)) : A f = mFourierCoeff f n :=
    Torus.mFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp volume f) n
  let J : Fin (d + 1) → ℕ := fun _ => k
  have hs : Summable (fun j : Fin (d + 1) → ℕ => shiftedWeierstrassTermContinuous r (positiveLevel j)) :=
    (summable_shiftedWeierstrassTermContinuous hr).comp_injective (positiveLevel_injective (d + 1))
  change mFourierCoeff (shiftedWeierstrassProduct (d + 1) r) n = _
  rw [← hA, shiftedWeierstrassProduct, ContinuousLinearMap.map_tsum _ hs]
  simp_rw [hA]
  have hcoeff (j : Fin (d + 1) → ℕ) :
      mFourierCoeff (shiftedWeierstrassTermContinuous r (positiveLevel j)) n =
        ((2 : ℝ) ^ (-r * (∑ i, positiveLevel j i : ℕ)) : ℝ) *
          ∏ i, if n i = 2 ^ positiveLevel j i then -(1 / 4 : ℂ) else 0 :=
    mFourierCoeff_shiftedWeierstrassTerm_positive _ (fun _ => by unfold n positiveDiagonal; positivity) r
  simp_rw [hcoeff]
  rw [tsum_eq_single J]
  · simp [J, n, positiveLevel, positiveDiagonal, Finset.sum_const]
  · intro j hj
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ k := by
      by_contra! h
      exact hj (funext h)
    have hne : n i ≠ 2 ^ positiveLevel j i := by
      intro h
      exact hi (Nat.succ.inj ((pow_right_injective₀ (by norm_num : (0 : ℤ) < 2) (by norm_num : (2 : ℤ) ≠ 1)) h.symm))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hne), mul_zero]

/-- Every positive-dimensional shifted Weierstrass product is outside the
mixed (L^2) Sobolev space at its own smoothness parameter. -/
theorem mixedSobolevNorm_shiftedWeierstrassProduct_at_endpoint (d : ℕ) {r : ℝ} (hr : 0 < r) :
    mixedSobolevNorm 2 r (shiftedWeierstrassProduct (d + 1) r) = ∞ := by
  let f := shiftedWeierstrassProduct (d + 1) r
  let F := f.toLp 2 volume ℂ
  have hF : F =ᵐ[volume] f := f.coeFn_toAEEqFun _
  rw [← mixedSobolevNorm_congr_ae hF]
  apply top_unique
  refine le_trans ?_ (mixedFractionalHilbertNorm_le_mixedSobolevNorm hr.le F)
  unfold mixedFractionalHilbertNorm
  let a (n : Fin (d + 1) → ℤ) :=
    ENNReal.ofReal (mixedFractionalPowerWeight r n * ‖mFourierCoeff F n‖ ^ 2)
  change ∞ ≤ (∑' n, a n) ^ (2⁻¹ : ℝ)
  have hA (k : ℕ) : a (positiveDiagonal d k) = ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * (d + 1))) := by
    unfold a
    rw [Torus.mFourierCoeff_congr_ae hF, coeff_shiftedWeierstrassProduct_diagonal d k hr]
    apply congrArg ENNReal.ofReal
    have hw : mixedFractionalPowerWeight r (positiveDiagonal d k) =
        (2 : ℝ) ^ (2 * r * ((d + 1) * (k + 1) : ℕ)) := by
      have hn : (↑((2 : ℤ) ^ (k + 1)).natAbs : ℝ) = (2 : ℝ) ^ (k + 1) := by
        simp [Int.natAbs_pow]
      have hmax : max 1 (((2 : ℤ) ^ (k + 1)).natAbs) = ((2 : ℤ) ^ (k + 1)).natAbs := by
        simp only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl]
        exact max_eq_right (one_le_pow₀ (by decide))
      simp only [mixedFractionalPowerWeight, positiveDiagonal, hmax, hn, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow, norm_neg,
      show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, mul_pow, ← pow_mul, ← mul_assoc]
    have hpow : ((2 : ℝ) ^ (-r * ((d + 1) * (k + 1) : ℕ))) ^ 2 =
        (2 : ℝ) ^ ((-r * ((d + 1) * (k + 1) : ℕ)) * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    rw [hpow, ← Real.rpow_add (by norm_num)]
    have he : 2 * r * ((d + 1) * (k + 1) : ℕ) + (-r * ((d + 1) * (k + 1) : ℕ)) * 2 = 0 := by ring
    rw [he, Real.rpow_zero, one_mul, Nat.mul_comm]
  have hsum : (∑' n, a n) = ∞ := by
    apply top_unique
    calc
      ∞ = ∑' k : ℕ, a (positiveDiagonal d k) := by
        simp_rw [hA]
        exact (ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)).symm
      _ ≤ _ := tsum_comp_le_tsum_of_injective (positiveDiagonal_injective d) a
  rw [hsum, ENNReal.top_rpow_of_pos (by norm_num)]

end

end SparseGridCertificate
