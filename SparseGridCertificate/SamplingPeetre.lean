import SparseGridCertificate.SamplingDistances
import SparseGridCertificate.SamplingWeights
import SparseGridCertificate.PeriodicPeetreDifference

open scoped ENNReal

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private def linePoint (u : ℝ) : Line := WithLp.toLp 2 fun _ => u

private noncomputable def pointRep (x : UnitAddCircle) : ℝ := AddCircle.equivIco (1 : ℝ) 0 x

private theorem linePoint_add (u v : ℝ) : linePoint (u + v) = linePoint u + linePoint v := rfl
private theorem linePoint_sub (u v : ℝ) : linePoint (u - v) = linePoint u - linePoint v := rfl

private theorem quotientProj_linePoint_rep (x : UnitAddCircle) :
    Torus.quotientProj (linePoint (pointRep x)) = fun _ => x := by
  funext i
  exact AddCircle.coe_equivIco

private theorem norm_linePoint (u : ℝ) : ‖linePoint u‖ = |u| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [linePoint, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private theorem leftEndpoints_dist_le (j : ℕ) (x : UnitAddTorus (Fin 1)) :
    let t := linePoint (pointRep (x 0))
    let l := linePoint (pointRep (dyadicLeftEndpoint j (x 0)))
    let h := linePoint (pointRep (dyadicLeftEndpoint (j + 1) (x 0))) - l
    ‖t - l‖ ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ‖h‖ ≤ ((2 : ℝ) ^ (j + 1))⁻¹ := by
  dsimp only
  rw [← linePoint_sub, ← linePoint_sub, norm_linePoint, norm_linePoint]
  obtain ⟨hl, hh⟩ := dyadicLeftEndpoint_rep_bounds j (x 0)
  change 0 ≤ pointRep (x 0) - pointRep (dyadicLeftEndpoint j (x 0)) at hl
  rw [abs_of_nonneg hl]
  refine ⟨hh.le, ?_⟩
  rcases dyadicLeftEndpoint_rep_step j (x 0) with hzero | hstep
  · rw [show pointRep (dyadicLeftEndpoint (j + 1) (x 0)) -
          pointRep (dyadicLeftEndpoint j (x 0)) = 0 from hzero, abs_zero]
    positivity
  · rw [show pointRep (dyadicLeftEndpoint (j + 1) (x 0)) -
          pointRep (dyadicLeftEndpoint j (x 0)) = ((2 : ℝ) ^ (j + 1))⁻¹ from hstep,
        abs_of_nonneg (by positivity)]

/-- The actual sampling difference gains the ratio of the bandwidth to the
mesh size whenever the bandwidth level is at most the sampling level. -/
theorem samplingPiece_polynomial_le_peetre_fine (j k M : ℕ) (hk : k ≤ j + 1)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (S : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ)
    (hS : ∀ m ∈ S, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (k + 1)) (x : UnitAddTorus (Fin 1)) :
    let f (z : UnitAddTorus (Fin 1)) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m z
    let g (t : Line) := f (Torus.quotientProj t)
    let t := linePoint (pointRep (x 0))
    ‖samplingPiece (j + 1) f x‖ₑ ≤
      ((2 : ℝ≥0∞) ^ (M + 1) * Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (M + 1) *
        Rd.peetreIntegral Line M * 3) *
        ((2 : ℝ≥0∞) ^ (j + 1 - k))⁻¹ * periodicPeetre k a g t := by
  let f (z : UnitAddTorus (Fin 1)) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m z
  let g (t : Line) := f (Torus.quotientProj t)
  let t := linePoint (pointRep (x 0))
  let l := linePoint (pointRep (dyadicLeftEndpoint j (x 0)))
  let v := linePoint (pointRep (dyadicLeftEndpoint (j + 1) (x 0)))
  let h := v - l
  let B := (2 : ℝ≥0∞) ^ (M + 1) * Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (M + 1) *
    Rd.peetreIntegral Line M
  have hd : ‖t - l‖ ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ‖h‖ ≤ ((2 : ℝ) ^ (j + 1))⁻¹ :=
    leftEndpoints_dist_le j x
  have hs : samplingPiece (j + 1) f x = g (l + h) - g l := by
    change f (fun _ => dyadicLeftEndpoint (j + 1) (x 0)) -
      f (fun _ => dyadicLeftEndpoint j (x 0)) = _
    have hv : l + h = v := by dsimp [h]; abel
    simp only [hv, g, l, v, quotientProj_linePoint_rep]
  have hscale : ‖((2 : ℝ) ^ k) • h‖ₑ ≤ ((2 : ℝ≥0∞) ^ (j + 1 - k))⁻¹ := by
    rw [Rd.enorm_two_pow_smul]
    have hn : ‖h‖ₑ ≤ ((2 : ℝ≥0∞) ^ (j + 1))⁻¹ := by
      have hh := ENNReal.ofReal_le_ofReal hd.2
      simpa only [ofReal_norm, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 : ℝ) ^ (j + 1)),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] using hh
    refine (mul_le_mul_right hn _).trans_eq ?_
    have he : j + 1 = k + (j + 1 - k) := by omega
    rw [he, pow_add, ENNReal.mul_inv
      (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul, Nat.add_sub_cancel_left]
  have hsmall : ‖((2 : ℝ) ^ k) • h‖ₑ ≤ 1 :=
    hscale.trans (ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num)))
  have ht : (1 + (2 : ℝ≥0∞) ^ k * ‖t - l‖ₑ) ≤ 3 := by
    have hl : ‖t - l‖ₑ ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ := by
      have hh := ENNReal.ofReal_le_ofReal hd.1
      simpa only [ofReal_norm, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 : ℝ) ^ j),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] using hh
    have hk' : (2 : ℝ≥0∞) ^ k ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) hk
    have he : (2 : ℝ≥0∞) ^ (j + 1) * ((2 : ℝ≥0∞) ^ j)⁻¹ = 2 := by
      rw [pow_succ, mul_comm _ 2, mul_assoc,
        ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]
    calc
      _ ≤ 1 + (2 : ℝ≥0∞) ^ (j + 1) * ((2 : ℝ≥0∞) ^ j)⁻¹ :=
        add_le_add_right (mul_le_mul' hk' hl) _
      _ = _ := by rw [he]; norm_num
  have hpow : ((1 + (2 : ℝ≥0∞) ^ k * ‖t - l‖ₑ) ^ a) ≤ 3 := by
    have hp := ENNReal.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (1 + (2 : ℝ≥0∞) ^ k * ‖t - l‖ₑ) from le_self_add) ha₁
    exact (show (1 + (2 : ℝ≥0∞) ^ k * ‖t - l‖ₑ) ^ a ≤ _ by
      simpa only [ENNReal.rpow_one] using hp).trans ht
  change ‖samplingPiece (j + 1) f x‖ₑ ≤ B * 3 * _ * periodicPeetre k a g t
  rw [hs]
  calc
    _ ≤ B * ‖((2 : ℝ) ^ k) • h‖ₑ *
        (periodicPeetre k a g t * ((1 + 2 ^ k * ‖t - l‖ₑ : ℝ≥0∞) ^ a)) :=
      periodicPolynomial_diff_le_peetre k M ha ha₁ S c hS t l h hsmall
    _ ≤ B * (((2 : ℝ≥0∞) ^ (j + 1 - k))⁻¹) * (periodicPeetre k a g t * 3) :=
      mul_le_mul' (mul_le_mul_right hscale _) (mul_le_mul_right hpow _)
    _ = _ := by ring

/-- A sampling endpoint at a coarser scale costs the corresponding power
of the ratio of the bandwidth to the reciprocal mesh size. -/
theorem leftEndpointInterpolant_le_peetre_coarse (j k : ℕ) (hjk : j ≤ k)
    {a : ℝ} (ha : 0 ≤ a) (f : UnitAddTorus (Fin 1) → ℂ) (x : UnitAddTorus (Fin 1)) :
    let g (t : Line) := f (Torus.quotientProj t)
    let t := linePoint (pointRep (x 0))
    ‖leftEndpointInterpolant j f x‖ₑ ≤
      ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ (k - j)) ^ a * periodicPeetre k a g t := by
  let g (t : Line) := f (Torus.quotientProj t)
  let t := linePoint (pointRep (x 0))
  let l := linePoint (pointRep (dyadicLeftEndpoint j (x 0)))
  have he : leftEndpointInterpolant j f x = g l := by
    change f (fun _ => dyadicLeftEndpoint j (x 0)) = _
    dsimp only [g, l]
    rw [quotientProj_linePoint_rep]
  have hl : ‖t - l‖ₑ ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ := by
    have hh := ENNReal.ofReal_le_ofReal (leftEndpoints_dist_le j x).1
    simpa only [ofReal_norm, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 : ℝ) ^ j),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] using hh
  have hscale : (2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ j)⁻¹ = 2 ^ (k - j) := by
    have he : (2 : ℝ≥0∞) ^ k = 2 ^ (k - j) * 2 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [he, mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]
  have hw : (1 + (2 : ℝ≥0∞) ^ k * ‖t - l‖ₑ) ≤ 2 * 2 ^ (k - j) := by
    have hu : (1 : ℝ≥0∞) ≤ 2 ^ (k - j) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 1 + (2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ j)⁻¹ :=
        add_le_add_right (mul_le_mul_right hl _) _
      _ = 1 + (2 : ℝ≥0∞) ^ (k - j) := by rw [hscale]
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add_left hu _
  change ‖leftEndpointInterpolant j f x‖ₑ ≤ _ * _ * periodicPeetre k a g t
  rw [he]
  refine (eNorm_le_periodicPeetre_mul k a ha g t l).trans ?_
  have h := ENNReal.rpow_le_rpow hw ha
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha] at h
  rw [mul_comm _ (periodicPeetre k a g t)]
  exact mul_le_mul_right h _

/-- At coarse scales both endpoint evaluations in the actual sampling
difference are bounded by the same Peetre supremum. -/
theorem samplingPiece_le_peetre_coarse (j k : ℕ) (hjk : j + 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) (f : UnitAddTorus (Fin 1) → ℂ) (x : UnitAddTorus (Fin 1)) :
    let g (t : Line) := f (Torus.quotientProj t)
    let t := linePoint (pointRep (x 0))
    ‖samplingPiece (j + 1) f x‖ₑ ≤
      (2 * ((2 : ℝ≥0∞) ^ a)) * ((2 : ℝ≥0∞) ^ (k - j)) ^ a * periodicPeetre k a g t := by
  let b := ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ (k - j)) ^ a
  let P := periodicPeetre k a (fun t => f (Torus.quotientProj t)) (linePoint (pointRep (x 0)))
  have hl : ‖leftEndpointInterpolant (j + 1) f x‖ₑ ≤ b * P := by
    have h := leftEndpointInterpolant_le_peetre_coarse (j + 1) k hjk ha f x
    exact h.trans (by
      change ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ (k - (j + 1))) ^ a * P ≤ b * P
      exact mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow
        (pow_le_pow_right₀ (by norm_num) (by omega)) ha) _) _)
  have hc : ‖leftEndpointInterpolant j f x‖ₑ ≤ b * P :=
    leftEndpointInterpolant_le_peetre_coarse j k (by omega) ha f x
  change ‖leftEndpointInterpolant (j + 1) f x - leftEndpointInterpolant j f x‖ₑ ≤ _
  refine eNorm_sub_le.trans ((add_le_add hl hc).trans_eq ?_)
  dsimp [b, P]
  ring

/-- The uniform constant in the univariate sampling comparison. -/
noncomputable def samplingBandConstant (M : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (M + 1) * Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (M + 1) *
    Rd.peetreIntegral Line M * 3) + 8

theorem samplingBandConstant_ne_top {M : ℕ} (hM : 1 < M) :
    samplingBandConstant M ≠ ∞ := by
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) (by norm_num),
    by norm_num⟩
  · exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  · exact Rd.schwartzDecayConst_ne_top _ _ _
  · apply Rd.peetreIntegral_ne_top
    simpa [Line, finrank_euclideanSpace] using hM

/-- All univariate levels obey the same comparison with the Peetre
supremum, with the growth and decay factors separated by the bandwidth. -/
theorem samplingPiece_polynomial_le_samplingBandFactor (j k M : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (S : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ)
    (hS : ∀ m ∈ S, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (k + 1)) (x : UnitAddTorus (Fin 1)) :
    let f (z : UnitAddTorus (Fin 1)) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m z
    let g (t : Line) := f (Torus.quotientProj t)
    let t := linePoint (pointRep (x 0))
    ‖samplingPiece j f x‖ₑ ≤
      samplingBandConstant M * samplingBandFactor a j k * periodicPeetre k a g t := by
  let f (z : UnitAddTorus (Fin 1)) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m z
  let P := periodicPeetre k a (fun t => f (Torus.quotientProj t)) (linePoint (pointRep (x 0)))
  let C := samplingBandConstant M
  have ha2 : (2 : ℝ≥0∞) ^ a ≤ 2 := by
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) ha₁
  have hC : (8 : ℝ≥0∞) ≤ C := le_add_self
  have hcast (n : ℕ) : ((2 : ℝ≥0∞) ^ n) ^ a = ENNReal.dyadicWeight a n :=
    (ENNReal.rpow_natCast_mul _ n a).symm
  change ‖samplingPiece j f x‖ₑ ≤ C * samplingBandFactor a j k * P
  cases j with
  | zero =>
    have h := leftEndpointInterpolant_le_peetre_coarse 0 k (Nat.zero_le _) ha f x
    have hzero : samplingBandFactor a 0 k = ENNReal.dyadicWeight a k := by
      cases k with
      | zero => simp [samplingBandFactor, Rd.almostDiagCoeff]
      | succ k => simpa only [Nat.sub_zero] using
          (samplingBandFactor_of_lt (a := a) (Nat.zero_lt_succ k))
    rw [hzero]
    change ‖leftEndpointInterpolant 0 f x‖ₑ ≤ _
    exact h.trans (by
      simp only [Nat.sub_zero, hcast]
      exact mul_le_mul_left (mul_le_mul_left (ha2.trans ((by norm_num : (2 : ℝ≥0∞) ≤ 8).trans hC)) _) _)
  | succ j =>
    by_cases hk : k ≤ j + 1
    · have h := samplingPiece_polynomial_le_peetre_fine j k M hk ha ha₁ S c hS x
      rw [samplingBandFactor_of_le hk, ENNReal.dyadicWeight_neg]
      have hp (n : ℕ) : ENNReal.dyadicWeight 1 n = (2 : ℝ≥0∞) ^ n := by
        rw [ENNReal.dyadicWeight, mul_one, ENNReal.rpow_natCast]
      rw [hp]
      exact h.trans (mul_le_mul_left (mul_le_mul_left le_self_add _) _)
    · have hk' : j + 1 < k := lt_of_not_ge hk
      have h := samplingPiece_le_peetre_coarse j k hk'.le ha f x
      rw [samplingBandFactor_of_lt hk']
      have hsub : k - j = k - (j + 1) + 1 := by omega
      change ‖samplingPiece (j + 1) f x‖ₑ ≤ _
      refine h.trans ?_
      change 2 * (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ (k - j)) ^ a * P ≤ _
      rw [hcast, hsub, ENNReal.dyadicWeight_succ, ← mul_assoc]
      have h8 : 2 * (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞) ^ a ≤ 8 := by
        exact (mul_le_mul' (mul_le_mul_right ha2 2) ha2).trans_eq (by norm_num)
      exact mul_le_mul_left (mul_le_mul_left (h8.trans hC) _) _

end SparseGridCertificate
