import SparseGridCertificate.PeriodicPeetreAnyExponent
import TauCeti.Analysis.Fourier.Monomial

open MeasureTheory Metric
open scoped ENNReal

namespace SparseGridCertificate

variable {ι : Type*} [Fintype ι]

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-- A ball on which the function has a lower bound supplies a lower
bound at a nearby center for the centered Hardy–Littlewood maximal function. -/
theorem local_power_le_maximalFunction {x y : V ι} {ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) (hsub : ball y ρ ⊆ ball x R) (g : V ι → ℝ≥0∞) (L : ℝ≥0∞)
    (hL : ∀ z ∈ ball y ρ, L ≤ g z) :
    L ≤ ((ENNReal.ofReal R) / (ENNReal.ofReal ρ)) ^ Fintype.card ι * Rd.maximalFunction g x := by
  let v := volume (ball (0 : V ι) ρ)
  have hvzero : v ≠ 0 := Rd.volume_ball_ne_zero hρ
  have hvtop : v ≠ ∞ := Rd.volume_ball_ne_top ρ
  have hvol : volume (ball (0 : V ι) R) = v * (ENNReal.ofReal R / ENNReal.ofReal ρ) ^ Fintype.card ι := by
    unfold v
    rw [Measure.addHaar_ball_of_pos volume (0 : V ι) hR,
      Measure.addHaar_ball_of_pos volume (0 : V ι) hρ, finrank_euclideanSpace,
      ENNReal.ofReal_pow hρ.le, ENNReal.ofReal_pow hR.le, div_eq_mul_inv,
      mul_pow, ← ENNReal.inv_pow]
    have hn : (ENNReal.ofReal ρ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hρ).ne'
    have ht : (ENNReal.ofReal ρ) ^ Fintype.card ι ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc
      _ = ((ENNReal.ofReal ρ) ^ Fintype.card ι * ((ENNReal.ofReal ρ) ^ Fintype.card ι)⁻¹) *
          ((ENNReal.ofReal R) ^ Fintype.card ι * volume (ball (0 : V ι) 1)) := by
        rw [ENNReal.mul_inv_cancel hn ht, one_mul]
      _ = _ := by ring
  have hmin : v * L ≤ ∫⁻ z in ball y ρ, g z := by
    unfold v
    rw [← Measure.addHaar_ball_center volume y, mul_comm, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball hL
  have h := hmin.trans ((lintegral_mono_set hsub).trans (Rd.setLIntegral_ball_le_mul_maximalFunction hR g x))
  rw [hvol, mul_assoc] at h
  have h' := mul_le_mul' (show v⁻¹ ≤ v⁻¹ from le_rfl) h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hvzero hvtop, one_mul] using h'

/-- The critical Peetre estimate for a finite polynomial and dyadic
bandwidth. The power may be below one and the endpoint is included. -/
theorem periodicPolynomial_peetre_endpoint {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (has : (Fintype.card ι : ℝ) ≤ a * σ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (j : ℕ) (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ),
      (∀ m ∈ S, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (j + 1)) →
      ∀ x : V ι,
        let g (z : V ι) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
        periodicPeetre j a g x ^ σ ≤ C * Rd.maximalFunction (fun z => ‖g z‖ₑ ^ σ) x := by
  let M := Fintype.card ι + 1
  obtain ⟨L, hL⟩ := exists_nat_gt a
  let D := (2 : ℝ≥0∞) ^ (M + L) * Rd.schwartzDecayConst (Rd.bandKernelS (V := V ι)) 1 (M + L) *
    Rd.peetreIntegral (V ι) M
  have hD : D ≠ ∞ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (Rd.schwartzDecayConst_ne_top _ _ _))
    apply Rd.peetreIntegral_ne_top
    rw [finrank_euclideanSpace]
    exact Nat.lt_succ_self _
  let δ : ℝ := (4 * (1 + D.toReal))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    unfold δ
    apply inv_le_one_of_one_le₀
    linarith [ENNReal.toReal_nonneg (a := D)]
  have hDδ : D * ENNReal.ofReal δ ≤ (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply ENNReal.ofReal_le_ofReal
    unfold δ
    have hpos : (0 : ℝ) < 4 * (1 + D.toReal) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    ring_nf
    linarith
  let C := (4 : ℝ≥0∞) ^ σ * (ENNReal.ofReal δ)⁻¹ ^ Fintype.card ι
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hσ.le (by norm_num))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hδ).ne')), ?_⟩
  intro j S c hS x
  let g (z : V ι) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
  let P := periodicPeetre j a g x
  let W (y : V ι) : ℝ≥0∞ := 1 + 2 ^ j * ‖x - y‖ₑ
  have hW (y : V ι) : 1 ≤ W y := le_self_add
  have hpow (y : V ι) (t : ℝ) (ht : 0 ≤ t) : 1 ≤ W y ^ t := by
    simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_le (hW y) ht
  have hWt (y : V ι) : W y ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) eNorm_ne_top⟩
  have hP : P ≠ ∞ := by
    have hbound (y : V ι) : ‖g y‖ₑ ≤ ∑ m ∈ S, ‖c m‖ₑ := by
      refine (eNorm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro m _
      have hn : ‖UnitAddTorus.mFourier m (Torus.quotientProj y)‖ₑ = 1 := by
        rw [← ofReal_norm, UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one]
      rw [eNorm_mul, hn, mul_one]
    have hsum : ∑ m ∈ S, ‖c m‖ₑ ≠ ∞ := ENNReal.sum_ne_top.mpr (fun _ _ => eNorm_ne_top)
    apply ne_top_of_le_ne_top hsum
    unfold P periodicPeetre
    apply iSup_le
    intro y
    have hw : (W y ^ a)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (hpow y a ha)
    exact (mul_le_mul' (hbound y) hw).trans_eq (mul_one _)
  change P ^ σ ≤ _
  by_cases hP₀ : P = 0
  · rw [hP₀, ENNReal.zero_rpow_of_pos hσ]
    exact zero_le
  have hhalf : (2 : ℝ≥0∞)⁻¹ * P < P := by
    simpa only [mul_one, mul_comm P, one_mul] using ENNReal.mul_lt_mul_right hP₀ hP (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)
  obtain ⟨y, hy⟩ : ∃ y : V ι, (2 : ℝ≥0∞)⁻¹ * P < ‖g y‖ₑ * (W y ^ a)⁻¹ := lt_iSup_iff.mp hhalf
  have hy' : (2 : ℝ≥0∞)⁻¹ * (P * W y ^ a) ≤ ‖g y‖ₑ := by
    have hw₀ : W y ^ a ≠ 0 := (zero_lt_one.trans_le (hpow y a ha)).ne'
    have hh := mul_le_mul' hy.le (show W y ^ a ≤ W y ^ a from le_rfl)
    rw [mul_assoc ‖g y‖ₑ, ENNReal.inv_mul_cancel hw₀ (ENNReal.rpow_ne_top_of_nonneg ha (hWt y)), mul_one, mul_assoc] at hh
    exact hh
  let b := (2 : ℝ) ^ j
  let ρ := δ / b
  let R := dist y x + ρ
  have hb : 0 < b := by dsimp [b]; positivity
  have hρ : 0 < ρ := div_pos hδ hb
  have hR : 0 < R := add_pos_of_nonneg_of_pos dist_nonneg hρ
  have hlocal (z : V ι) (hz : z ∈ ball y ρ) : (4 : ℝ≥0∞)⁻¹ * (P * W y ^ a) ≤ ‖g z‖ₑ := by
    have hrel : ‖b • (z - y)‖ₑ ≤ ENNReal.ofReal δ := by
      rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg hb.le, ← dist_eq_norm]
      apply ENNReal.ofReal_le_ofReal
      exact (le_div_iff₀' hb).mp (Metric.mem_ball.mp hz).le
    have hh : ‖b • (z - y)‖ₑ ≤ 1 := hrel.trans (by simpa using ENNReal.ofReal_le_ofReal hδ₁)
    have hdiff := periodicPolynomial_diff_le_peetre_order j M L ha hL.le S c hS x y (z - y) hh
    rw [show y + (z - y) = z by abel] at hdiff
    have hdiff' : ‖g z - g y‖ₑ ≤ (4 : ℝ≥0∞)⁻¹ * (P * W y ^ a) :=
      hdiff.trans (mul_le_mul' ((mul_le_mul' le_rfl hrel).trans hDδ) le_rfl)
    let T := (4 : ℝ≥0∞)⁻¹ * (P * W y ^ a)
    have hT : T ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hP (ENNReal.rpow_ne_top_of_nonneg ha (hWt y)))
    have htwo : T + T = (2 : ℝ≥0∞)⁻¹ * (P * W y ^ a) := by
      unfold T
      rw [← add_mul]
      congr 1
      apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
      rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
      norm_num
    have htri : ‖g y‖ₑ ≤ ‖g z‖ₑ + ‖g z - g y‖ₑ := by
      simpa only [sub_sub_cancel, eNorm_sub_rev] using (eNorm_sub_le : ‖g z - (g z - g y)‖ₑ ≤ _)
    have h := (htwo.le.trans hy').trans (htri.trans (add_le_add le_rfl hdiff'))
    exact (ENNReal.add_le_add_iff_right hT).mp h
  have hsup := local_power_le_maximalFunction hρ hR
    (Metric.ball_subset_ball' (show ρ + dist y x ≤ R from (add_comm ρ _).le))
    (fun z => ‖g z‖ₑ ^ σ) (((4 : ℝ≥0∞)⁻¹ * (P * W y ^ a)) ^ σ)
    (fun z hz => ENNReal.rpow_le_rpow (hlocal z hz) hσ.le)
  have hratio : ENNReal.ofReal R / ENNReal.ofReal ρ ≤ W y * (ENNReal.ofReal δ)⁻¹ := by
    have he : ENNReal.ofReal R / ENNReal.ofReal ρ = ENNReal.ofReal (R / ρ) := by
      rw [ENNReal.ofReal_div_of_pos hρ]
    rw [he, ← ENNReal.ofReal_inv_of_pos hδ]
    have hw : W y = ENNReal.ofReal (1 + b * dist y x) := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul hb.le, dist_comm y x, dist_eq_norm,
        ENNReal.ofReal_one, ofReal_norm]
      simp [W, b, ENNReal.ofReal_pow]
    rw [hw, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hr : R / ρ = (δ + b * dist y x) * δ⁻¹ := by
      dsimp [R, ρ]
      field_simp [hb.ne', hδ.ne']
      ring
    rw [hr]
    exact mul_le_mul_of_nonneg_right (add_le_add hδ₁ le_rfl) (inv_nonneg.mpr hδ.le)
  have hratio' : (ENNReal.ofReal R / ENNReal.ofReal ρ) ^ Fintype.card ι ≤
      W y ^ (a * σ) * (ENNReal.ofReal δ)⁻¹ ^ Fintype.card ι := by
    refine (pow_le_pow_left' hratio _).trans ?_
    rw [mul_pow]
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_le (hW y) has
  let K := (ENNReal.ofReal δ)⁻¹ ^ Fintype.card ι
  have h := hsup.trans (mul_le_mul' hratio' le_rfl)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
    ← ENNReal.rpow_mul, ENNReal.inv_rpow, mul_assoc] at h
  have hcancel := mul_le_mul' (show (W y ^ (a * σ))⁻¹ ≤ (W y ^ (a * σ))⁻¹ from le_rfl) h
  have hWA₀ : W y ^ (a * σ) ≠ 0 := (zero_lt_one.trans_le (hpow y (a * σ) (mul_nonneg ha hσ.le))).ne'
  have hWAt := ENNReal.rpow_ne_top_of_nonneg (mul_nonneg ha hσ.le) (hWt y)
  have h' : ((4 : ℝ≥0∞) ^ σ)⁻¹ * P ^ σ ≤ K * Rd.maximalFunction (fun z => ‖g z‖ₑ ^ σ) x := by
    calc
      _ = (W y ^ (a * σ))⁻¹ * (((4 : ℝ≥0∞) ^ σ)⁻¹ * (P ^ σ * W y ^ (a * σ))) := by
        rw [show (W y ^ (a * σ))⁻¹ * (((4 : ℝ≥0∞) ^ σ)⁻¹ * (P ^ σ * W y ^ (a * σ))) =
          ((W y ^ (a * σ))⁻¹ * W y ^ (a * σ)) * (((4 : ℝ≥0∞) ^ σ)⁻¹ * P ^ σ) by ring,
          ENNReal.inv_mul_cancel hWA₀ hWAt, one_mul]
      _ ≤ (W y ^ (a * σ))⁻¹ * (W y ^ (a * σ) * (K * Rd.maximalFunction (fun z => ‖g z‖ₑ ^ σ) x)) := hcancel
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hWA₀ hWAt, one_mul]
  have h40 : (4 : ℝ≥0∞) ^ σ ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have h4t : (4 : ℝ≥0∞) ^ σ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hσ.le (by norm_num)
  have hh := (ENNReal.inv_mul_le_iff h40 h4t).mp h'
  simpa only [C, mul_assoc] using hh

end SparseGridCertificate
