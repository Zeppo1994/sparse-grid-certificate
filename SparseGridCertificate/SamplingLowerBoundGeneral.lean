import SparseGridCertificate.ShellSquareVector
import SparseGridCertificate.RandomSelection

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- A shell with at least twice as many frequencies as sites has a
vanishing polynomial whose sharp square norm is controlled by its (L^p)
norm. The constant depends only on the chosen even moment. -/
theorem exists_shell_polynomial_ratio {d N : ℕ} (p : ℝ) (hp : 1 ≤ p)
    (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (nodes : Finset (UnitAddTorus (Fin d)))
    (hD : 0 < (fourierShell d N).card)
    (hcard : 2 * nodes.card ≤ (fourierShell d N).card) :
    ∃ b : fourierShell d N → ℂ,
      (∀ x ∈ nodes, synthesizeFourier (fourierShell d N) b x = 0) ∧
        ENNReal.ofReal ((12 * Real.sqrt m)⁻¹) *
            mixedSobolevNorm p 0 (synthesizeFourier (fourierShell d N) b) <
          eLpNorm (synthesizeFourier (fourierShell d N) b) (ENNReal.ofReal p) volume := by
  let F := fourierShell d N
  let A := fourierSiteEvaluation F nodes
  let n := Module.finrank ℂ A.ker
  let b := fourierVanishingBasis F nodes
  let D : ℝ := F.card
  let q : ℝ≥0∞ := ((2 * m : ℕ) : ℝ≥0∞)
  let μ := signCubeMeasure n
  let c := (12 * Real.sqrt m)⁻¹
  let u (i : Fin n) (x : UnitAddTorus (Fin d)) := synthesizeFourier F (fun a => b i a) x
  let v (i : Fin n) := shellSquareVector (N := N) (fun a => b i a)
  let J (ω : Fin n → ℝ) := ∫⁻ x, ‖∑ i, ω i • u i x‖ₑ
  let H (ω : Fin n → ℝ) := eLpNorm (fun x => ∑ i, ω i • v i x) q volume
  have hb : Orthonormal ℂ b := orthonormal_fourierVanishingBasis F nodes
  have hD' : 0 < D := by dsimp [D, F]; exact_mod_cast hD
  have hn : D ≤ 2 * (n : ℝ) := by
    have hh := finrank_fourierSiteEvaluation_ker_ge F nodes
    have h : F.card ≤ 2 * n := by dsimp [n, A, F] at *; omega
    dsimp [D]
    exact_mod_cast h
  have hu (i : Fin n) : Continuous (u i) := (synthesizeFourier F (fun a => b i a)).continuous
  have hv (i : Fin n) : Continuous (v i) := continuous_shellSquareVector _
  have htrace : (∫ x, ∑ i, ‖u i x‖ ^ 2) = n := by
    have hi (i : Fin n) : Integrable (fun x => ‖u i x‖ ^ 2) :=
      ((hu i).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have he (i : Fin n) : (∫ x, ‖u i x‖ ^ 2) = 1 := by
      rw [integral_norm_sq_synthesizeFourier, hb.1 i, one_pow]
    simp [he]
  have htraceI : Integrable (fun x => ∑ i, ‖u i x‖ ^ 2) :=
    (continuous_finsetSum _ (fun i _ => (hu i).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlo : ENNReal.ofReal ((n : ℝ) / (3 * Real.sqrt D)) ≤ ∫⁻ ω, J ω ∂μ := by
    have h := lintegral_sign_sum_ge_energy (fun i => u i) (fun i => (hu i).measurable)
      hD' (sum_norm_sq_synthesizeFourier_le b hb) htraceI
    rw [htrace] at h
    exact h
  have hhi : eLpNorm H q μ ≤ ENNReal.ofReal (Real.sqrt ((m : ℝ) * D)) :=
    eLpNorm_signSection_le hm v (fun i => (hv i).measurable) hD'.le
      (sum_norm_sq_shellSquareVector_le b hb)
  have hH : Measurable H := by
    have hF : Continuous (fun w : (Fin n → ℝ) × UnitAddTorus (Fin d) =>
        ∑ i, w.1 i • v i w.2) := continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((hv i).comp continuous_snd))
    have he (ω : Fin n → ℝ) :
        eLpNorm (fun x => ‖∑ i, ω i • v i x‖ₑ) q volume = H ω :=
      (eLpNorm_eNorm _ ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    simpa only [he] using
      (hF.measurable.eNorm.eLpNorm_prod_right (p := q) (ν := volume))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr hm'))
  have hq : (1 : ℝ≥0∞) ≤ q := by
    dsimp [q]
    exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hstrict : c * Real.sqrt ((m : ℝ) * D) < (n : ℝ) / (3 * Real.sqrt D) := by
    rw [Real.sqrt_mul hm'.le]
    have hds := Real.sqrt_pos.mpr hD'
    have hms := Real.sqrt_pos.mpr hm'
    dsimp [c]
    apply (lt_div_iff₀ (by positivity)).mpr
    field_simp
    nlinarith [Real.sq_sqrt hD'.le]
  have ht : ENNReal.ofReal c * eLpNorm H q μ < ∫⁻ ω, J ω ∂μ := by
    refine (mul_le_mul_right hhi _).trans_lt ?_
    rw [← ENNReal.ofReal_mul hc.le]
    exact (ENNReal.ofReal_lt_ofReal_iff ((mul_nonneg hc.le (Real.sqrt_nonneg _)).trans_lt hstrict)).mpr
      hstrict |>.trans_le hlo
  obtain ⟨ω, hω⟩ := exists_mul_lt_of_lintegral_lt hH.aemeasurable hq ht
  let B := ∑ i, ω i • (fun a : F => b i a)
  let f := synthesizeFourier F B
  have hf : ⇑f = fun x => ∑ i, ω i • u i x := by
    have he := map_sum ((synthesizeFourier F).restrictScalars ℝ) (fun i => ω i • (fun a : F => b i a))
      Finset.univ
    funext x
    change f x = _
    simp only [map_smul] at he
    simpa only [f, B, u, LinearMap.restrictScalars_apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply] using congrFun (congrArg DFunLike.coe he) x
  have hJ : J ω = eLpNorm f 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable, hf]
  have hB (x : UnitAddTorus (Fin d)) : shellSquareVector B x = ∑ i, ω i • v i x :=
    shellSquareVector_sum_smul (fun i a => b i a) ω x
  have hW : mixedSobolevNorm p 0 f ≤ H ω := by
    rw [mixedSobolevNorm_zero_shell_eq p (zero_lt_one.trans_le hp), show H ω =
      eLpNorm (shellSquareVector B) q volume by simp only [H, ← hB]]
    apply eLpNorm_le_eLpNorm_of_exponent_le
    simpa only [q, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hpm
  refine ⟨B, fun x hx => ?_, ?_⟩
  · rw [hf]
    apply Finset.sum_eq_zero
    intro i _
    have hi : u i x = 0 := fourierVanishingBasis_eval_zero F nodes i ⟨x, hx⟩
    rw [hi, smul_zero]
  · have hLp : eLpNorm f 1 volume ≤ eLpNorm f (ENNReal.ofReal p) volume := by
      exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp)
    exact (mul_le_mul_right hW _).trans_lt (hω.trans_le (hJ.trans_le hLp))

/-- The levelwise lower bound for each (p ≥ 1). The smoothness
contributes the exact shell factor (2^{-rN}). -/
theorem exists_unit_shell_polynomial_vanishing {d N : ℕ} (p r : ℝ) (hp : 1 ≤ p)
    (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (nodes : Finset (UnitAddTorus (Fin d)))
    (hD : 0 < (fourierShell d N).card)
    (hcard : 2 * nodes.card ≤ (fourierShell d N).card) :
    ∃ f : C(UnitAddTorus (Fin d), ℂ),
      (∀ x ∈ nodes, f x = 0) ∧ mixedSobolevNorm p r f = 1 ∧
        ENNReal.ofReal ((12 * Real.sqrt m)⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) <
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨b, hb, hratio⟩ := exists_shell_polynomial_ratio p hp m hm hpm nodes hD hcard
  let F := fourierShell d N
  let f := synthesizeFourier F b
  let w := ENNReal.ofReal ((2 : ℝ) ^ (r * (N : ℝ)))
  let B := mixedSobolevNorm p 0 f
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hB : B = eLpNorm (shellSquareVector b) q volume := mixedSobolevNorm_zero_shell_eq p hp0 b
  have hBt : B ≠ ∞ := by
    rw [hB]
    exact ((continuous_shellSquareVector b).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have hB0 : B ≠ 0 := by
    intro hz
    rw [hB] at hz
    have hu : shellSquareVector b =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp hz
    have hz' : shellSquareVector b = 0 :=
      ((continuous_shellSquareVector b).ae_eq_iff_eq volume continuous_zero).mp hu
    have hf : ⇑f = 0 := by
      funext x
      rw [← sum_shell_blocks_eq b x, hz']
      simp
    rw [show (synthesizeFourier F b : UnitAddTorus (Fin d) → ℂ) = 0 from hf,
      eLpNorm_zero] at hratio
    exact (not_lt_of_ge zero_le hratio)
  let c : ℝ := ((w * B).toReal)⁻¹
  let g := synthesizeFourier F (c • b)
  have hc : ‖c‖ₑ = (w * B)⁻¹ := by
    have ht : 0 < (w * B).toReal := ENNReal.toReal_pos (mul_ne_zero hw0 hB0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le)]
    change ENNReal.ofReal ((w * B).toReal⁻¹) = _
    rw [ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt)]
  have hg : (g : UnitAddTorus (Fin d) → ℂ) = c • (f : UnitAddTorus (Fin d) → ℂ) := by
    exact congrArg DFunLike.coe (map_smul ((synthesizeFourier F).restrictScalars ℝ) c b)
  have hnorm0 : mixedSobolevNorm p 0 g = w⁻¹ := by
    rw [mixedSobolevNorm_zero_shell_eq p hp0,
      show shellSquareVector (c • b) = c • shellSquareVector b from funext (shellSquareVector_smul b c),
      eLpNorm_const_smul, hc, ← hB]
    rw [ENNReal.mul_inv (Or.inl hw0) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel hB0 hBt, mul_one]
  refine ⟨g, fun x hx => ?_, ?_, ?_⟩
  · rw [hg, Pi.smul_apply, hb x hx, smul_zero]
  · change mixedSobolevNorm p r (synthesizeFourier F (c • b)) = 1
    rw [mixedSobolevNorm_shell p r hp0, hnorm0]
    change w * w⁻¹ = 1
    exact ENNReal.mul_inv_cancel hw0 ENNReal.ofReal_ne_top
  · rw [hg, eLpNorm_const_smul, hc]
    have hi : (w * B)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt)
    have ht : (w * B)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (mul_ne_zero hw0 hB0)
    have he := ENNReal.mul_lt_mul_right hi ht hratio
    have hd : ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) = w⁻¹ := by
      dsimp [w]
      rw [neg_mul, Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [hd]
    refine lt_of_eq_of_lt ?_ he
    rw [ENNReal.mul_inv (Or.inl hw0) (Or.inl ENNReal.ofReal_ne_top)]
    calc
      _ = ((w⁻¹ * B⁻¹) * (ENNReal.ofReal ((12 * Real.sqrt m)⁻¹) * B)) := by
        rw [show (w⁻¹ * B⁻¹) * (ENNReal.ofReal ((12 * Real.sqrt m)⁻¹) * B) =
            (B⁻¹ * B) * (ENNReal.ofReal ((12 * Real.sqrt m)⁻¹) * w⁻¹) by ring,
          ENNReal.inv_mul_cancel hB0 hBt, one_mul]

/-- A linear algorithm supported on the prescribed sites has a unit-ball
error at least a constant times the reciprocal smoothness weight of any
Fourier shell with sufficient dimension. -/
theorem linear_sampling_error_lower {d N : ℕ} (p r : ℝ) (hp : 1 ≤ p)
    (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (nodes : Finset (UnitAddTorus (Fin d)))
    (hD : 0 < (fourierShell d N).card)
    (hcard : 2 * nodes.card ≤ (fourierShell d N).card)
    (A : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] (UnitAddTorus (Fin d) → ℂ))
    (huses : ∀ f g : C(UnitAddTorus (Fin d), ℂ), (∀ x ∈ nodes, f x = g x) → A f = A g) :
    ∃ f : C(UnitAddTorus (Fin d), ℂ), mixedSobolevNorm p r f = 1 ∧
      ENNReal.ofReal ((12 * Real.sqrt m)⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) <
        eLpNorm ((f : UnitAddTorus (Fin d) → ℂ) - A f) (ENNReal.ofReal p) volume := by
  obtain ⟨f, hf, hunit, hnorm⟩ :=
    exists_unit_shell_polynomial_vanishing p r hp m hm hpm nodes hD hcard
  have hA : A f = 0 := (huses f 0 (fun x hx => hf x hx)).trans A.map_zero
  exact ⟨f, hunit, by rw [hA, sub_zero]; exact hnorm⟩

end SparseGridCertificate
