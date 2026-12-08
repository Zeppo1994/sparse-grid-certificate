import SparseGridCertificate.TrigZeroKernel
import SparseGridCertificate.FourierShells
import FunctionSpaces.Analysis.Fourier.RadialSymbolKernels
import FunctionSpaces.MeasureSpaces.Spectral.SpectralMultipliers

open MeasureTheory FourierTransform
open scoped ENNReal TorusHaar Classical SchwartzMap

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev Circle := UnitAddTorus (Fin 1)

/-- A fixed cutoff which is one on the squared unit annulus and vanishes
near zero and outside a compact set. -/
noncomputable def fractionalAnnulusCutoff (u : ℝ) : ℝ :=
  ContinuousSpectralBasis.spectralCutoff u - ContinuousSpectralBasis.spectralCutoff (16 * u)

theorem fractionalAnnulusCutoff_eq_zero_near {u : ℝ} (hu : |u| ≤ 1 / 16) :
    fractionalAnnulusCutoff u = 0 := by
  have h16 : |16 * u| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  simp [fractionalAnnulusCutoff, ContinuousSpectralBasis.spectralCutoff_eq_one (hu.trans (by norm_num)),
    ContinuousSpectralBasis.spectralCutoff_eq_one h16]

theorem fractionalAnnulusCutoff_eq_one {u : ℝ} (hlo : 1 / 4 ≤ u) (hhi : u ≤ 1) :
    fractionalAnnulusCutoff u = 1 := by
  have h0 : 0 ≤ u := by linarith
  have h16 : 4 ≤ |16 * u| := by rw [abs_of_nonneg (by positivity)]; linarith
  have h1 : |u| ≤ 1 := by rw [abs_of_nonneg h0]; exact hhi
  simp [fractionalAnnulusCutoff, ContinuousSpectralBasis.spectralCutoff_eq_one h1,
    ContinuousSpectralBasis.spectralCutoff_eq_zero h16]

theorem fractionalAnnulusCutoff_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fractionalAnnulusCutoff := by
  change ContDiff ℝ _ (fun u : ℝ => ContinuousSpectralBasis.spectralCutoff u -
    ContinuousSpectralBasis.spectralCutoff (16 * u))
  exact ContinuousSpectralBasis.contDiff_spectralCutoff.sub
    (ContinuousSpectralBasis.contDiff_spectralCutoff.comp (contDiff_const.mul contDiff_id))

theorem fractionalAnnulusCutoff_compact : HasCompactSupport fractionalAnnulusCutoff := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 4) fun u hu => ?_
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, not_le] at hu
  have h16 : 4 ≤ |16 * u| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  simp [fractionalAnnulusCutoff, ContinuousSpectralBasis.spectralCutoff_eq_zero hu.le,
    ContinuousSpectralBasis.spectralCutoff_eq_zero h16]

/-- The normalized real-power multiplier on a squared-frequency annulus. -/
noncomputable def fractionalAnnulusSymbol (t u : ℝ) : ℝ := fractionalAnnulusCutoff u * |u| ^ (t / 2)

theorem fractionalAnnulusSymbol_smooth (t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fractionalAnnulusSymbol t) :=
  contDiff_mul_abs_rpow (n := ⊤) fractionalAnnulusCutoff_smooth (by norm_num : (0 : ℝ) < 1 / 16)
    (fun _ hu => fractionalAnnulusCutoff_eq_zero_near hu.le) _

theorem fractionalAnnulusSymbol_compact (t : ℝ) : HasCompactSupport (fractionalAnnulusSymbol t) :=
  fractionalAnnulusCutoff_compact.mul_right (f' := fun u => |u| ^ (t / 2))

theorem fractionalAnnulusSymbol_on_band (t : ℝ) {u : ℝ} (hlo : 1 / 4 ≤ u) (hhi : u ≤ 1) :
    fractionalAnnulusSymbol t u = u ^ (t / 2) := by
  simp [fractionalAnnulusSymbol, fractionalAnnulusCutoff_eq_one hlo hhi, abs_of_nonneg (by linarith : 0 ≤ u)]

/-- The inverse Fourier transform of the smooth compactly supported
normalized fractional symbol, as a Schwartz kernel. -/
noncomputable def fractionalAnnulusKernelS (t : ℝ) : 𝓢(Line, ℂ) :=
  𝓕⁻ (Rd.radialSymbolSchwartz (V := Line) (fractionalAnnulusSymbol_smooth t)
    (fractionalAnnulusSymbol_compact t))

/-- The normalized fractional convolution at level j. -/
noncomputable def fractionalAnnulusConvolution (t : ℝ) (j : ℕ) (f : Circle → ℂ) : Circle → ℂ :=
  Torus.periodicEconv (Rd.dilate ((2 : ℝ) ^ j) (fractionalAnnulusKernelS t)) f

theorem fractionalAnnulusKernel_fourier (t : ℝ) (j : ℕ) (ξ : Line) :
    𝓕 (Rd.dilate ((2 : ℝ) ^ j) (fractionalAnnulusKernelS t)) ξ =
      ((fractionalAnnulusSymbol t (‖ξ‖ ^ 2 / 4 ^ j) : ℝ) : ℂ) := by
  unfold fractionalAnnulusKernelS
  rw [← Rd.radialKernel_eq_fourierInv_radialSymbolSchwartz (V := Line)
    (fractionalAnnulusSymbol_smooth t) (fractionalAnnulusSymbol_compact t)]
  exact Rd.fourier_dilate_radialKernel (fractionalAnnulusSymbol_smooth t) (fractionalAnnulusSymbol_compact t) j ξ

/-- Independently dilated normalized fractional kernels have a uniform
vector-valued Lp bound. -/
theorem fractionalAnnulusConvolution_vector_le (t : ℝ) {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j : ℕ → ℕ) (f : ℕ → Circle → ℂ) (hf : ∀ l, Measurable (f l)),
      eLpNorm (fun x => ENNReal.lqNorm q (fun l => ‖fractionalAnnulusConvolution t (j l) (f l) x‖ₑ)) p volume ≤
        B * eLpNorm (fun x => ENNReal.lqNorm q (fun l => ‖f l x‖ₑ)) p volume := by
  let K := fractionalAnnulusKernelS t
  let C := Rd.decayMaximalConst Line 2 * Rd.schwartzDecayConst K 0 2
  have hdim : Module.finrank ℝ Line < 2 := by rw [finrank_euclideanSpace]; norm_num
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (Rd.decayMaximalConst_ne_top hdim) (Rd.schwartzDecayConst_ne_top K 0 2)
  refine ⟨C * Torus.periodicFSConst (Fin 1) p q,
    ENNReal.mul_ne_top hC (Torus.periodicFSConst_ne_top hp1 hp hq1), ?_⟩
  intro j f hf
  let A (l : ℕ) (x : Circle) := ‖fractionalAnnulusConvolution t (j l) (f l) x‖ₑ
  let G (l : ℕ) (x : Circle) := ‖f l x‖ₑ
  have hA (l : ℕ) : AEStronglyMeasurable (A l) volume := by
    apply AEMeasurable.aestronglyMeasurable
    apply AEStronglyMeasurable.eNorm
    apply Torus.aestronglyMeasurable_periodicEconv _ (hf l)
    exact (Rd.continuous_dilate K.continuous _).aestronglyMeasurable
  have hsum : AEStronglyMeasurable (fun x => ENNReal.lqNorm q (fun l => A l x)) volume :=
    (aemeasurable_lqNorm_comp (fun l => (hA l).aemeasurable) q).aestronglyMeasurable
  have hMP := Torus.measurePreserving_quotientProj_periodBox (0 : Fin 1 → ℝ)
  have hA' (l : ℕ) : AEMeasurable (fun x : Line => A l (Torus.quotientProj x))
      (volume.restrict (Torus.periodBox (0 : Fin 1 → ℝ))) :=
    ((hA l).comp_quasiMeasurePreserving hMP.quasiMeasurePreserving).aemeasurable
  have hbound := periodic_dominated_sequence_bound (d := Fin 1) hp1 hp hq1 G
    (fun l => (hf l).eNorm.aemeasurable) (fun l x => A l (Torus.quotientProj x)) hA' C
    (by
      intro x l
      change ‖Torus.periodicEconv (Rd.dilate ((2 : ℝ) ^ (j l)) K) (f l) (Torus.quotientProj x)‖ₑ ≤ _
      rw [Torus.periodicEconv_quotientProj]
      exact Rd.enorm_conv_le_maximalFunction_of_decay hdim (Rd.schwartzDecayConst_ne_top K 0 2)
        (Filter.Eventually.of_forall (Rd.enorm_dilate_schwartz_le K 2 (j l))) _ _)
  rw [← eLpNorm_comp_measurePreserving hsum hMP]
  exact hbound

/-- On every positive sharp dyadic band, the rescaled symbol is exactly
the desired normalized absolute-frequency power. -/
theorem fractionalAnnulusKernel_fourier_on_band (t : ℝ) (j : ℕ) (hj : j ≠ 0)
    (n : ℤ) (hn : n ∈ frequencyBand j) :
    𝓕 (Rd.dilate ((2 : ℝ) ^ j) (fractionalAnnulusKernelS t))
      (Torus.latticeVec (fun _ : Fin 1 => n)) =
        (((n.natAbs : ℝ) / (2 : ℝ) ^ j) ^ t : ℝ) := by
  have hnorm : ‖Torus.latticeVec (fun _ : Fin 1 => n)‖ = (n.natAbs : ℝ) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Torus.latticeVec, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hb : (0 : ℝ) < 2 ^ j := by positivity
  have hn' := (mem_frequencyBand j n).mp hn
  have hpow : (2 : ℕ) ^ j / 2 * 2 = 2 ^ j := by
    have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [pow_succ]
  have hloN : (2 : ℕ) ^ j ≤ 2 * n.natAbs := by omega
  have hlo : (1 / 2 : ℝ) ≤ (n.natAbs : ℝ) / 2 ^ j := by
    apply (le_div_iff₀ hb).2
    have hh : ((2 : ℕ) ^ j : ℝ) ≤ 2 * (n.natAbs : ℝ) := by exact_mod_cast hloN
    push_cast at hh
    linarith
  have hhi : (n.natAbs : ℝ) / 2 ^ j ≤ 1 := by
    apply (div_le_one hb).2
    exact_mod_cast hn'.2.le
  have hsqlo : (1 / 4 : ℝ) ≤ ((n.natAbs : ℝ) / 2 ^ j) ^ 2 := by nlinarith
  have hsqhi : ((n.natAbs : ℝ) / 2 ^ j) ^ 2 ≤ 1 := by nlinarith
  rw [fractionalAnnulusKernel_fourier, hnorm, ← Real.two_pow_sq_eq_four_pow, ← div_pow,
    fractionalAnnulusSymbol_on_band t hsqlo hsqhi, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ (n.natAbs : ℝ) / 2 ^ j)]
  congr 2
  ring

/-- The normalized fractional multiplier as a circle Lp operator. The
zeroth sharp band uses the identity. -/
noncomputable def fractionalAnnulusLp (t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j : ℕ) : Lp ℂ p (volume : Measure Circle) →L[ℂ] Lp ℂ p (volume : Measure Circle) :=
  if j = 0 then ContinuousLinearMap.id ℂ _
  else Torus.periodicEconvLp hp (Rd.integrable_dilate (fractionalAnnulusKernelS t).integrable (by positivity : ((2 : ℝ) ^ j) ≠ 0))

theorem fractionalAnnulusLp_fourier (t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j : ℕ) (n : ℤ) (hn : n ∈ frequencyBand j) :
    fractionalAnnulusLp t p hp j (UnitAddTorus.mFourierLp p (fun _ : Fin 1 => n)) =
      (((max 1 (n.natAbs : ℝ) / (2 : ℝ) ^ j) ^ t : ℝ) : ℂ) •
        UnitAddTorus.mFourierLp p (fun _ : Fin 1 => n) := by
  by_cases hj : j = 0
  · subst j
    have hn0 : n = 0 := by
      have hh := (mem_frequencyBand 0 n).mp hn
      simp only [pow_zero, Nat.zero_div] at hh
      exact Int.natAbs_eq_zero.mp (by omega)
    subst n
    simp [fractionalAnnulusLp]
  · simp only [fractionalAnnulusLp, if_neg hj]
    rw [Torus.periodicEconvLp_mFourierLp, fractionalAnnulusKernel_fourier_on_band t j hj n hn]
    congr 2
    have hn0 : 1 ≤ n.natAbs := by
      have hh := (mem_frequencyBand j n).mp hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have hp : (0 : ℕ) < 2 ^ k := by positivity
      simp only [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hh
      omega
    have hnR : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast hn0
    rw [max_eq_right hnR]

set_option maxHeartbeats 400000 in
/-- The normalized fractional operators have a uniform vector-valued square bound. -/
theorem fractionalAnnulusLp_vector_le (t : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j : ℕ → ℕ) (u : ℕ → Lp ℂ p (volume : Measure Circle)),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖fractionalAnnulusLp t p hp (j l) (u l) x‖ₑ)) p volume ≤
        B * eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖u l x‖ₑ)) p volume := by
  obtain ⟨B, hB, hconv⟩ := fractionalAnnulusConvolution_vector_le t hp1 hp (by norm_num : (1 : ℝ≥0∞) < 2)
  refine ⟨1 + B, ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hB⟩, ?_⟩
  intro j u
  let A (x : Circle) := ENNReal.lqNorm 2 (fun l => ‖fractionalAnnulusLp t p hp (j l) (u l) x‖ₑ)
  let U (x : Circle) := ENNReal.lqNorm 2 (fun l => ‖u l x‖ₑ)
  let V (x : Circle) := ENNReal.lqNorm 2 (fun l => ‖fractionalAnnulusConvolution t (j l) (u l) x‖ₑ)
  change eLpNorm A p volume ≤ (1 + B) * eLpNorm U p volume
  have hA : AEMeasurable A volume := aemeasurable_lqNorm_comp
    (fun l : ℕ => (Lp.aestronglyMeasurable (fractionalAnnulusLp t p hp (j l) (u l))).eNorm) 2
  have hCLM (l : ℕ) : (fractionalAnnulusLp t p hp (j l) (u l)) =ᵐ[volume]
      (fun x : Circle => if j l = 0 then u l x else fractionalAnnulusConvolution t (j l) (u l) x) := by
    by_cases hj : j l = 0
    · simp [fractionalAnnulusLp, hj]
    · simpa [fractionalAnnulusLp, hj, fractionalAnnulusConvolution] using
        Torus.periodicEconvLp_apply_ae hp
          (Rd.integrable_dilate (fractionalAnnulusKernelS t).integrable (by positivity : ((2 : ℝ) ^ (j l)) ≠ 0)) (u l)
  have hpoint : ∀ᵐ x ∂volume, A x ≤ U x + V x := by
    filter_upwards [ae_all_iff.2 hCLM] with x hx
    refine (ENNReal.lqNorm_mono (q := 2) (fun l => ?_)).trans (ENNReal.lqNorm_add_le (q := 2) (by norm_num) _ _)
    change ‖fractionalAnnulusLp t p hp (j l) (u l) x‖ₑ ≤ ‖u l x‖ₑ + ‖fractionalAnnulusConvolution t (j l) (u l) x‖ₑ
    calc
      _ = ‖(if j l = 0 then u l x else fractionalAnnulusConvolution t (j l) (u l) x)‖ₑ := congrArg (fun z : ℂ => ‖z‖ₑ) (hx l)
      _ ≤ _ := by
        split_ifs
        · exact le_add_right le_rfl
        · exact le_add_left le_rfl
  have h := eLpNorm_mono_eNorm_ae (p := p) (g := U + V) hA.aestronglyMeasurable
    (hpoint.mono fun x hx => by simpa only [eNorm_eq_self, Pi.add_apply] using hx)
  calc
    _ ≤ eLpNorm (U + V) p volume := h
    _ ≤ eLpNorm U p volume + eLpNorm V p volume := eLpNorm_add_le Fact.out
    _ ≤ eLpNorm U p volume + B * eLpNorm U p volume := add_le_add le_rfl (hconv j (fun l => u l) (fun l => (Lp.stronglyMeasurable (u l)).measurable))
    _ = _ := by rw [add_mul, one_mul]

end SparseGridCertificate
