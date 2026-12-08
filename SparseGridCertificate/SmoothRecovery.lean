import SparseGridCertificate.Recovery
import SparseGridCertificate.HaarAnalysisFourierProjectionBounds
import SparseGridCertificate.TrigHyperbolicSupport

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private theorem manuscriptRules_planar :
    manuscriptSparseGridRules 1 = hammersleySparseGridRules := by
  unfold manuscriptSparseGridRules
  rw [dite_eq_left (rfl : (1 : ℕ) = 1)]

private theorem manuscriptRules_faure {d : ℕ} (h : d ≠ 1) :
    manuscriptSparseGridRules d =
      faureSparseGridRules (Nat.succ_ne_zero d) (Nat.lt_two_pow_self (n := d + 1)).le := by
  unfold manuscriptSparseGridRules
  rw [dite_eq_right h]

theorem manuscriptBlendedReconstruction_memLp {d : ℕ} (N : ℕ) (p : ℝ≥0∞) :
    ∀ a : (manuscriptSparseGridRules d).sites N → ℂ,
      MemLp ((manuscriptSparseGridRules d).blended N a) p volume := by
  let Good (R : SparseGridRules d) : Prop := ∀ a : R.sites N → ℂ, MemLp (R.blended N a) p volume
  change Good (manuscriptSparseGridRules d)
  by_cases hd : d = 1
  · subst d
    rw [manuscriptRules_planar]
    intro a
    exact memLp_blendedSparseGrid_two N _ p
  · rw [manuscriptRules_faure hd]
    intro a
    let ha := Nat.succ_ne_zero d
    let hda := (Nat.lt_two_pow_self (n := d + 1)).le
    let a' : faureSharedGridSites ha hda N → ℂ := a
    change MemLp (faureSharedBlendedReconstruction ha hda N a') p volume
    have he : faureSharedBlendedReconstruction ha hda N a' =
        tensorCorrectedBlend (faureSharedGlobalCellQuadrature ha hda) N
          (extendFiniteSamples (faureSharedGridSites ha hda N) a') := by
      exact tensorCorrectedBlendLinear_apply _ _ _
    rw [he]
    exact memLp_tensorCorrectedBlend _ N _ p

theorem manuscriptHaarApply_memLp {d : ℕ} (N : ℕ) (p : ℝ≥0∞) (f : X d → ℂ) :
    MemLp ((manuscriptSparseGridRules d).haarApply N f) p volume := by
  by_cases hd : d = 1
  · subst d
    simp only [manuscriptRules_planar]
    change MemLp (correctedReconstruction2 N (fun x => f x.val)) p volume
    rw [correctedReconstruction2_samples]
    exact memLp_correctedSparseGrid_two N f p
  · rw [manuscriptRules_faure hd]
    change MemLp (faureSharedHaarReconstruction _ _ N (fun x => f x.val)) p volume
    rw [faureSharedHaarReconstruction_samples, faureSharedHaar]
    exact memLp_tensorCorrectedSparse _ N f p

theorem manuscriptBlendedApply_eq {d : ℕ} (N : ℕ) (f : X d → ℂ) :
    (manuscriptSparseGridRules d).blendedApply N f =
      trigSparseGrid N f + (manuscriptSparseGridRules d).haarApply N (f - trigSparseGrid N f) := by
  by_cases hd : d = 1
  · subst d
    simp only [manuscriptRules_planar]
    change blendedReconstruction2 N (fun x => f x.val) =
      trigSparseGrid N f + correctedReconstruction2 N (fun x => (f - trigSparseGrid N f) x.val)
    rw [blendedReconstruction2_samples, correctedReconstruction2_samples]
    rfl
  · rw [manuscriptRules_faure hd]
    change faureSharedBlendedReconstruction _ _ N (fun x => f x.val) =
      trigSparseGrid N f + faureSharedHaarReconstruction _ _ N
        (fun x => (f - trigSparseGrid N f) x.val)
    rw [faureSharedBlendedReconstruction_samples, faureSharedHaarReconstruction_samples]
    rfl

theorem hyperbolicFourierSum_congr_ae {d : ℕ} (N : ℕ)
    {f g : UnitAddTorus (Fin d) → ℂ} (h : f =ᵐ[volume] g) :
    hyperbolicFourierSum N f = hyperbolicFourierSum N g := by
  funext x
  simp only [hyperbolicFourierSum, Finset.sum_apply, fourierBlock, Torus.mFourierCoeff_congr_ae h]

theorem hyperbolicFourierSum_add_of_memLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (N : ℕ) {f g : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f p volume) (hg : MemLp g p volume) :
    hyperbolicFourierSum N (f + g) = hyperbolicFourierSum N f + hyperbolicFourierSum N g := by
  let F := hf.toLp f
  let G := hg.toLp g
  have hF : F =ᵐ[volume] f := MemLp.coeFn_toLp hf
  have hG : G =ᵐ[volume] g := MemLp.coeFn_toLp hg
  have hsum : ⇑(F + G) =ᵐ[volume] f + g := (Lp.coeFn_add F G).trans (hF.add hG)
  have hc (n : Fin d → ℤ) : mFourierCoeff (f + g) n = mFourierCoeff f n + mFourierCoeff g n := by
    rw [← Torus.mFourierCoeff_congr_ae hsum n, Torus.mFourierCoeff_add,
      Torus.mFourierCoeff_congr_ae hF n, Torus.mFourierCoeff_congr_ae hG n]
  funext x
  simp only [hyperbolicFourierSum, Pi.add_apply, Finset.sum_apply, fourierBlock, hc, add_mul, Finset.sum_add_distrib]

theorem hyperbolicFourierSum_smul_of_memLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (N : ℕ) (c : ℂ) {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f p volume) :
    hyperbolicFourierSum N (c • f) = c • hyperbolicFourierSum N f := by
  let F := hf.toLp f
  have hF : F =ᵐ[volume] f := MemLp.coeFn_toLp hf
  have hsmul : ⇑(c • F) =ᵐ[volume] c • f := (Lp.coeFn_smul c F).trans (hF.const_smul c)
  have hc (n : Fin d → ℤ) : mFourierCoeff (c • f) n = c * mFourierCoeff f n := by
    rw [← Torus.mFourierCoeff_congr_ae hsmul n, Torus.mFourierCoeff_smul,
      Torus.mFourierCoeff_congr_ae hF n]
  funext x
  simp only [hyperbolicFourierSum, Pi.smul_apply, Finset.sum_apply, fourierBlock, hc,
    smul_eq_mul, ← Finset.mul_sum, mul_assoc]

/-- Project the blended reconstruction using no additional samples. -/
noncomputable def manuscriptSmoothReconstruction {d : ℕ} (N : ℕ) :
    ((manuscriptSparseGridRules d).sites N → ℂ) →ₗ[ℂ] (X d → ℂ) where
  toFun a := hyperbolicFourierSum N ((manuscriptSparseGridRules d).blended N a)
  map_add' a b := by
    rw [map_add]
    exact hyperbolicFourierSum_add_of_memLp (p := 2) N
      (manuscriptBlendedReconstruction_memLp N 2 a) (manuscriptBlendedReconstruction_memLp N 2 b)
  map_smul' c a := by
    rw [map_smul]
    exact hyperbolicFourierSum_smul_of_memLp (p := 2) N c (manuscriptBlendedReconstruction_memLp N 2 a)

/-- The smoothed rule is the pointwise Fourier projection of the blended rule. -/
noncomputable def manuscriptSmoothApply {d : ℕ} (N : ℕ) (f : X d → ℂ) : X d → ℂ :=
  manuscriptSmoothReconstruction N (fun x => f x.val)

theorem manuscriptSmoothApply_eq {d : ℕ} (N : ℕ) (f : X d → ℂ) :
    manuscriptSmoothApply N f = hyperbolicFourierSum N ((manuscriptSparseGridRules d).blendedApply N f) := rfl

/-- A sharp hyperbolic Fourier projection always produces a finite
trigonometric polynomial supported in the chosen hyperbolic cross. -/
theorem hyperbolicFourierSum_eq_polynomial {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    hyperbolicFourierSum N f =
      torusFinitePolynomial ((tensorSparseLevels d N).biUnion frequencyBox) (mFourierCoeff f) := by
  funext x
  unfold hyperbolicFourierSum torusFinitePolynomial fourierBlock
  rw [Finset.sum_apply, Finset.sum_biUnion]
  exact fun _ _ _ _ h => frequencyBox_disjoint h

/-- The Fourier projection goes only on the Haar correction when it fixes
the trigonometric interpolant. -/
theorem manuscriptSmoothApply_eq_trig_add_projectedHaar_of_fixes {d : ℕ} (N : ℕ) (f : X d → ℂ)
    (hfix : hyperbolicFourierSum N (trigSparseGrid N f) = trigSparseGrid N f) :
    manuscriptSmoothApply N f =
      trigSparseGrid N f +
        hyperbolicFourierSum N ((manuscriptSparseGridRules d).haarApply N (f - trigSparseGrid N f)) := by
  rw [manuscriptSmoothApply_eq, manuscriptBlendedApply_eq,
    hyperbolicFourierSum_add_of_memLp (p := 2), hfix]
  · exact (trigSparseGrid_continuous_forall N f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact manuscriptHaarApply_memLp N 2 _

/-- The smoothed algorithm projects the computed Haar correction and keeps
the trigonometric interpolant exactly. -/
theorem manuscriptSmoothApply_eq_trig_add_projectedHaar {d : ℕ} (N : ℕ) (f : X d → ℂ) :
    manuscriptSmoothApply N f =
      trigSparseGrid N f +
        hyperbolicFourierSum N ((manuscriptSparseGridRules d).haarApply N (f - trigSparseGrid N f)) :=
  manuscriptSmoothApply_eq_trig_add_projectedHaar_of_fixes N f
    (hyperbolicFourierSum_trigSparseGrid N f)

set_option maxHeartbeats 900000 in
/-- The Fourier-projected blended rule keeps the original sample grid and
the level-uniform recovery rate of the blended reconstruction. -/
theorem manuscriptSmoothRecovery {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C (manuscriptSmoothApply (d := d)) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨(ofReal_one_lt hp).le⟩
  let P := ENNReal.ofReal p
  let R := manuscriptSparseGridRules d
  have hr0 : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((le_max_right _ _).trans hr.le)
  obtain ⟨C, hC, hR⟩ := (manuscriptSparseGridRecovery hd hp hr).2.2.1
  obtain ⟨A, hA, hF⟩ := exists_torusHyperbolicFourierProjection_Lp_bound (d := d) hp
  obtain ⟨B, hB, hTail⟩ := exists_torusHyperbolicFourierProjection_tail (d := d) hp
  refine ⟨B + A * C, ENNReal.add_ne_top.mpr ⟨hB, ENNReal.mul_ne_top hA hC⟩, ?_⟩
  intro N f hf
  let F : Lp ℂ P (volume : Measure (X d)) →L[ℂ] Lp ℂ P (volume : Measure (X d)) :=
    torusHyperbolicFourierProjection N
  let b := R.blendedApply N f
  have hb : MemLp b P volume :=
    manuscriptBlendedReconstruction_memLp N P (fun x => f x.val)
  let u := hf.1.toLp f
  let v := hb.toLp b
  have hu : u =ᵐ[volume] ⇑f := MemLp.coeFn_toLp hf.1
  have hv : v =ᵐ[volume] b := MemLp.coeFn_toLp hb
  have hproj : F v =ᵐ[volume] manuscriptSmoothApply N f := by
    refine (torusHyperbolicFourierProjection_ae N v).trans ?_
    rw [manuscriptSmoothApply_eq]
    exact (hyperbolicFourierSum_congr_ae N hv).eventuallyEq
  have herror : ⇑(u - F v) =ᵐ[volume] ⇑f - manuscriptSmoothApply N f :=
    (Lp.coeFn_sub u (F v)).trans (hu.sub hproj)
  have hsub : ⇑(u - v) =ᵐ[volume] ⇑f - b := (Lp.coeFn_sub u v).trans (hu.sub hv)
  have hR' : ‖u - v‖ₑ ≤ C * recoveryDecay r N * mixedSobolevNorm p r f := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hsub]
    exact hR N f hf
  have htail' : ‖u - F u‖ₑ ≤ B * recoveryDecay r N * mixedSobolevNorm p r f := by
    have H := hTail hr0 N u
    rw [mixedSobolevNorm_congr_ae hu] at H
    exact H
  rw [← eLpNorm_congr_ae herror, ← Lp.eNorm_def]
  calc
    ‖u - F v‖ₑ = ‖(u - F u) + F (u - v)‖ₑ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ ‖u - F u‖ₑ + ‖F (u - v)‖ₑ := eNorm_add_le _ _
    _ ≤ B * recoveryDecay r N * mixedSobolevNorm p r f + A * (C * recoveryDecay r N * mixedSobolevNorm p r f) :=
      add_le_add htail' ((hF N (u - v)).trans (mul_le_mul_right hR' A))
    _ = _ := by ring


end SparseGridCertificate
