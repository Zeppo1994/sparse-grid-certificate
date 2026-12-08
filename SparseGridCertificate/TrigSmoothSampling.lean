import SparseGridCertificate.TrigAlias
import SparseGridCertificate.TrigMesh
import SparseGridCertificate.PeriodicPeetreDifference
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.PoissonSummation

open MeasureTheory
open scoped ENNReal TorusHaar FourierTransform SchwartzMap

namespace SparseGridCertificate

/-- A finite smooth Fourier multiplier kernel on the circle. The symbol is
left abstract so a compactly supported smooth cutoff can be supplied later. -/
noncomputable def trigSmoothSampleKernel (S : Finset ℤ) (θ : ℤ → ℂ)
    (x y : UnitAddCircle) : ℂ :=
  ∑ n ∈ S, θ n * starRingEnd ℂ (AddCircle.fourier n y) * AddCircle.fourier n x

/-- Smooth sampled interpolation obtained by extending the finite DFT with a
compactly supported Fourier symbol. -/
noncomputable def trigSmoothSampleInterpolant (j : ℕ) (S : Finset ℤ) (θ : ℤ → ℂ)
    (f : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑ n ∈ S, θ n * trigSampleCoeff j f n * AddCircle.fourier n x

/-- The smooth interpolant is the finite quadrature against its periodic
kernel; this identity is exact for every function and every cutoff. -/
theorem trigSmoothSampleInterpolant_eq_quadrature (j : ℕ) (S : Finset ℤ)
    (θ : ℤ → ℂ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    trigSmoothSampleInterpolant j S θ f x =
      (2 ^ j : ℂ)⁻¹ * ∑ k : Fin (2 ^ j), f (trigNode j k) *
        trigSmoothSampleKernel S θ x (trigNode j k) := by
  classical
  unfold trigSmoothSampleInterpolant trigSmoothSampleKernel trigSampleCoeff
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Sharp projection of the smooth sampled polynomial onto the true
asymmetric interpolation modes recovers the original interpolant whenever
the cutoff is one on those modes. -/
theorem trigSmoothSampleInterpolant_sharp_projection (j : ℕ) (S : Finset ℤ)
    (θ : ℤ → ℂ) (hS : trigModes j ⊆ S) (hθ : ∀ n ∈ trigModes j, θ n = 1)
    (f : UnitAddCircle → ℂ) :
    (fun x => ∑ n ∈ S.filter (fun n => n ∈ trigModes j),
      θ n * trigSampleCoeff j f n * AddCircle.fourier n x) = trigInterpolant j f := by
  have he : S.filter (fun n => n ∈ trigModes j) = trigModes j := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  funext x
  rw [he]
  unfold trigInterpolant
  apply Finset.sum_congr rfl
  intro n hn
  simp [hθ n hn]

/-- A fixed smooth cutoff equal to one on the unit interval and supported
in the interval of radius two. -/
noncomputable def trigSmoothCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The dyadically scaled cutoff multiplier at integer frequencies. -/
noncomputable def trigSmoothSymbol (j : ℕ) (n : ℤ) : ℂ :=
  (trigSmoothCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ)

/-- A finite interval containing the support of the scaled cutoff. -/
def trigSmoothModes (j : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)

/-- Every true interpolation frequency lies in the enlarged smooth box. -/
theorem trigModes_subset_smoothModes (j : ℕ) : trigModes j ⊆ trigSmoothModes j := by
  intro n hn
  have h := trigModes_frequency_bound j n hn
  have hi : (n.natAbs : ℤ) ≤ 2 ^ j := by exact_mod_cast h
  have hs : (2 ^ j : ℤ) ≤ 2 ^ (j + 1) := by
    rw [pow_succ]
    have hp : (0 : ℤ) ≤ 2 ^ j := by positivity
    nlinarith
  simp only [trigSmoothModes, Finset.mem_Icc]
  omega

/-- The smooth symbol is one at every true interpolation frequency. -/
theorem trigSmoothSymbol_eq_one (j : ℕ) (n : ℤ) (hn : n ∈ trigModes j) :
    trigSmoothSymbol j n = 1 := by
  have hn' := trigModes_frequency_bound j n hn
  have hb : |(n : ℝ)| ≤ (2 : ℝ) ^ j := by
    have he : |(n : ℝ)| = (n.natAbs : ℝ) := by
      calc
        |(n : ℝ)| = ((|n| : ℤ) : ℝ) := Int.cast_abs.symm
        _ = ((n.natAbs : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n).symm
        _ = (n.natAbs : ℝ) := Int.cast_natCast n.natAbs
    rw [he]
    exact_mod_cast hn'
  have hball : (n : ℝ) / (2 : ℝ) ^ j ∈ Metric.closedBall (0 : ℝ) trigSmoothCutoff.rIn := by
    change |(n : ℝ) / (2 : ℝ) ^ j - 0| ≤ 1
    rw [sub_zero, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ j)]
    exact (div_le_one (by positivity)).2 hb
  simp [trigSmoothSymbol, trigSmoothCutoff.one_of_mem_closedBall hball]

/-- This concrete dyadic smooth quadrature recovers the exact Dirichlet
interpolant after sharp mode restriction. -/
theorem trigSmoothSymbol_sharp_projection (j : ℕ) (f : UnitAddCircle → ℂ) :
    (fun x => ∑ n ∈ (trigSmoothModes j).filter (fun n => n ∈ trigModes j),
      trigSmoothSymbol j n * trigSampleCoeff j f n * AddCircle.fourier n x) = trigInterpolant j f :=
  trigSmoothSampleInterpolant_sharp_projection j _ _ (trigModes_subset_smoothModes j)
    (trigSmoothSymbol_eq_one j) f

/-- The scaled smooth symbol vanishes outside its finite frequency box. -/
theorem trigSmoothSymbol_eq_zero_outside (j : ℕ) (n : ℤ) (hn : n ∉ trigSmoothModes j) :
    trigSmoothSymbol j n = 0 := by
  have hn' : (2 ^ (j + 1) : ℤ) < n.natAbs := by
    simp only [trigSmoothModes, Finset.mem_Icc, not_and, not_le] at hn
    omega
  have hnR : (2 : ℝ) ^ (j + 1) < |(n : ℝ)| := by
    have hi : ((n.natAbs : ℤ) : ℝ) = |(n : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    rw [← hi]
    exact_mod_cast hn'
  have hfar : trigSmoothCutoff.rOut ≤ dist ((n : ℝ) / (2 : ℝ) ^ j) 0 := by
    change (2 : ℝ) ≤ |(n : ℝ) / (2 : ℝ) ^ j - 0|
    rw [sub_zero, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ j)]
    apply (le_div_iff₀ (by positivity)).2
    rw [pow_succ] at hnR
    linarith
  simp [trigSmoothSymbol, trigSmoothCutoff.zero_of_le_dist hfar]

/-- The periodic Fourier character converts subtraction of sample nodes
into multiplication by the conjugate character. -/
theorem trig_fourier_sub_point (n : ℤ) (x y : UnitAddCircle) :
    AddCircle.fourier n (x - y) =
      AddCircle.fourier n x * starRingEnd ℂ (AddCircle.fourier n y) := by
  have hadd (a b : UnitAddCircle) : AddCircle.fourier n (a + b) =
      AddCircle.fourier n a * AddCircle.fourier n b := by
    simp [AddCircle.fourier_apply, AddCircle.toCircle_add, Circle.coe_mul]
  have hneg : AddCircle.fourier n (-y) = AddCircle.fourier (-n) y := by
    simp [AddCircle.fourier_apply, smul_neg, neg_smul]
  rw [sub_eq_add_neg, hadd, hneg, AddCircle.fourier_neg]

/-- If a Schwartz Fourier symbol vanishes outside a finite integer set,
the smooth sample kernel is exactly the periodization of its inverse
Fourier kernel. -/
theorem trigSmoothSampleKernel_eq_periodization (ψ : 𝓢(ℝ, ℂ)) (S : Finset ℤ)
    (hS : ∀ n : ℤ, n ∉ S → 𝓕 (ψ : ℝ → ℂ) n = 0) (x y : ℝ) :
    trigSmoothSampleKernel S (fun n => 𝓕 (ψ : ℝ → ℂ) n)
      (x : UnitAddCircle) (y : UnitAddCircle) = ∑' k : ℤ, ψ (x - y + k) := by
  rw [SchwartzMap.tsum_eq_tsum_fourier]
  simp only [SchwartzMap.fourier_coe]
  unfold trigSmoothSampleKernel
  rw [tsum_eq_sum (s := S) (fun n hn => by rw [hS n hn, zero_mul])]
  apply Finset.sum_congr rfl
  intro n hn
  have he : ((x - y : ℝ) : UnitAddCircle) = (x : UnitAddCircle) - (y : UnitAddCircle) := by
    rfl
  rw [he, trig_fourier_sub_point]
  ring

/-- The dyadically dilated smooth frequency cutoff as a Schwartz function. -/
noncomputable def trigSmoothSymbolSchwartz (j : ℕ) : 𝓢(ℝ, ℂ) := by
  let c : ℝ := ((2 : ℝ) ^ j)⁻¹
  let h : ℝ → ℂ := fun ξ => (trigSmoothCutoff ξ : ℂ)
  have hc : HasCompactSupport h := trigSmoothCutoff.hasCompactSupport.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ (⊤ : ℕ∞) h := Complex.ofRealCLM.contDiff.comp trigSmoothCutoff.contDiff
  exact (hc.comp_smul (show c ≠ 0 by dsimp [c]; positivity)).toSchwartzMap
    (hd.comp (contDiff_const_smul c))

/-- The Schwartz cutoff has the concrete dyadic symbol as its integer values. -/
theorem trigSmoothSymbolSchwartz_apply (j : ℕ) (n : ℤ) :
    trigSmoothSymbolSchwartz j n = trigSmoothSymbol j n := by
  simp [trigSmoothSymbolSchwartz, trigSmoothSymbol, div_eq_mul_inv, mul_comm]

/-- The smooth sampling kernel equals the periodization of the inverse
Fourier transform of the actual dyadic cutoff. -/
theorem trigSmoothSymbol_kernel_periodization (j : ℕ) (x y : ℝ) :
    trigSmoothSampleKernel (trigSmoothModes j) (trigSmoothSymbol j)
      (x : UnitAddCircle) (y : UnitAddCircle) =
        ∑' k : ℤ, (𝓕⁻ (trigSmoothSymbolSchwartz j)) (x - y + k) := by
  let ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ (trigSmoothSymbolSchwartz j)
  have hψ : 𝓕 (ψ : ℝ → ℂ) = trigSmoothSymbolSchwartz j := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq (trigSmoothSymbolSchwartz j))
  have he (n : ℤ) : 𝓕 (ψ : ℝ → ℂ) n = trigSmoothSymbol j n := by
    rw [hψ]
    exact trigSmoothSymbolSchwartz_apply j n
  have hz (n : ℤ) (hn : n ∉ trigSmoothModes j) : 𝓕 (ψ : ℝ → ℂ) n = 0 := by
    rw [he]
    exact trigSmoothSymbol_eq_zero_outside j n hn
  have h := trigSmoothSampleKernel_eq_periodization ψ (trigSmoothModes j) hz x y
  simp_rw [he] at h
  exact h

/-- The inverse Fourier transform of a positive dilation on the line. -/
theorem trig_fourierInv_dilate (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕⁻ (fun ξ => f (a * ξ)) x = (a : ℂ)⁻¹ * 𝓕⁻ f (x / a) := by
  have h (ξ : ℝ) :
      𝐞 (-(ξ * (-x))) • f (a * ξ) =
        (fun η => 𝐞 (-(η * (-(x / a)))) • f η) (a * ξ) := by
    simp only
    congr 3
    field_simp
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq, Real.fourier_real_eq]
  simp_rw [h]
  change (∫ ξ : ℝ, (fun η : ℝ => 𝐞 (-(η * (-(x / a)))) • f η) (a * ξ)) = _
  have hc := Measure.integral_comp_mul_left (fun η : ℝ => 𝐞 (-(η * (-(x / a)))) • f η) a
  rw [Complex.real_smul, abs_inv, abs_of_pos ha, Complex.ofReal_inv] at hc
  exact hc

/-- The actual inverse Schwartz kernel at scale j is a dyadic dilation of
one fixed kernel. -/
theorem trigSmoothSymbol_inverse_dilate (j : ℕ) (x : ℝ) :
    (𝓕⁻ (trigSmoothSymbolSchwartz j)) x =
      ((2 : ℝ) ^ j : ℂ) * (𝓕⁻ (trigSmoothSymbolSchwartz 0)) ((2 : ℝ) ^ j * x) := by
  have hσ : (trigSmoothSymbolSchwartz j : ℝ → ℂ) = fun ξ =>
      (trigSmoothSymbolSchwartz 0) (((2 : ℝ) ^ j)⁻¹ * ξ) := by
    funext ξ
    simp [trigSmoothSymbolSchwartz]
  rw [SchwartzMap.fourierInv_coe, hσ,
    trig_fourierInv_dilate _ (by positivity : 0 < ((2 : ℝ) ^ j)⁻¹),
    ← SchwartzMap.fourierInv_coe]
  simp [div_eq_mul_inv, mul_comm]

/-- The fixed inverse kernel has polynomial decay of every integer order. -/
theorem trigSmoothSymbol_inverse_decay (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, ‖(𝓕⁻ (trigSmoothSymbolSchwartz 0)) x‖ ≤ C * (1 + |x|) ^ (-(M : ℝ)) := by
  let ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ (trigSmoothSymbolSchwartz 0)
  let C : ℝ := 2 ^ M * (Finset.Iic (M, 0)).sup (fun t => SchwartzMap.seminorm ℝ t.1 t.2) ψ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, 0))
    (k := M) (n := 0) le_rfl le_rfl ψ x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have hp : 0 < (1 + |x|) ^ M := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  apply (le_mul_inv_iff₀ hp).2
  simpa only [C, mul_comm] using h

/-- The actual level-j inverse kernel obeys a scale-uniform Schwartz decay
estimate with a constant depending only on the decay order. -/
theorem trigSmoothSymbol_inverse_dilate_decay (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ℕ) (x : ℝ), ‖(𝓕⁻ (trigSmoothSymbolSchwartz j)) x‖ ≤
      C * (2 : ℝ) ^ j * (1 + |(2 : ℝ) ^ j * x|) ^ (-(M : ℝ)) := by
  obtain ⟨C, hC, hdec⟩ := trigSmoothSymbol_inverse_decay M
  refine ⟨C, hC, fun j x => ?_⟩
  rw [trigSmoothSymbol_inverse_dilate, norm_mul, norm_pow]
  change ‖((2 : ℝ) : ℂ)‖ ^ j * ‖(𝓕⁻ (trigSmoothSymbolSchwartz 0)) ((2 : ℝ) ^ j * x)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_left (hdec ((2 : ℝ) ^ j * x)) (by positivity : 0 ≤ (2 : ℝ) ^ j)
  nlinarith

/-- The dyadic sample number together with its integer period gives a
unique integer mesh index. -/
def trigSampleMeshIndex (j : ℕ) (u : Fin (2 ^ j) × ℤ) : ℤ :=
  u.1.val + (2 ^ j : ℤ) * u.2

theorem trigSampleMeshIndex_injective (j : ℕ) : Function.Injective (trigSampleMeshIndex j) := by
  intro ⟨k, a⟩ ⟨l, b⟩ h
  have hz : ((k.val : ℤ) : ZMod (2 ^ j)) = ((l.val : ℤ) : ZMod (2 ^ j)) := by
    have hh := congrArg (fun z : ℤ => (z : ZMod (2 ^ j))) h
    have hN : (2 : ZMod (2 ^ j)) ^ j = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ j)
    simpa [trigSampleMeshIndex, hN] using hh
  have hk : k = l := trigNode_zmod_cast_injective j (by simpa using hz)
  subst l
  have hm : (2 ^ j : ℤ) * a = (2 ^ j : ℤ) * b := by
    dsimp [trigSampleMeshIndex] at h
    omega
  have ha : a = b := mul_left_cancel₀ (by positivity : (2 ^ j : ℤ) ≠ 0) hm
  subst b
  rfl

/-- The combined sum over dyadic nodes and integer period translates has
one finite bound independent of both scale and spatial shift. -/
theorem trigSampleMesh_sum_le (j : ℕ) (b : ℝ) (hb : 2 ≤ b) (x : ℝ) :
    ∑' u : Fin (2 ^ j) × ℤ,
      ENNReal.ofReal ((1 + |x - trigSampleMeshIndex j u|) ^ (-b)) ≤
        ENNReal.ofReal (4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  calc
    _ ≤ ∑' n : ℤ, ENNReal.ofReal ((1 + |x - n|) ^ (-b)) :=
      tsum_comp_le_tsum_of_injective (trigSampleMeshIndex_injective j)
        (fun n : ℤ => ENNReal.ofReal ((1 + |x - n|) ^ (-b)))
    _ = ENNReal.ofReal (∑' n : ℤ, (1 + |x - n|) ^ (-b)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
        (trig_mesh_inverse_rpow_summable b hb x)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (trig_mesh_inverse_rpow_sum_le b hb x)

/-- The combined Peetre and Schwartz weights have one uniform summable mesh
bound, with the expected bandwidth-to-mesh growth. -/
theorem trigSampleMesh_weighted_sum_le (j k M : ℕ) (a x : ℝ) (ha : 0 ≤ a)
    (hM : 2 ≤ (M : ℝ) - a) :
    ∑' u : Fin (2 ^ j) × ℤ,
      ENNReal.ofReal ((1 + (2 : ℝ) ^ k * |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ a *
        (1 + (2 : ℝ) ^ j * |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ (-(M : ℝ))) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) *
        ENNReal.ofReal (4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have hscale (u : Fin (2 ^ j) × ℤ) :
      (2 : ℝ) ^ j * |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j| =
        |(2 : ℝ) ^ j * x - (trigSampleMeshIndex j u : ℝ)| := by
    calc
      _ = |(2 : ℝ) ^ j * (x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j)| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ j by positivity)]
      _ = _ := by congr 1; field_simp
  calc
    _ ≤ ∑' u : Fin (2 ^ j) × ℤ,
        ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) *
          ENNReal.ofReal ((1 + |(2 : ℝ) ^ j * x - (trigSampleMeshIndex j u : ℝ)|) ^ (-((M : ℝ) - a))) := by
      apply ENNReal.tsum_le_tsum
      intro u
      have hh := trig_mesh_weight_times_decay j k M a
        (x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j) ha
      rw [hscale u] at hh
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [hscale u] using hh)
    _ = ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) *
        (∑' u : Fin (2 ^ j) × ℤ,
          ENNReal.ofReal ((1 + |(2 : ℝ) ^ j * x - (trigSampleMeshIndex j u : ℝ)|) ^ (-((M : ℝ) - a)))) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (trigSampleMesh_sum_le j ((M : ℝ) - a) hM ((2 : ℝ) ^ j * x)) _

/-- The periodic kernel can be summed using negative integer translates,
matching the indexing of the complete dyadic mesh. -/
theorem trigSmoothSymbol_kernel_periodization_sub (j : ℕ) (x y : ℝ) :
    trigSmoothSampleKernel (trigSmoothModes j) (trigSmoothSymbol j)
      (x : UnitAddCircle) (y : UnitAddCircle) =
        ∑' l : ℤ, (𝓕⁻ (trigSmoothSymbolSchwartz j)) (x - y - l) := by
  rw [trigSmoothSymbol_kernel_periodization]
  symm
  convert (Equiv.neg ℤ).tsum_eq
    (fun l : ℤ => (𝓕⁻ (trigSmoothSymbolSchwartz j)) (x - y + l)) using 1 <;>
    congr 1 <;> funext l <;> congr 1 <;> simp [Equiv.neg_apply, sub_eq_add_neg]

/-- The dyadic mesh index is the sample point plus its period translate. -/
theorem trigSampleMeshIndex_div (j : ℕ) (u : Fin (2 ^ j) × ℤ) :
    (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j =
      (u.1.val : ℝ) / (2 : ℝ) ^ j + u.2 := by
  simp only [trigSampleMeshIndex, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  have h : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

/-- Each sampled kernel term is controlled by a Peetre weight times a
rapidly decaying mesh weight. -/
theorem trigSmoothSymbol_sample_term_le (j k M : ℕ) (a x C : ℝ) (P : ℝ≥0∞)
    (hC : 0 ≤ C) (hdec : ∀ (j : ℕ) (x : ℝ), ‖(𝓕⁻ (trigSmoothSymbolSchwartz j)) x‖ ≤
      C * (2 : ℝ) ^ j * (1 + |(2 : ℝ) ^ j * x|) ^ (-(M : ℝ)))
    (f : UnitAddCircle → ℂ) (u : Fin (2 ^ j) × ℤ)
    (hsample : ‖f (trigNode j u.1)‖ₑ ≤ P *
      ENNReal.ofReal ((1 + (2 : ℝ) ^ k *
        |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ a)) :
    ‖f (trigNode j u.1)‖ₑ *
      ‖(𝓕⁻ (trigSmoothSymbolSchwartz j))
        (x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j)‖ₑ ≤
      P * ENNReal.ofReal (C * (2 : ℝ) ^ j) *
        ENNReal.ofReal ((1 + (2 : ℝ) ^ k *
          |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ a *
          (1 + (2 : ℝ) ^ j *
          |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ (-(M : ℝ))) := by
  let t := x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j
  have hp : ‖(𝓕⁻ (trigSmoothSymbolSchwartz j)) t‖ₑ ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ j) *
        ENNReal.ofReal ((1 + (2 : ℝ) ^ j * |t|) ^ (-(M : ℝ))) := by
    have hh := ENNReal.ofReal_le_ofReal (hdec j t)
    rw [ENNReal.ofReal_mul (mul_nonneg hC (by positivity))] at hh
    rw [← ofReal_norm]
    simpa [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ j by positivity)] using hh
  calc
    _ ≤ (P * ENNReal.ofReal ((1 + (2 : ℝ) ^ k * |t|) ^ a)) *
        (ENNReal.ofReal (C * (2 : ℝ) ^ j) *
          ENNReal.ofReal ((1 + (2 : ℝ) ^ j * |t|) ^ (-(M : ℝ)))) := mul_le_mul' hsample hp
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      ac_rfl

set_option maxHeartbeats 1000000 in
/-- The actual smooth sampled polynomial has a uniform pointwise bound
whenever the samples satisfy the indicated Peetre-type estimate. -/
theorem trigSmoothSampleInterpolant_weighted_le (j k M : ℕ) (a x C : ℝ) (P : ℝ≥0∞)
    (ha : 0 ≤ a) (hM : 2 ≤ (M : ℝ) - a) (hC : 0 ≤ C)
    (hdec : ∀ (j : ℕ) (x : ℝ), ‖(𝓕⁻ (trigSmoothSymbolSchwartz j)) x‖ ≤
      C * (2 : ℝ) ^ j * (1 + |(2 : ℝ) ^ j * x|) ^ (-(M : ℝ)))
    (f : UnitAddCircle → ℂ)
    (hsample : ∀ u : Fin (2 ^ j) × ℤ, ‖f (trigNode j u.1)‖ₑ ≤ P *
      ENNReal.ofReal ((1 + (2 : ℝ) ^ k *
        |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ a)) :
    ‖trigSmoothSampleInterpolant j (trigSmoothModes j) (trigSmoothSymbol j) f (x : UnitAddCircle)‖ₑ ≤
      P * ENNReal.ofReal C * ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) *
        ENNReal.ofReal (4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  let R : ℝ≥0∞ := (2 : ℝ≥0∞) ^ j
  let W : Fin (2 ^ j) × ℤ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ((1 + (2 : ℝ) ^ k * |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ a *
      (1 + (2 : ℝ) ^ j * |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ (-(M : ℝ)))
  have hR0 : R ≠ 0 := by dsimp [R]; positivity
  have hRt : R ≠ ∞ := by dsimp [R]; finiteness
  have hinv : ‖(2 ^ j : ℂ)⁻¹‖ₑ = R⁻¹ := by
    rw [eNorm_inv (by positivity), eNorm_pow, ← ofReal_norm]
    norm_num [R]
  have hCR : ENNReal.ofReal (C * (2 : ℝ) ^ j) = ENNReal.ofReal C * R := by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by norm_num)]
    simp [R]
  have hterm (u : Fin (2 ^ j) × ℤ) :
      ‖f (trigNode j u.1)‖ₑ *
        ‖(𝓕⁻ (trigSmoothSymbolSchwartz j))
          (x - (u.1.val : ℝ) / (2 : ℝ) ^ j - u.2)‖ₑ ≤ P * (ENNReal.ofReal C * R) * W u := by
    have hh := trigSmoothSymbol_sample_term_le j k M a x C P hC hdec f u (hsample u)
    rw [hCR] at hh
    have harg : x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j =
        x - (u.1.val : ℝ) / (2 : ℝ) ^ j - u.2 := by
      rw [trigSampleMeshIndex_div]; ring
    rw [harg] at hh
    simpa only [W, harg] using hh
  have hkernel (k' : Fin (2 ^ j)) :
      ‖f (trigNode j k') * trigSmoothSampleKernel (trigSmoothModes j) (trigSmoothSymbol j)
        (x : UnitAddCircle) (trigNode j k')‖ₑ ≤
          ∑' l : ℤ, P * (ENNReal.ofReal C * R) * W (k', l) := by
    have hk : trigSmoothSampleKernel (trigSmoothModes j) (trigSmoothSymbol j)
        (x : UnitAddCircle) (trigNode j k') =
          ∑' l : ℤ, (𝓕⁻ (trigSmoothSymbolSchwartz j)) (x - (k'.val : ℝ) / (2 : ℝ) ^ j - l) := by
      exact trigSmoothSymbol_kernel_periodization_sub j x ((k'.val : ℝ) / (2 : ℝ) ^ j)
    rw [eNorm_mul, hk]
    refine (mul_le_mul_right (eNorm_tsum_le_tsum_eNorm (f := fun l : ℤ =>
      (𝓕⁻ (trigSmoothSymbolSchwartz j)) (x - (k'.val : ℝ) / (2 : ℝ) ^ j - l))) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun l => hterm (k', l))
  rw [trigSmoothSampleInterpolant_eq_quadrature, eNorm_mul, hinv]
  calc
    _ ≤ R⁻¹ * ∑ k' : Fin (2 ^ j),
        ‖f (trigNode j k') * trigSmoothSampleKernel (trigSmoothModes j) (trigSmoothSymbol j)
          (x : UnitAddCircle) (trigNode j k')‖ₑ :=
      mul_le_mul_right (eNorm_sum_le _ _) _
    _ ≤ R⁻¹ * ∑ k' : Fin (2 ^ j), ∑' l : ℤ, P * (ENNReal.ofReal C * R) * W (k', l) := by
      exact mul_le_mul_right (Finset.sum_le_sum (fun k' _ => hkernel k')) _
    _ = R⁻¹ * (P * (ENNReal.ofReal C * R) * (∑' u, W u)) := by
      rw [← (tsum_fintype (L := .unconditional _) (fun k' : Fin (2 ^ j) =>
        ∑' l : ℤ, P * (ENNReal.ofReal C * R) * W (k', l))),
        ← ENNReal.tsum_prod, ENNReal.tsum_mul_left]
    _ ≤ R⁻¹ * (P * (ENNReal.ofReal C * R) *
        (ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) *
          ENNReal.ofReal (4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹))) := by
      exact mul_le_mul_right (mul_le_mul_right (trigSampleMesh_weighted_sum_le j k M a x ha hM) _) _
    _ = _ := by
      rw [show R⁻¹ * (P * (ENNReal.ofReal C * R) *
        (ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) *
          ENNReal.ofReal (4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹))) =
        (R * R⁻¹) * (P * ENNReal.ofReal C * ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) *
          ENNReal.ofReal (4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹)) by ac_rfl,
        ENNReal.mul_inv_cancel hR0 hRt, one_mul]

/-- The canonical point of the one-dimensional Euclidean line. -/
def trigRealLinePoint (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => x

/-- Lift a circle function periodically to the one-dimensional line. -/
def trigCircleLift (f : UnitAddCircle → ℂ) (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  f ((x 0 : ℝ) : UnitAddCircle)

theorem trigRealLinePoint_sub (x y : ℝ) :
    trigRealLinePoint x - trigRealLinePoint y = trigRealLinePoint (x - y) := rfl

theorem trigRealLinePoint_norm (x : ℝ) : ‖trigRealLinePoint x‖ = |x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [trigRealLinePoint, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Each periodic translate of each sample obeys the actual periodic Peetre
maximal estimate. -/
theorem trigSample_le_periodicPeetre (j k : ℕ) (a x : ℝ) (ha : 0 ≤ a)
    (f : UnitAddCircle → ℂ) (u : Fin (2 ^ j) × ℤ) :
    ‖f (trigNode j u.1)‖ₑ ≤
      periodicPeetre k a (trigCircleLift f) (trigRealLinePoint x) *
        ENNReal.ofReal ((1 + (2 : ℝ) ^ k *
          |x - (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j|) ^ a) := by
  let y : ℝ := (trigSampleMeshIndex j u : ℝ) / (2 : ℝ) ^ j
  have hy : (y : UnitAddCircle) = trigNode j u.1 := by
    dsimp [y]
    rw [trigSampleMeshIndex_div, AddCircle.coe_add]
    have hz : ((u.2 : ℝ) : UnitAddCircle) = 0 := by
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨u.2, by simp⟩
    simp [hz, trigNode]
  have hw : (1 + (2 : ℝ≥0∞) ^ k * ‖trigRealLinePoint x - trigRealLinePoint y‖ₑ) ^ a =
      ENNReal.ofReal ((1 + (2 : ℝ) ^ k * |x - y|) ^ a) := by
    have hb : ENNReal.ofReal (1 + (2 : ℝ) ^ k * |x - y|) =
        1 + (2 : ℝ≥0∞) ^ k * ENNReal.ofReal |x - y| := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [trigRealLinePoint_sub, ← ofReal_norm, trigRealLinePoint_norm,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) ha, hb]
  have h := eNorm_le_periodicPeetre_mul k a ha (trigCircleLift f)
    (trigRealLinePoint x) (trigRealLinePoint y)
  change ‖f (y : UnitAddCircle)‖ₑ ≤ _ at h
  rw [hy, hw] at h
  exact h

/-- The concrete smooth sampled interpolant is controlled pointwise by the
periodic Peetre maximal function, uniformly in both dyadic levels. -/
theorem trigSmoothSampleInterpolant_periodicPeetre (a : ℝ) (ha : 0 ≤ a) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ) (f : UnitAddCircle → ℂ) (x : ℝ),
      ‖trigSmoothSampleInterpolant j (trigSmoothModes j) (trigSmoothSymbol j) f (x : UnitAddCircle)‖ₑ ≤
        B * ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) *
          periodicPeetre k a (trigCircleLift f) (trigRealLinePoint x) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (a + 2)
  have hMa : 2 ≤ (M : ℝ) - a := by linarith
  obtain ⟨C, hC, hdec⟩ := trigSmoothSymbol_inverse_dilate_decay M
  let B : ℝ≥0∞ := ENNReal.ofReal C *
    ENNReal.ofReal (4 * ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹)
  refine ⟨B, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  intro j k f x
  have h := trigSmoothSampleInterpolant_weighted_le j k M a x C
    (periodicPeetre k a (trigCircleLift f) (trigRealLinePoint x)) ha hMa hC hdec f
    (fun u => trigSample_le_periodicPeetre j k a x ha f u)
  convert h using 1 <;> dsimp only [B] <;> ac_rfl

end SparseGridCertificate
