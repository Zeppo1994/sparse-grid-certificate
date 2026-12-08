import SparseGridCertificate.PeriodicPeetreAnyExponent
import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Analysis.Calculus.LineDeriv.Basic

open Filter MeasureTheory
open scoped ENNReal Topology

namespace SparseGridCertificate

variable {ι : Type*} [Fintype ι]

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-- The line derivative of a torus Fourier polynomial retains the same
frequency set and has the usual multiplier for real differentiation. -/
theorem hasLineDerivAt_periodicPolynomial (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (y v : V ι) :
    let g (z : V ι) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
    HasLineDerivAt ℝ g (∑ m ∈ S, c m *
      ((2 * Real.pi * Complex.I * ∑ i, (m i : ℂ) * (v i : ℂ)) *
        UnitAddTorus.mFourier m (Torus.quotientProj y))) y v := by
  let A (m : ι → ℤ) (z : V ι) := (2 : ℂ) * Real.pi * Complex.I * ∑ i, (m i : ℂ) * (z i : ℂ)
  have he (m : ι → ℤ) (z : V ι) :
      UnitAddTorus.mFourier m (Torus.quotientProj z) = Complex.exp (A m z) :=
    TauCeti.UnitAddTorus.mFourier_coe_apply m (fun i => z i)
  have hlin (m : ι → ℤ) (t : ℝ) : A m (y + t • v) = A m y + (t : ℂ) * A m v := by
    simp only [A, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  change HasDerivAt (fun t : ℝ => ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj (y + t • v)))
    (∑ m ∈ S, c m * (A m v * UnitAddTorus.mFourier m (Torus.quotientProj y))) 0
  simp_rw [he, hlin]
  apply HasDerivAt.fun_sum
  intro m _
  have h : HasDerivAt (fun t : ℝ => A m y + (t : ℂ) * A m v) (A m v) 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (A m v) |>.const_add (A m y)
  simpa only [Complex.ofReal_zero, zero_mul, add_zero, mul_comm (A m v)] using h.cexp.const_mul (c m)

/-- The weighted pointwise bound on a genuine line derivative of the
periodic polynomial. Its constant is independent of the bandwidth. -/
theorem periodicPolynomial_lineDeriv_le_peetre (j M L : ℕ) {a : ℝ} (ha : 0 ≤ a) (hL : a ≤ L)
    (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (hS : ∀ m ∈ S, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (j + 1))
    (x y v : V ι) :
    let g (z : V ι) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
    ‖lineDeriv ℝ g y v‖ₑ ≤
      (2 : ℝ≥0∞) ^ (M + L) * Rd.schwartzDecayConst (Rd.bandKernelS (V := V ι)) 1 (M + L) *
        Rd.peetreIntegral (V ι) M * (2 ^ j * ‖v‖ₑ) *
        (periodicPeetre j a g x * ((1 + 2 ^ j * ‖x - y‖ₑ : ℝ≥0∞) ^ a)) := by
  let g (z : V ι) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
  let b := (2 : ℝ) ^ j
  let D := (2 : ℝ≥0∞) ^ (M + L) * Rd.schwartzDecayConst (Rd.bandKernelS (V := V ι)) 1 (M + L) *
    Rd.peetreIntegral (V ι) M
  let W := (1 + 2 ^ j * ‖x - y‖ₑ : ℝ≥0∞) ^ a
  let P := periodicPeetre j a g x
  have hd := hasLineDerivAt_periodicPolynomial S c y v
  have hlim : Tendsto (fun t : ℝ => ‖t⁻¹ • (g (y + t • v) - g y)‖ₑ) (𝓝[≠] 0) (𝓝 ‖lineDeriv ℝ g y v‖ₑ) := by
    rw [hd.lineDeriv]
    exact (continuous_eNorm.tendsto _).comp hd.tendsto_slope_zero
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖b • (t • v)‖ < 1 := by
    have hc : Continuous (fun t : ℝ => ‖b • (t • v)‖) := by fun_prop
    have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖b • (t • v)‖ < 1 :=
      (hc.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const (by simp)
    exact ht.filter_mono nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [hsmall, self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with t ht ht₀
  have hne : t ≠ 0 := ht₀
  have htn : ‖t‖ₑ ≠ 0 := by simpa using hne
  have hti : ‖t⁻¹‖ₑ = ‖t‖ₑ⁻¹ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_inv, ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hne)]
  have he : ‖b • (t • v)‖ₑ = 2 ^ j * ‖t‖ₑ * ‖v‖ₑ := by
    rw [Rd.enorm_two_pow_smul, eNorm_smul, mul_assoc]
  have hsmall' : ‖b • (t • v)‖ₑ ≤ 1 := by
    simpa only [ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht.le
  have hfd := periodicPolynomial_diff_le_peetre_order j M L ha hL S c hS x y (t • v) hsmall'
  change ‖g (y + t • v) - g y‖ₑ ≤ D * ‖b • (t • v)‖ₑ * (P * W) at hfd
  rw [eNorm_smul, hti]
  calc
    _ ≤ ‖t‖ₑ⁻¹ * (D * ‖b • (t • v)‖ₑ * (P * W)) := mul_le_mul' le_rfl hfd
    _ = (‖t‖ₑ⁻¹ * ‖t‖ₑ) * (D * (2 ^ j * ‖v‖ₑ) * (P * W)) := by rw [he]; ring
    _ = _ := by rw [ENNReal.inv_mul_cancel htn eNorm_ne_top, one_mul]

end SparseGridCertificate
