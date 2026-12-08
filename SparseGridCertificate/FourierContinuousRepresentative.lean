import SparseGridCertificate.FourierEmbedding
import SparseGridCertificate.FourierParseval
import FunctionSpaces.Torus.LpFourierCoefficients

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- Each admissible mixed Sobolev class has its unique continuous
representative, given by a uniformly convergent Fourier series. -/
theorem existsUnique_continuousRepresentative_of_inMixedSobolev {d : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p) (hr : max p⁻¹ (1 / 2) < r)
    (f : UnitAddTorus (Fin d) → ℂ) (hf : InMixedSobolev p r f) :
    ∃! g : C(UnitAddTorus (Fin d), ℂ), (⇑g) =ᵐ[volume] f := by
  let X := UnitAddTorus (Fin d)
  let μ : Measure X := volume
  let L : C(X, ℂ) →L[ℂ] Lp ℂ (ENNReal.ofReal p) μ := ContinuousMap.toLp _ μ ℂ
  let c (n : Fin d → ℤ) := mFourierCoeff f n
  let U (n : Fin d → ℤ) : C(X, ℂ) := c n • mFourier n
  have hc : Summable c := summable_mFourierCoeff_of_mixedSobolevNorm_lt_top p r hp hr f hf.2
  have hchar (n : Fin d → ℤ) : ‖(mFourier n : C(X, ℂ))‖ = 1 := UnitAddTorus.mFourier_norm (n := n)
  have hU : Summable U := by
    apply Summable.of_norm
    simpa only [U, norm_smul, hchar, mul_one] using summable_norm_iff.mpr hc
  let g : C(X, ℂ) := ∑' n, U n
  have hL (u : C(X, ℂ)) : L u =ᵐ[μ] u := ContinuousMap.coeFn_toLp μ u
  have hg : L g = hf.1.toLp f := by
    apply Torus.eq_of_mFourierCoeff_eq
    intro n
    let T := (Torus.coeffCLM (ENNReal.ofReal p) n).comp L
    have hT (u : C(X, ℂ)) : T u = mFourierCoeff u n := Torus.mFourierCoeff_congr_ae (hL u) n
    have hT' (m : Fin d → ℤ) : T (U m) = if m = n then c m else 0 := by
      rw [map_smul, hT, Torus.mFourierCoeff_mFourier]
      split_ifs <;> simp
    rw [Torus.mFourierCoeff_congr_ae (MemLp.coeFn_toLp hf.1) n]
    change T g = c n
    simp only [g, ContinuousLinearMap.map_tsum _ hU, hT', tsum_ite_eq]
  have hae : (⇑g) =ᵐ[μ] f := (hL g).symm.trans ((congrArg (fun u : Lp ℂ (ENNReal.ofReal p) μ => (⇑u : X → ℂ)) hg).eventuallyEq.trans
    (MemLp.coeFn_toLp hf.1))
  refine ⟨g, hae, fun u hu => ?_⟩
  apply (ContinuousMap.toLp_injective (p := ENNReal.ofReal p) (𝕜 := ℂ) μ)
  apply Lp.ext
  exact (hL u).trans (hu.trans (hae.symm.trans (hL g).symm))

/-- The continuous representative belongs to the same mixed Sobolev class
and has the same mixed norm. -/
theorem continuousRepresentative_inMixedSobolev {d : ℕ} {p r : ℝ}
    {f : UnitAddTorus (Fin d) → ℂ} {g : C(UnitAddTorus (Fin d), ℂ)}
    (h : (⇑g) =ᵐ[volume] f) (hf : InMixedSobolev p r f) :
    InMixedSobolev p r g ∧ mixedSobolevNorm p r g = mixedSobolevNorm p r f := by
  have hnorm := mixedSobolevNorm_congr_ae (p := p) (r := r) h
  exact ⟨⟨hf.1.ae_eq h.symm, hnorm.trans_lt hf.2⟩, hnorm⟩

end SparseGridCertificate
