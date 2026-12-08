import SparseGridCertificate.FourierNormLimit
import SparseGridCertificate.RecoveryBounds

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

theorem tendsto_rectangularFourierLevels {d : ℕ} :
    Tendsto (fun m : ℕ => Fintype.piFinset (fun _ : Fin d => Finset.range m)) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  let m := K.sup fun k => Finset.univ.sup k
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn k hk
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_range.mpr
  have hi : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ _)
  have hK : Finset.univ.sup k ≤ m := Finset.le_sup hk
  exact ((hi.trans hK).trans_lt (Nat.lt_succ_self m)).trans_le hn

/-- A residual bound for finite sharp Fourier expansions extends to every
continuous input of finite mixed Sobolev norm. The interpolation operator
at each level must be continuous in the uniform topology. -/
theorem trigResidualBound_of_fourierLevelPolynomial {d : ℕ} {p r s : ℝ} (hp : 0 < p)
    (hr : max p⁻¹ (1 / 2) < r) {C : ℝ≥0∞}
    {T : ℕ → TorusFunctions d → TorusFunctions d}
    (Tcontinuous : ℕ → C(UnitAddTorus (Fin d), ℂ) → C(UnitAddTorus (Fin d), ℂ))
    (hT : ∀ N f, ⇑(Tcontinuous N f) = T N f)
    (hc : ∀ N, Continuous (Tcontinuous N))
    (hpoly : ∀ N K (f : C(UnitAddTorus (Fin d), ℂ)),
      let g := fourierLevelPolynomial K f
      mixedSobolevNorm p s (⇑g - T N g) ≤ C * recoveryDecay (r - s) N * mixedSobolevNorm p r g) :
    TrigResidualBoundAt p r s C T := by
  intro N f hf
  let K (m : ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range m)
  let U (g : C(UnitAddTorus (Fin d), ℂ)) := g - Tcontinuous N g
  let B := C * recoveryDecay (r - s) N * mixedSobolevNorm p r f
  have hK : Tendsto K atTop atTop := tendsto_rectangularFourierLevels
  have hf' : Tendsto (fun m => fourierLevelPolynomial (K m) f) atTop (𝓝 f) :=
    (tendsto_fourierLevelPolynomial p r hp hr f hf).comp hK
  have hU : Continuous U := continuous_id.sub (hc N)
  have hlim : Tendsto (fun m => U (fourierLevelPolynomial (K m) f)) atTop (𝓝 (U f)) :=
    (hU.tendsto f).comp hf'
  have hF (m : ℕ) : mixedSobolevNorm p s (U (fourierLevelPolynomial (K m) f)) ≤ B := by
    change mixedSobolevNorm p s (⇑(fourierLevelPolynomial (K m) f) -
      ⇑(Tcontinuous N (fourierLevelPolynomial (K m) f))) ≤ B
    rw [hT]
    exact (hpoly N (K m) f).trans (mul_le_mul_right (mixedSobolevNorm_fourierLevelPolynomial_le p r hp (K m) f) _)
  have h := mixedSobolevNorm_le_of_tendsto_continuousMap p s hp _ _ hlim B (Eventually.of_forall hF)
  change mixedSobolevNorm p s (⇑f - ⇑(Tcontinuous N f)) ≤ B at h
  rwa [hT] at h

end SparseGridCertificate
