import SparseGridCertificate.FourierContinuousEmbedding
import SparseGridCertificate.TrigTensorDifferencePolynomial

open Filter MeasureTheory
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

set_option maxHeartbeats 600000 in
/-- The mixed-norm convergence of the trigonometric series implies
unconditional convergence in the uniform norm on the continuous representative. -/
theorem hasSum_trigTensorDifferenceContinuous_of_tendsto {d : ℕ} {p r : ℝ}
    (hp : 1 < p) (hr : p⁻¹ < r) (f : C(X d, ℂ))
    (h : Tendsto (fun J : Finset (Fin (d + 1) → ℕ) =>
      mixedSobolevNorm p r (⇑f - fun x => ∑ v ∈ J, trigTensorDifference v f x)) atTop (𝓝 0)) :
    HasSum (fun v => trigTensorDifferenceCLM v f) f := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  let U (J : Finset (Fin (d + 1) → ℕ)) := ∑ v ∈ J, trigTensorDifferenceCLM v f
  change Tendsto U atTop (𝓝 f)
  apply tendsto_continuousMap_of_mixedSobolevNorm_sub_tendsto_zero hp hr
  have he (J : Finset (Fin (d + 1) → ℕ)) :
      ⇑(U J) = fun x => ∑ v ∈ J, trigTensorDifference v f x := by
    funext x
    simp only [U, FunLike.coe_sum, Finset.sum_apply, trigTensorDifferenceCLM_apply, ContinuousMap.coe_mk]
  simpa only [he] using h

/-- The trigonometric interpolation residual is the series of all discarded
tensor differences, on the whole torus. -/
theorem trigSparseGrid_residual_eq_tsum_of_hasSum {d : ℕ} (f : C(X d, ℂ))
    (h : HasSum (fun v => trigTensorDifferenceCLM v f) f) (N : ℕ) (x : X d) :
    f x - trigSparseGrid N f x =
      ∑' v : {v : Fin (d + 1) → ℕ // N < ∑ i, v i},
        trigTensorDifference v.val f x := by
  let Q (v : Fin (d + 1) → ℕ) := trigTensorDifference v f x
  let J := trigIndexSet (d + 1) N
  let L : C(X d, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  have hsum : HasSum Q (f x) := by
    simpa only [Q, L, ContinuousMap.evalCLM_apply, trigTensorDifferenceCLM_apply,
      ContinuousMap.coe_mk] using h.mapL L
  have hs : (fun v => v ∉ J) = (fun v : Fin (d + 1) → ℕ => N < ∑ i, v i) := by
    funext v
    exact propext (by simp [J, mem_trigIndexSet])
  have ht := hsum.summable.sum_add_tsum_subtype_compl J
  rw [hs, hsum.tsum_eq] at ht
  exact sub_eq_of_eq_add (ht.symm.trans (add_comm _ _))

end SparseGridCertificate
