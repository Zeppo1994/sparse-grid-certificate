import SparseGridCertificate.TrigSynthesis
import SparseGridCertificate.FourierShells
import SparseGridCertificate.FourierAxisBlocks

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar InnerProductSpace Topology
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 400000

private theorem torusSharpBlockCLM_apply_sum {d : ℕ} (k : Fin d → ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    torusSharpBlockCLM k f = ∑ n ∈ frequencyBox k,
      inner ℂ (mFourierLp 2 n) f • mFourierLp 2 n := by
  simp [torusSharpBlockCLM]

/-- Sharp Fourier blocks are self-adjoint on L². -/
theorem inner_torusSharpBlockCLM_selfAdjoint {d : ℕ} (k : Fin d → ℕ)
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ⟪torusSharpBlockCLM k f, g⟫_ℂ = ⟪f, torusSharpBlockCLM k g⟫_ℂ := by
  rw [torusSharpBlockCLM_apply_sum k f, torusSharpBlockCLM_apply_sum k g]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  apply Finset.sum_congr rfl
  intro n hn
  rw [inner_conj_symm]
  ring

private theorem torusSharpBlockCLM_eq_fourierBlockCLM {d : ℕ} (k : Fin d → ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    torusSharpBlockCLM k f = fourierBlockCLM 2 k f := by
  rw [fourierBlockCLM_apply]
  exact Lp.ext ((torusSharpBlockCLM_ae_eq_fourierBlock k f).trans (fourierBlockLp_ae 2 k f).symm)

/-- The L² sharp Fourier block is an orthogonal projection. -/
theorem torusSharpBlockCLM_idempotent {d : ℕ} (k : Fin d → ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    torusSharpBlockCLM k (torusSharpBlockCLM k f) = torusSharpBlockCLM k f := by
  conv_lhs => rw [torusSharpBlockCLM_apply_sum k f, map_sum]
  conv_rhs => rw [torusSharpBlockCLM_apply_sum k f]
  apply Finset.sum_congr rfl
  intro n hn
  rw [map_smul, torusSharpBlockCLM_eq_fourierBlockCLM, fourierBlockCLM_character]
  simp [hn]

/-- Regrouping the Fourier Hilbert basis by disjoint dyadic boxes gives
strong convergence of the complete sharp-block expansion in L². -/
theorem hasSum_torusSharpBlockCLM {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun k : Fin d → ℕ => torusSharpBlockCLM k f) f := by
  have h := (mFourierBasis (d := Fin d)).hasSum_repr f
  have he := ((frequencyBoxEquiv d).hasSum_iff).2 h
  apply he.sigma
  intro k
  have hh := hasSum_fintype (fun n : frequencyBox k =>
    (mFourierBasis (d := Fin d)).repr f ((frequencyBoxEquiv d) ⟨k,n⟩) •
      (mFourierBasis (d := Fin d)) ((frequencyBoxEquiv d) ⟨k,n⟩))
  convert hh using 1
  · rfl
  · rw [torusSharpBlockCLM_apply_sum, ← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [HilbertBasis.repr_apply_apply, coe_mFourierBasis]
    rfl

end
end SparseGridCertificate
