import SparseGridCertificate.SamplingGeometry
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Order.Filter.AtTopBot.Basic

namespace SparseGridCertificate

private theorem dyadicLeftEndpoint_dist_le {j : ℕ} (hj : 1 ≤ j)
    (x : UnitAddCircle) :
    dist x (dyadicLeftEndpoint j x) ≤ 1 / (2 : ℝ) ^ j := by
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
  let k : Fin (2 ^ j) := dyadicCellIndex j x
  have hr0 : 0 ≤ r := by simpa [r] using (AddCircle.equivIco (1 : ℝ) 0 x).property.1
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  have hfloor0 : 0 ≤ (2 : ℝ) ^ j * r := mul_nonneg (by positivity) hr0
  have hklo : (k.val : ℝ) ≤ (2 : ℝ) ^ j * r := by
    change (dyadicCellNumber j x : ℝ) ≤ _
    exact Nat.floor_le hfloor0
  have hkhi : (2 : ℝ) ^ j * r < (k.val : ℝ) + 1 := by
    change _ < (dyadicCellNumber j x : ℝ) + 1
    exact Nat.lt_floor_add_one _
  have hleft : (k.val : ℝ) / (2 : ℝ) ^ j ≤ r :=
    (div_le_iff₀ hp).2 (by simpa [mul_comm] using hklo)
  have hright : r < ((k.val : ℝ) + 1) / (2 : ℝ) ^ j :=
    (lt_div_iff₀ hp).2 (by simpa [mul_comm] using hkhi)
  have hsplit : ((k.val : ℝ) + 1) / (2 : ℝ) ^ j =
      (k.val : ℝ) / (2 : ℝ) ^ j + 1 / (2 : ℝ) ^ j := by ring
  have hgap0 : 0 ≤ r - (k.val : ℝ) / (2 : ℝ) ^ j := sub_nonneg.mpr hleft
  have hgap : r - (k.val : ℝ) / (2 : ℝ) ^ j < 1 / (2 : ℝ) ^ j := by
    linarith
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    cases j with
    | zero => omega
    | succ j =>
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        simp only [pow_succ]
        nlinarith
  have hhalf : 1 / (2 : ℝ) ^ j ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2)]
    norm_num
    exact hpow2
  have hsmall : |r - (k.val : ℝ) / (2 : ℝ) ^ j| ≤ (1 : ℝ) / 2 := by
    rw [abs_of_nonneg hgap0]
    exact (le_of_lt hgap).trans hhalf
  have habs : |r - (k.val : ℝ) / (2 : ℝ) ^ j| < 1 / (2 : ℝ) ^ j := by
    rw [abs_of_nonneg hgap0]
    exact hgap
  have hx : x = (r : UnitAddCircle) := by
    simpa [r] using (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)) x).symm
  have hend : dyadicLeftEndpoint j x =
      (((k.val : ℝ) / (2 : ℝ) ^ j) : UnitAddCircle) := rfl
  calc
    dist x (dyadicLeftEndpoint j x) =
        |r - (k.val : ℝ) / (2 : ℝ) ^ j| := by
      rw [hend, dist_eq_norm, hx, ← AddCircle.coe_sub]
      exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2 hsmall
    _ ≤ 1 / (2 : ℝ) ^ j := le_of_lt habs

/-- Rectangular left-endpoint interpolants of a continuous function converge
uniformly to that function as the common coordinate level tends to infinity. -/
theorem tendstoUniformly_tensorLeftEndpointInterpolant_of_continuous {d : ℕ}
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f) :
    TendstoUniformly
      (fun n => tensorLeftEndpointInterpolant (fun _ : Fin d => n + 1) f) f
      (Filter.atTop : Filter ℕ) := by
  have hUC : UniformContinuous f :=
    uniformContinuousOn_univ.mp
      (isCompact_univ.uniformContinuousOn_of_continuous hf.continuousOn)
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  obtain ⟨δ, hδ, hfδ⟩ := (Metric.uniformContinuous_iff.mp hUC ε hε)
  let ρ : ℕ → ℝ := fun n => 1 / (2 : ℝ) ^ (n + 1)
  have hpow0 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n)
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hshift : Filter.Tendsto (fun n : ℕ => n + 1)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 Filter.tendsto_id
  have hpow : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 1))
      Filter.atTop Filter.atTop := by
    simpa only [Function.comp_def] using hpow0.comp hshift
  have hρ : Filter.Tendsto ρ Filter.atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.comp hpow
    simpa [ρ, one_div, Function.comp_def] using h
  have hδeventually : ∀ᶠ n : ℕ in Filter.atTop, ρ n < δ :=
    hρ.eventually (Iio_mem_nhds hδ)
  filter_upwards [hδeventually] with n hn
  intro x
  let y : UnitAddTorus (Fin d) := fun i => dyadicLeftEndpoint (n + 1) (x i)
  have hxy : dist x y < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i
    calc
      dist (x i) (y i) ≤ ρ n := by
        simpa [ρ, y] using dyadicLeftEndpoint_dist_le (by omega) (x i)
      _ < δ := hn
  have hclose := hfδ hxy
  apply hεU
  simpa [y, tensorLeftEndpointInterpolant] using hclose

end SparseGridCertificate
