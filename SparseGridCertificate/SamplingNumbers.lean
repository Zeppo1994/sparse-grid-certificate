import SparseGridCertificate.SamplingLowerRate
import SparseGridCertificate.SamplingUpperRate

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- The order function in the paper. In `d+1` dimensions the exponent of
`log M` is `d*r`. -/
noncomputable def samplingRate (d : ℕ) (r : ℝ) (M : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.log M) ^ d / M) ^ r)

/-- The linear reconstruction by the functions multiplying the sample values. -/
noncomputable def linearRecoveryFromBasis {d M : ℕ} (p : ℝ) (sites : Fin M → UnitAddTorus (Fin d))
    (basis : Fin M → Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin d)))) :
    C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] (UnitAddTorus (Fin d) → ℂ) where
  toFun f := ∑ i, f (sites i) • (basis i : UnitAddTorus (Fin d) → ℂ)
  map_add' f g := by
    simp only [ContinuousMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

/-- Linear sampling number on the continuous representative of the mixed
Sobolev unit ball, with the reconstruction basis in the actual torus Lp space. -/
noncomputable def linearSamplingNumber (d M : ℕ) (p r : ℝ) : ℝ≥0∞ :=
  ⨅ sites : Fin M → UnitAddTorus (Fin d),
    ⨅ basis : Fin M → Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin d))),
      ⨆ f : {f : C(UnitAddTorus (Fin d), ℂ) // mixedSobolevNorm p r f ≤ 1},
        eLpNorm ((⇑f.val) - linearRecoveryFromBasis p sites basis f.val) (ENNReal.ofReal p) volume

/-- The manuscript’s lower sampling rate in all positive dimensions. -/
theorem exists_linearSamplingNumber_lower {d : ℕ} {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ M : ℕ, 0 < M →
      c * samplingRate d r M ≤ linearSamplingNumber (d + 1) M p r := by
  obtain ⟨m, hm⟩ := exists_nat_gt p
  have hm₀ : 0 < m := by exact_mod_cast (show (0 : ℝ) < m from zero_lt_one.trans_le (hp.trans hm.le))
  have hpm : p ≤ (2 * m : ℕ) := by
    refine hm.le.trans ?_
    exact_mod_cast (show m ≤ 2 * m by omega)
  let D := ((d + 1 : ℝ) ^ 2 * Real.log 2) ^ d * 4
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by unfold D; positivity
  let c₀ := (12 * Real.sqrt m)⁻¹
  have hc : 0 < c₀ := by unfold c₀; positivity
  let C := ENNReal.ofReal c₀ * ENNReal.ofReal (D⁻¹ ^ r)
  have hC : 0 < C := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hD) _)).ne'
  refine ⟨C, hC, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  intro M hM
  unfold linearSamplingNumber
  apply le_iInf
  intro sites
  apply le_iInf
  intro basis
  let nodes := Finset.univ.image sites
  have hnodes : nodes.card ≤ M := by
    exact (Finset.card_image_le (s := Finset.univ) (f := sites)).trans (by simp)
  let A := linearRecoveryFromBasis p sites basis
  have huses (f g : C(UnitAddTorus (Fin (d + 1)), ℂ)) (h : ∀ x ∈ nodes, f x = g x) : A f = A g := by
    change (∑ i, f (sites i) • (basis i : UnitAddTorus (Fin (d + 1)) → ℂ)) =
      ∑ i, g (sites i) • (basis i : UnitAddTorus (Fin (d + 1)) → ℂ)
    exact Finset.sum_congr rfl fun i _ => by rw [h _ (Finset.mem_image_of_mem sites (Finset.mem_univ _))]
  obtain ⟨f, hf, he⟩ := linear_sampling_error_lower_rate p r hp hr m hm₀ hpm M hM nodes hnodes A huses
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have heq : (Real.log M / ((d + 1 : ℝ) ^ 2 * Real.log 2)) ^ d / (4 * M) =
      D⁻¹ * ((Real.log M) ^ d / M) := by
    rw [div_pow]
    unfold D
    field_simp [show ((d + 1 : ℝ) ^ 2 * Real.log 2) ≠ 0 by positivity, hMreal.ne']
  have hrw : C * samplingRate d r M = ENNReal.ofReal c₀ *
      ENNReal.ofReal (((Real.log M / ((d + 1 : ℝ) ^ 2 * Real.log 2)) ^ d / (4 * M)) ^ r) := by
    rw [heq, Real.mul_rpow (inv_nonneg.mpr hD.le) (by positivity), ENNReal.ofReal_mul (by positivity)]
    unfold C samplingRate
    exact mul_assoc _ _ _
  rw [hrw]
  exact he.le.trans (le_iSup (fun g : {f : C(UnitAddTorus (Fin (d + 1)), ℂ) // mixedSobolevNorm p r f ≤ 1} =>
    eLpNorm (⇑g.val - A g.val) (ENNReal.ofReal p) volume) ⟨f, hf.le⟩)

end SparseGridCertificate
