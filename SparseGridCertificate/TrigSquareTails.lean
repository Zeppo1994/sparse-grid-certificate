import SparseGridCertificate.TrigRecovery
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private noncomputable def seriesTailLevels {d : ℕ} (N : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (N + 1)).filter (fun v => ∑ i, v i < N)

private theorem mem_seriesTailLevels {d : ℕ} (N : ℕ) (v : Fin (d + 1) → ℕ) :
    v ∈ seriesTailLevels N ↔ ∑ i, v i < N := by
  constructor
  · intro hv
    exact (Finset.mem_filter.mp hv).2
  · intro hv
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, hv⟩
    apply Finset.mem_range.mpr
    have hvi : v i ≤ ∑ j, v j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

private theorem tendsto_seriesTailLevels {d : ℕ} :
    Tendsto (seriesTailLevels (d := d)) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  let M := K.sup fun v => ∑ i, v i
  filter_upwards [eventually_ge_atTop (M + 1)] with N hN v hv
  rw [mem_seriesTailLevels]
  have hsum : (∑ i, v i) ≤ M := Finset.le_sup (f := fun v => ∑ i, v i) hv
  omega

private noncomputable def seriesPieceSquare {d : ℕ} (r : ℝ)
    (u : (Fin (d + 1) → ℕ) → UnitAddTorus (Fin (d + 1)) → ℂ)
    (v : Fin (d + 1) → ℕ) (x : UnitAddTorus (Fin (d + 1))) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 : ℝ) ^ (r * (∑ i, v i : ℕ)) * ‖u v x‖) ^ 2)

private noncomputable def seriesTailSquare {d : ℕ} (r : ℝ) (N : ℕ)
    (u : (Fin (d + 1) → ℕ) → UnitAddTorus (Fin (d + 1)) → ℂ)
    (x : UnitAddTorus (Fin (d + 1))) : ℝ≥0∞ :=
  ∑' v, if N ≤ ∑ i, v i then seriesPieceSquare r u v x else 0

private theorem measurable_seriesPieceSquare {d : ℕ} (r : ℝ)
    (u : (Fin (d + 1) → ℕ) → UnitAddTorus (Fin (d + 1)) → ℂ)
    (hu : ∀ v, Continuous (u v)) (v : Fin (d + 1) → ℕ) :
    Measurable (seriesPieceSquare r u v) := by
  unfold seriesPieceSquare
  exact ((continuous_const.mul ((hu v).norm)).pow 2).measurable.ennreal_ofReal

set_option maxHeartbeats 4000000 in
private theorem seriesTailSquare_tendsto_zero {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (u : (Fin (d + 1) → ℕ) → UnitAddTorus (Fin (d + 1)) → ℂ)
    (hu : ∀ v, Continuous (u v))
    (hfinite : trigSquareNorm p r u < ∞) :
    Tendsto (fun N => (∫⁻ x, seriesTailSquare r N u x ^ (p / 2)
        ∂(volume : Measure (UnitAddTorus (Fin (d + 1))))) ^ p⁻¹) atTop (𝓝 0) := by
  let μ : Measure (UnitAddTorus (Fin (d + 1))) := volume
  let I := Fin (d + 1) → ℕ
  let w (v : I) (x : UnitAddTorus (Fin (d + 1))) := seriesPieceSquare r u v x
  let W (x : UnitAddTorus (Fin (d + 1))) := ∑' v, w v x
  let U (N : ℕ) (x : UnitAddTorus (Fin (d + 1))) :=
    ∑' v : {v : I // v ∉ seriesTailLevels N}, w v x
  have hw (v : I) : Measurable (w v) := measurable_seriesPieceSquare r u hu v
  have hW : Measurable W := Measurable.tsum hw
  have hU (N : ℕ) : Measurable (U N) :=
    Measurable.tsum (fun v : {v : I // v ∉ seriesTailLevels N} => hw v.val)
  have hfull : trigSquareNorm p r u = (∫⁻ x, W x ^ (p / 2) ∂μ) ^ p⁻¹ := by
    rfl
  have hlimit : (∫⁻ x, W x ^ (p / 2) ∂μ) ≠ ∞ := by
    intro htop
    have hfull' := hfull
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hfull'
    exact (lt_irrefl ∞) (hfull'.symm ▸ hfinite)
  have htailEq (N : ℕ) (x : UnitAddTorus (Fin (d + 1))) :
      seriesTailSquare r N u x = U N x := by
    let s : Set I := {v | v ∉ seriesTailLevels N}
    change (∑' v, if N ≤ ∑ i, v i then w v x else 0) = ∑' v : s, (fun v => w v x) v
    rw [tsum_subtype s (fun v => w v x)]
    apply tsum_congr
    intro v
    change (if N ≤ ∑ i, v i then w v x else 0) = s.indicator (fun v => w v x) v
    by_cases h : N ≤ ∑ i, v i
    · have hv : v ∉ seriesTailLevels N := by rw [mem_seriesTailLevels]; omega
      simp [s, hv, h]
    · have hv : v ∈ seriesTailLevels N := by rw [mem_seriesTailLevels]; omega
      simp [s, hv, h]
  have hHmeas : Measurable (fun x => W x ^ (p / 2)) := hW.pow_const _
  have hWfinite : ∀ᵐ x, W x ≠ ∞ := by
    filter_upwards [ae_lt_top hHmeas hlimit] with x hx
    intro htop
    have htop' : W x ^ (p / 2) = ∞ := by rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
    exact (ne_of_lt hx) htop'
  have hU_tendsto : ∀ᵐ x, Tendsto (fun N => U N x) atTop (𝓝 0) := by
    filter_upwards [hWfinite] with x hx
    have ht := ENNReal.tendsto_tsum_compl_atTop_zero hx
    change Tendsto (fun N => ∑' v : {v : I // v ∉ seriesTailLevels N}, w v.val x)
      atTop (𝓝 0)
    exact ht.comp tendsto_seriesTailLevels
  have htail_tendsto : ∀ᵐ x, Tendsto (fun N => seriesTailSquare r N u x) atTop (𝓝 0) := by
    filter_upwards [hU_tendsto] with x hx
    simpa only [htailEq] using hx
  have hpow_tendsto : ∀ᵐ x, Tendsto (fun N => seriesTailSquare r N u x ^ (p / 2)) atTop
      (𝓝 0) := by
    filter_upwards [htail_tendsto] with x hx
    have h := (ENNReal.continuous_rpow_const (y := p / 2)).tendsto 0 |>.comp hx
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h
    simpa only [Function.comp_def] using h
  have htailMeas (N : ℕ) : Measurable (seriesTailSquare r N u) := by
    convert hU N using 1
    funext x
    exact htailEq N x
  have hdom (N : ℕ) (x : UnitAddTorus (Fin (d + 1))) :
      seriesTailSquare r N u x ^ (p / 2) ≤ W x ^ (p / 2) := by
    have hsum : U N x ≤ W x := by
      change (∑' v : {v : I // v ∉ seriesTailLevels N}, w v.val x) ≤ ∑' v, w v x
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective (fun v => w v x)
    apply ENNReal.rpow_le_rpow _ (by positivity)
    rw [htailEq]
    exact hsum
  have hconv := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (fun x => W x ^ (p / 2)) (Eventually.of_forall fun N => (htailMeas N).pow_const (p / 2))
    (Eventually.of_forall fun N => Eventually.of_forall (hdom N)) hlimit
    hpow_tendsto
  rw [lintegral_zero] at hconv
  have hroot := (ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0 |>.comp hconv
  rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] at hroot
  simpa only [Function.comp_def] using hroot

/-- The high-level part of any finite weighted square function has vanishing
mixed norm when the full square function is integrable. This is the exact
same-smoothness tail statement; no smoothness loss is needed. -/
theorem trigTailSquareNorm_tendsto_zero {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (u : (Fin (d + 1) → ℕ) → UnitAddTorus (Fin (d + 1)) → ℂ)
    (hu : ∀ v, Continuous (u v))
    (hfinite : trigSquareNorm p r u < ∞) :
    Tendsto (fun N => trigTailSquareNorm p r N u) atTop (𝓝 0) := by
  simpa [trigTailSquareNorm, seriesTailSquare, seriesPieceSquare] using
    seriesTailSquare_tendsto_zero p r hp u hu hfinite

end SparseGridCertificate
