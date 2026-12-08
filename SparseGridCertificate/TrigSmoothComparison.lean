import SparseGridCertificate.HaarAnalysisSmoothBlocks

open MeasureTheory UnitAddTorus FourierTransform
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1000000

/-- A smooth rectangular block sees exactly the 2^d adjacent sharp boxes. -/
theorem torusMixedSmoothBlock_eq_adjacent {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    torusMixedSmoothBlock hp j f =
      ∑ e : Fin (d + 1) → Fin 2,
        torusMixedSmoothBlock hp j (fourierBlockLp p (j + fun i => (e i : ℕ)) f) := by
  apply Torus.eq_of_mFourierCoeff_eq
  intro n
  rw [mFourierCoeff_torusMixedSmoothBlock]
  change _ = Torus.coeffCLM p n (∑ e : Fin (d + 1) → Fin 2,
    torusMixedSmoothBlock hp j (fourierBlockLp p (j + fun i => (e i : ℕ)) f))
  rw [map_sum]
  simp only [Torus.coeffCLM_apply, mFourierCoeff_torusMixedSmoothBlock, mFourierCoeff_fourierBlockLp]
  by_cases hz : (∏ i, circleSmoothSymbol (j i) (n i)) = 0
  · simp [hz]
  · have hn (i : Fin (d + 1)) : circleSmoothSymbol (j i) (n i) ≠ 0 := by
      intro hzero
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    have hb (i : Fin (d + 1)) : frequencyLevel (n i) = j i ∨ frequencyLevel (n i) = j i + 1 := by
      have h := smoothSharpFrequency_overlap (j i) (frequencyLevel (n i)) (n i)
        (mem_frequencyBand_frequencyLevel (n i)) (hn i)
      omega
    let e : Fin (d + 1) → Fin 2 := fun i => if frequencyLevel (n i) = j i then 0 else 1
    have he (i : Fin (d + 1)) : frequencyLevel (n i) = j i + (e i : ℕ) := by
      rcases hb i with h | h
      · simp [e, h]
      · have hh : frequencyLevel (n i) ≠ j i := by omega
        simp [e, hh, h]
    have hebox : n ∈ frequencyBox (j + fun i => (e i : ℕ)) := by
      apply Fintype.mem_piFinset.mpr
      intro i
      change n i ∈ frequencyBand (j i + (e i : ℕ))
      rw [← he i]
      exact mem_frequencyBand_frequencyLevel (n i)
    have hunique (a : Fin (d + 1) → Fin 2) (ha : n ∈ frequencyBox (j + fun i => (a i : ℕ))) : a = e := by
      funext i
      have hh := frequencyLevel_eq_of_mem_frequencyBand (Fintype.mem_piFinset.mp ha i)
      have hn' := he i
      have : (a i : ℕ) = (e i : ℕ) := by
        change frequencyLevel (n i) = j i + (a i : ℕ) at hh
        omega
      exact Fin.ext this
    rw [Finset.sum_eq_single e]
    · simp [hebox]
    · intro a ha hne
      have ha' : n ∉ frequencyBox (j + fun i => (a i : ℕ)) := fun h => hne (hunique a h)
      simp [ha']
    · simp
/-- Finite sum of sharp blocks which can contribute to one smooth block. -/
def smoothAdjacentInput {d : ℕ} {p : ℝ≥0∞}
    (j : Fin (d + 1) → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :=
  ∑ e : Fin (d + 1) → Fin 2, fourierBlockLp p (j + fun i => (e i : ℕ)) f

/-- The smooth block depends only on the sum of its adjacent sharp blocks. -/
theorem torusMixedSmoothBlock_adjacentInput {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    torusMixedSmoothBlock hp j (smoothAdjacentInput j f) = torusMixedSmoothBlock hp j f := by
  rw [smoothAdjacentInput, map_sum, ← torusMixedSmoothBlock_eq_adjacent]

/-- Adjacent sharp-block sums are pointwise bounded in ℓ² with monotone weights. -/
theorem smoothAdjacentInput_weighted_square_ae {d : ℕ} {p : ℝ≥0∞}
    (w : (Fin (d + 1) → ℕ) → ℝ≥0∞)
    (hw : ∀ k e, w k ≤ w (k + e))
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))),
      ENNReal.lqNorm 2 (fun j => w j * ‖smoothAdjacentInput j f x‖ₑ) ≤
        (2 : ℝ≥0∞) ^ (d + 1) * ENNReal.lqNorm 2 (fun k => w k * ‖fourierBlockLp p k f x‖ₑ) := by
  filter_upwards [ae_all_iff.2 (fun j : Fin (d + 1) → ℕ =>
    Lp.coeFn_finsetSum Finset.univ (fun e : Fin (d + 1) → Fin 2 => fourierBlockLp p (j + fun i => (e i : ℕ)) f))] with x hx
  refine (ENNReal.lqNorm_mono (q := 2) (fun j => ?_)).trans
    (lqNorm_two_weighted_sum_adjacent_levels_le w (fun k => ‖fourierBlockLp p k f x‖ₑ) hw)
  change w j * ‖smoothAdjacentInput j f x‖ₑ ≤
    w j * ∑ e : Fin (d + 1) → Fin 2, ‖fourierBlockLp p (j + fun i => (e i : ℕ)) f x‖ₑ
  apply mul_le_mul_right _ (w j)
  change ‖(∑ e : Fin (d + 1) → Fin 2, fourierBlockLp p (j + fun i => (e i : ℕ)) f) x‖ₑ ≤ _
  rw [hx j, Finset.sum_apply]
  exact eNorm_sum_le _ _

/-- A smooth tensor-product square is bounded by the sharp square at every
finite nondecreasing coordinatewise weight. -/
theorem exists_torusMixedSmoothBlock_weighted_le_sharp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {d : ℕ}
      (w : (Fin (d + 1) → ℕ) → ℝ≥0∞) (hw : ∀ k e, w k ≤ w (k + e))
      (hwfin : ∀ k, w k ≠ ∞)
      (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => w j * ‖torusMixedSmoothBlock hp j f x‖ₑ)) p volume ≤
        (B * 2) ^ (d + 1) * eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => w k * ‖fourierBlockLp p k f x‖ₑ)) p volume := by
  obtain ⟨B, hB, hvec⟩ := periodicMixedLpBlocks_vector_le hp1 hp
  refine ⟨B, hB, ?_⟩
  intro d w hw hwfin f
  let G (j : Fin (d + 1) → ℕ) := ((w j).toReal : ℂ) • smoothAdjacentInput j f
  let S (x : UnitAddTorus (Fin (d + 1))) := ENNReal.lqNorm 2 (fun j => w j * ‖smoothAdjacentInput j f x‖ₑ)
  let U (x : UnitAddTorus (Fin (d + 1))) := ENNReal.lqNorm 2 (fun k => w k * ‖fourierBlockLp p k f x‖ₑ)
  have hew (j : Fin (d + 1) → ℕ) : ‖((w j).toReal : ℂ)‖ₑ = w j := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hwfin j)]
  have hG : (fun x => ENNReal.lqNorm 2 (fun j => ‖G j x‖ₑ)) =ᵐ[volume] S := by
    filter_upwards [ae_all_iff.2 (fun j : Fin (d + 1) → ℕ =>
      Lp.coeFn_smul ((w j).toReal : ℂ) (smoothAdjacentInput j f))] with x hx
    apply congrArg (ENNReal.lqNorm 2)
    funext j
    change ‖(((w j).toReal : ℂ) • smoothAdjacentInput j f) x‖ₑ = _
    rw [hx j]
    simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, hew]
  have hT : (fun x => ENNReal.lqNorm 2 (fun j => ‖torusMixedSmoothBlock hp j (G j) x‖ₑ)) =ᵐ[volume]
      (fun x => ENNReal.lqNorm 2 (fun j => w j * ‖torusMixedSmoothBlock hp j f x‖ₑ)) := by
    filter_upwards [ae_all_iff.2 (fun j : Fin (d + 1) → ℕ =>
      Lp.coeFn_smul ((w j).toReal : ℂ) (torusMixedSmoothBlock hp j f))] with x hx
    apply congrArg (ENNReal.lqNorm 2)
    funext j
    have he : torusMixedSmoothBlock hp j (G j) = ((w j).toReal : ℂ) • torusMixedSmoothBlock hp j f := by
      change torusMixedSmoothBlock hp j (((w j).toReal : ℂ) • smoothAdjacentInput j f) = _
      rw [map_smul, torusMixedSmoothBlock_adjacentInput]
    rw [he, hx j]
    simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, hew]
  have hS : AEMeasurable S volume := aemeasurable_lqNorm_comp
    (fun j : Fin (d + 1) → ℕ => ((Lp.aestronglyMeasurable (smoothAdjacentInput j f)).eNorm).const_mul (w j)) 2
  have hbound := eLpNorm_mono_eNorm_ae (p := p) (g := fun x => (2 : ℝ≥0∞) ^ (d + 1) * U x)
    hS.aestronglyMeasurable ((smoothAdjacentInput_weighted_square_ae w hw f).mono
      (fun x hx => by simpa only [eNorm_eq_self] using hx))
  rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp1)] at hbound
  have h := hvec G
  change eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖torusMixedSmoothBlock hp j (G j) x‖ₑ)) p volume ≤ _ at h
  rw [eLpNorm_congr_ae hT, eLpNorm_congr_ae hG] at h
  exact h.trans ((mul_le_mul_right hbound (B ^ (d + 1))).trans_eq (by rw [mul_pow, mul_assoc]))

/-- The manuscript's dyadic mixed weight is coordinatewise nondecreasing
for nonnegative smoothness. -/
theorem mixedWeight_mono_levels {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (k e : Fin d → ℕ) : Rd.mixedWeight r k ≤ Rd.mixedWeight r (k + e) := by
  rw [trig_mixedWeight_eq_ofReal, trig_mixedWeight_eq_ofReal]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  apply mul_le_mul_of_nonneg_left _ hr
  exact_mod_cast (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Nat.le_add_right (k i) (e i)))

/-- The genuine periodic product smooth square is controlled by the sharp
mixed Sobolev norm throughout the manuscript range of nonnegative smoothness. -/
theorem exists_torusMixedSmoothSquare_le_mixedSobolevNorm {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {d : ℕ} (r : ℝ) (hr : 0 ≤ r)
      (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j *
        ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f x‖ₑ)) (ENNReal.ofReal p) volume ≤
        (B * 2) ^ (d + 1) * mixedSobolevNorm p r f := by
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by simpa using hp
  obtain ⟨B, hB, h⟩ := exists_torusMixedSmoothBlock_weighted_le_sharp hp1 ENNReal.ofReal_ne_top
  refine ⟨B, hB, ?_⟩
  intro d r hr f
  have hsharp : eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ =>
      Rd.mixedWeight r k * ‖fourierBlockLp (ENNReal.ofReal p) k f x‖ₑ)) (ENNReal.ofReal p) volume =
      mixedSobolevNorm p r f := by
    rw [← trigSquareNorm_fourierBlock p r f,
      trigSquareNorm_eq_vectorLp p r (zero_lt_one.trans hp) (fun k => fourierBlock k f)
        (fun k => (continuous_fourierBlock k f).measurable)]
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.2 (fun k : Fin (d + 1) → ℕ => fourierBlockLp_ae (ENNReal.ofReal p) k f)] with x hx
    exact congrArg (ENNReal.lqNorm 2) (funext fun k => by rw [hx k])
  rw [← hsharp]
  exact h (Rd.mixedWeight r) (fun k e => mixedWeight_mono_levels hr k e) (Rd.mixedWeight_ne_top r) f


end
end SparseGridCertificate
