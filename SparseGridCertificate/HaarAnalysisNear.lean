import SparseGridCertificate.HaarAnalysisOverlapFinal
import SparseGridCertificate.NearPairWeights
import SparseGridCertificate.Sampling
import SparseGridCertificate.TrigSynthesis

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

/-- The Haar tensor index in coordinate order. -/
def haarIndexToLevel (u : ℕ × ℕ) : Fin 2 → ℕ := ![u.2, u.1]

/-- The weight assigned to a sampling level in the near-pair argument. -/
def nearSamplingWeight (r : ℝ) (N : ℕ) (v : Fin 2 → ℕ) : ℝ :=
  (2 : ℝ) ^ (-2 * r * (((∑ i, v i) - N : ℕ) : ℝ))

/-- The near-pair overlap weights are uniformly summable, independently of
all finite choices of sampling and Haar levels. -/
theorem nearSamplingWeight_overlap_le {N : ℕ} {r : ℝ} (hr : 0 < r) (n : ℕ)
    (v : Fin n → (Fin 2 → ℕ)) (hv : Function.Injective v)
    (U : Fin n → Finset (ℕ × ℕ))
    (horder : ∀ i u, u ∈ U i → ∀ a, haarIndexToLevel u a ≤ v i a)
    (hnear : ∀ i u, u ∈ U i → ¬ IsFarPair N (haarIndexToLevel u) (v i))
    (u : ℕ × ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), nearSamplingWeight r N (v i)) ≤
      ((1 - (2 : ℝ) ^ (-(r / ((2 : ℝ) * (2 + 1)))))⁻¹) ^ 2 := by
  let t := Finset.univ.filter (fun i => u ∈ U i)
  let s := t.image v
  have horder' : ∀ z ∈ s, ∀ a, haarIndexToLevel u a ≤ z a := by
    intro z hz a
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact horder i u (Finset.mem_filter.mp hi).2 a
  have hnear' : ∀ z ∈ s, ¬ IsFarPair N (haarIndexToLevel u) z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hnear i u (Finset.mem_filter.mp hi).2
  have h := nearPair_weight_sum_le (d := 2) (N := N) (by norm_num) hr
    (haarIndexToLevel u) s horder' hnear'
  change (∑ z ∈ s, nearSamplingWeight r N z) ≤
    ((1 - (2 : ℝ) ^ (-(r / ((2 : ℝ) * (2 + 1)))))⁻¹) ^ 2 at h
  rw [show (∑ z ∈ s, nearSamplingWeight r N z) =
      ∑ i ∈ t, nearSamplingWeight r N (v i) from
        Finset.sum_image (fun _ _ _ _ h => hv h)] at h
  exact h


/-- The selected actual sampling pieces, represented as Lp classes. -/
def nearSamplingLp {p : ℝ≥0∞} (f : UnitAddTorus (Fin 2) → ℂ)
    (v : Fin 2 → ℕ) (hf : MemLp (tensorSamplingPiece2 (v 0) (v 1) f) p volume) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin 2))) := hf.toLp _

/-- The near-pair Haar correction for any finite injective family of actual
sampling pieces obeys the weighted square-function bound, with a constant
depending only on p and r. -/
theorem exists_nearSamplingFamily_weighted_bound {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N n : ℕ) (v : Fin n → (Fin 2 → ℕ)), Function.Injective v →
      ∀ (U : Fin n → Finset (ℕ × ℕ)),
      (∀ i u, u ∈ U i → ∀ a, haarIndexToLevel u a ≤ v i a) →
      (∀ i u, u ∈ U i → ¬ IsFarPair N (haarIndexToLevel u) (v i)) →
      ∀ (f : UnitAddTorus (Fin 2) → ℂ)
        (hf : ∀ i, MemLp (tensorSamplingPiece2 (v i 0) (v i 1) f) (ENNReal.ofReal p) volume),
      eLpNorm (tensorHaarFamily ENNReal.ofReal_ne_top Finset.univ U
        (fun i => torusToSquareLp (nearSamplingLp f (v i) (hf i)))) (ENNReal.ofReal p)
          ((volume : Measure I).prod (volume : Measure I)) ≤
        C * eLpNorm (fun z => Real.sqrt (∑ i : Fin n,
          ‖tensorSamplingPiece2 (v i 0) (v i 1) f z‖ ^ 2 / nearSamplingWeight r N (v i)))
            (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
  obtain ⟨C, hC, hbound⟩ := exists_torusHaarFamily_overlap_constant (𝕜 := ℂ) hp1 ENNReal.ofReal_ne_top
  let B : ℝ := ((1 - (2 : ℝ) ^ (-(r / ((2 : ℝ) * (2 + 1)))))⁻¹) ^ 2
  refine ⟨C * ENNReal.ofReal (Real.sqrt B), ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, ?_⟩
  intro N n v hv U horder hnear f hf
  have hw (i : Fin n) : 0 < nearSamplingWeight r N (v i) := by
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hov : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => u ∈ U i), nearSamplingWeight r N (v i) ≤ B :=
    nearSamplingWeight_overlap_le hr n v hv U horder hnear
  let g : Fin n → Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin 2))) :=
    fun i => nearSamplingLp f (v i) (hf i)
  have h := hbound n U (fun i => nearSamplingWeight r N (v i)) hw g B (sq_nonneg _) hov
  have he : (fun z => Real.sqrt (∑ i : Fin n, ‖g i z‖ ^ 2 / nearSamplingWeight r N (v i))) =ᵐ[volume]
      fun z => Real.sqrt (∑ i : Fin n,
        ‖tensorSamplingPiece2 (v i 0) (v i 1) f z‖ ^ 2 / nearSamplingWeight r N (v i)) := by
    filter_upwards [ae_all_iff.2 fun i : Fin n => (hf i).coeFn_toLp] with z hz
    simp only [g, nearSamplingLp, hz]
  rw [eLpNorm_congr_ae he] at h
  exact h


/-- The reciprocal near weight factors into the universal decay and the
Sobolev dyadic weight. -/
theorem nearSamplingWeight_inv_factor (r : ℝ) (N : ℕ) (v : Fin 2 → ℕ)
    (hN : N ≤ ∑ i, v i) :
    (nearSamplingWeight r N v)⁻¹ =
      ((2 : ℝ) ^ (-r * N) * (2 : ℝ) ^ (r * (∑ i, v i : ℕ))) ^ 2 := by
  unfold nearSamplingWeight
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [Nat.cast_sub hN]
  ring


/-- The selected near-weighted square energy is bounded pointwise by the
full mixed-smoothness sampling square function, with decay `2^(-r N)`. -/
theorem nearSamplingWeightedSquare_pointwise (r : ℝ) (N n : ℕ)
    (v : Fin n → (Fin 2 → ℕ)) (hv : Function.Injective v)
    (hN : ∀ i, N ≤ ∑ a, v i a) (u : (Fin 2 → ℕ) → UnitAddTorus (Fin 2) → ℂ)
    (x : UnitAddTorus (Fin 2)) :
    ENNReal.ofReal (Real.sqrt (∑ i : Fin n, ‖u (v i) x‖ ^ 2 / nearSamplingWeight r N (v i))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) *
        ENNReal.lqNorm 2 (fun z => Rd.mixedWeight r z * ‖u z x‖ₑ) := by
  let A : ℝ := (2 : ℝ) ^ (-r * N)
  let T : (Fin 2 → ℕ) → ℝ := fun z => (2 : ℝ) ^ (r * (∑ a, z a : ℕ)) * ‖u z x‖
  have hA : 0 ≤ A := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hT (z : Fin 2 → ℕ) : 0 ≤ T z := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)
  have hsum : (∑ i : Fin n, ‖u (v i) x‖ ^ 2 / nearSamplingWeight r N (v i)) =
      A ^ 2 * ∑ i : Fin n, T (v i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_eq_mul_inv, nearSamplingWeight_inv_factor r N (v i) (hN i)]
    dsimp [A, T]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA, ENNReal.ofReal_mul hA]
  gcongr
  have hfinite : ENNReal.ofReal (Real.sqrt (∑ i : Fin n, T (v i) ^ 2)) =
      (∑ i : Fin n, ENNReal.ofReal (T (v i) ^ 2)) ^ (2⁻¹ : ℝ) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
    simp [Real.sqrt_eq_rpow, one_div]
  rw [hfinite, ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  have hsum' : (∑ i : Fin n, ENNReal.ofReal (T (v i) ^ 2)) =
      ∑ z ∈ Finset.univ.image v, ENNReal.ofReal (T z ^ 2) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hv h)]
  rw [hsum']
  calc
    _ ≤ ∑' z : Fin 2 → ℕ, ENNReal.ofReal (T z ^ 2) := sum_le_tsum _
    _ = _ := by
      apply tsum_congr
      intro z
      rw [trig_mixedWeight_eq_ofReal, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (hT z)]


/-- The selected finite near-weighted square norm is controlled by the full
weighted sampling sequence norm with the `2^(-r N)` factor. -/
theorem nearSamplingWeightedSquare_eLpNorm_le {p : ℝ≥0∞} (hp : 0 < p) (r : ℝ) (N n : ℕ)
    (v : Fin n → (Fin 2 → ℕ)) (hv : Function.Injective v)
    (hN : ∀ i, N ≤ ∑ a, v i a) (u : (Fin 2 → ℕ) → UnitAddTorus (Fin 2) → ℂ)
    (hu : ∀ i, Measurable (u (v i))) :
    eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ‖u (v i) x‖ ^ 2 / nearSamplingWeight r N (v i))) p volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun z => Rd.mixedWeight r z * ‖u z x‖ₑ)) p volume := by
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (∑ i : Fin n,
      ‖u (v i) x‖ ^ 2 / nearSamplingWeight r N (v i))) volume := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun i _ => ((hu i).norm.pow_const 2).div measurable_const
  have h := eLpNorm_mono_eNorm_ae (p := p)
    (g := fun x => ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) *
      ENNReal.lqNorm 2 (fun z => Rd.mixedWeight r z * ‖u z x‖ₑ)) hm
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self] using
        nearSamplingWeightedSquare_pointwise r N n v hv hN u x)
  rw [eLpNorm_const_mul_ennreal_of_pos hp] at h
  exact h

/-- The finite near correction of actual tensor sampling pieces has the
manuscript's `2^(-r N)` decay against the full weighted vector square norm. -/
theorem exists_nearSamplingFamily_vector_bound {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N n : ℕ) (v : Fin n → (Fin 2 → ℕ)), Function.Injective v →
      (∀ i, N ≤ ∑ a, v i a) → ∀ (U : Fin n → Finset (ℕ × ℕ)),
      (∀ i u, u ∈ U i → ∀ a, haarIndexToLevel u a ≤ v i a) →
      (∀ i u, u ∈ U i → ¬ IsFarPair N (haarIndexToLevel u) (v i)) →
      ∀ (f : UnitAddTorus (Fin 2) → ℂ)
        (hf : ∀ i, MemLp (tensorSamplingPiece2 (v i 0) (v i 1) f) (ENNReal.ofReal p) volume),
      (∀ i, Measurable (tensorSamplingPiece2 (v i 0) (v i 1) f)) →
      eLpNorm (tensorHaarFamily ENNReal.ofReal_ne_top Finset.univ U
        (fun i => torusToSquareLp (nearSamplingLp f (v i) (hf i)))) (ENNReal.ofReal p)
          ((volume : Measure I).prod (volume : Measure I)) ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) *
          eLpNorm (fun x => ENNReal.lqNorm 2 (fun z : Fin 2 → ℕ => Rd.mixedWeight r z *
            ‖tensorSamplingPiece2 (z 0) (z 1) f x‖ₑ)) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbound⟩ := exists_nearSamplingFamily_weighted_bound (p := p) (r := r) hp hr
  refine ⟨C, hC, ?_⟩
  intro N n v hv hN U horder hnear f hf hmeas
  have h := hbound N n v hv U horder hnear f hf
  have hseq := nearSamplingWeightedSquare_eLpNorm_le (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp))
    r N n v hv hN (fun z => tensorSamplingPiece2 (z 0) (z 1) f) hmeas
  exact h.trans ((mul_le_mul_right hseq C).trans_eq (by ring))

end
end SparseGridCertificate
