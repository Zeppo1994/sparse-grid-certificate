import TauCeti.Analysis.Fourier.Fejer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

open MeasureTheory
open scoped Real

namespace SparseGridCertificate

/-- The order-`N` de la Vallée Poussin kernel on the unit circle. -/
noncomputable def valleePoussinKernel (N : ℕ) (x : UnitAddCircle) : ℂ :=
  2 * TauCeti.fejerKernel (2 * N) x - TauCeti.fejerKernel N x

/-- This reproducing kernel has coefficient one on every frequency
of magnitude at most `N`. -/
theorem valleePoussinKernel_fourierCoeff_eq_one {N : ℕ} (hN : 0 < N) (k : ℤ)
    (hk : k.natAbs ≤ N) : AddCircle.fourierCoeff (valleePoussinKernel N) k = 1 := by
  let F (M : ℕ) (x : UnitAddCircle) : ℂ := TauCeti.fejerKernel M x
  have hF (M : ℕ) : Continuous (F M) :=
    Complex.continuous_ofReal.comp (TauCeti.continuous_fejerKernel M)
  have HI (M : ℕ) : Integrable (F M) AddCircle.haarAddCircle :=
    (hF M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcast : ∀ M, AddCircle.fourierCoeff (F M) k = ((M - k.natAbs : ℕ) : ℂ) / M :=
    fun M => TauCeti.fourierCoeff_fejerKernel M k
  change AddCircle.fourierCoeff ((fun x => (2 : ℂ) * F (2 * N) x) + (-F N)) k = _
  rw [AddCircle.fourierCoeff_add ((HI _).const_mul _) ((HI _).neg)]
  simp only [Pi.add_apply]
  rw [AddCircle.fourierCoeff_const_mul]
  have hneg : AddCircle.fourierCoeff (-F N) k = -AddCircle.fourierCoeff (F N) k := by
    change AddCircle.fourierCoeff (fun x => -F N x) k = _
    simp only [AddCircle.fourierCoeff, smul_neg, integral_neg]
  rw [hneg, hcast, hcast, Nat.cast_sub (show k.natAbs ≤ 2 * N by omega), Nat.cast_sub hk]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp
  ring

/-- The chord for the first Fourier mode controls unit-circle distance. -/
theorem four_mul_norm_le_first_mode_chord (x : UnitAddCircle) :
    4 * ‖x‖ ≤ ‖AddCircle.fourier 1 x - 1‖ := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    let t : ℝ := y - round y
    have hexp : AddCircle.fourier 1 (y : UnitAddCircle) = Complex.exp (Complex.I * (2 * π * t : ℝ)) := by
      rw [AddCircle.fourier_coe_apply]
      have he : 2 * π * Complex.I * (1 : ℤ) * y / (1 : ℝ) =
          Complex.I * (2 * π * t : ℝ) + ((round y : ℤ) : ℂ) * (2 * π * Complex.I) := by
        dsimp [t]
        push_cast
        ring
      rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one, UnitAddCircle.norm_eq]
    change 4 * |t| ≤ ‖2 * Real.sin ((2 * π * t) / 2)‖
    have ht : |t| ≤ 1 / 2 := abs_sub_round y
    have hsin := Real.mul_abs_le_abs_sin
      (x := π * t) (by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le])
    rw [show (2 * π * t) / 2 = π * t by ring, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hsin
    linarith

theorem fejerKernel_le_order (N : ℕ) (x : UnitAddCircle) :
    TauCeti.fejerKernel N x ≤ (N : ℝ) := by
  cases eq_or_ne N 0 with
  | inl h => simp [h]
  | inr h =>
    have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hf : ‖∑ j ∈ Finset.range N, AddCircle.fourier (j : ℤ) x‖ ≤ N := by
      apply (norm_sum_le _ _).trans
      simp [AddCircle.fourier_apply, Circle.norm_coe]
    unfold TauCeti.fejerKernel
    calc
      _ ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf _) (by positivity)
      _ = _ := by field_simp

/-- Uniform Fejér decay, in the form needed for periodic Peetre estimates. -/
theorem fejerKernel_decay {N : ℕ} (hN : 0 < N) (x : UnitAddCircle) :
    TauCeti.fejerKernel N x ≤ 4 * (N : ℝ) / (1 + (N : ℝ) * ‖x‖) ^ 2 := by
  let volumeScale := (N : ℝ)
  let t := ‖x‖
  have hn : 0 < volumeScale := by dsimp [volumeScale]; exact_mod_cast hN
  have ht : 0 ≤ t := norm_nonneg _
  have hb : 0 ≤ volumeScale * t := mul_nonneg hn.le ht
  change TauCeti.fejerKernel N x ≤ 4 * volumeScale / (1 + volumeScale * t) ^ 2
  by_cases hs : volumeScale * t ≤ 1
  · have hsq : (1 + volumeScale * t) ^ 2 ≤ 4 := by nlinarith
    exact (fejerKernel_le_order N x).trans ((le_div_iff₀ (by positivity)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hsq hn.le]))
  · have ht' : 0 < t := by
      by_contra!
      have hz : t = 0 := le_antisymm this ht
      simp [hz] at hs
    have hx : AddCircle.fourier 1 x ≠ 1 := by
      intro hx
      have hh := four_mul_norm_le_first_mode_chord x
      rw [hx, sub_self, norm_zero] at hh
      change 4 * t ≤ 0 at hh
      linarith
    have hchord : (4 * t) ^ 2 ≤ ‖AddCircle.fourier 1 x - 1‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (four_mul_norm_le_first_mode_chord x) _
    have hf : TauCeti.fejerKernel N x ≤ (4 / volumeScale) / (4 * t) ^ 2 :=
      (TauCeti.fejerKernel_le N x hx).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hchord)
    have hsq : (1 + volumeScale * t) ^ 2 ≤ (2 * volumeScale * t) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    refine hf.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn).mpr
    calc
      _ ≤ 4 * (2 * volumeScale * t) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ _ := by
        have hnn : 0 ≤ (volumeScale * t) ^ 2 := sq_nonneg _
        nlinarith [hnn]

theorem continuous_valleePoussinKernel (N : ℕ) : Continuous (valleePoussinKernel N) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp
    (TauCeti.continuous_fejerKernel (2 * N)))).sub
    (Complex.continuous_ofReal.comp (TauCeti.continuous_fejerKernel N))

theorem valleePoussinKernel_decay {N : ℕ} (hN : 0 < N) (x : UnitAddCircle) :
    ‖valleePoussinKernel N x‖ ≤ 20 * (N : ℝ) / (1 + (N : ℝ) * ‖x‖) ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := fejerKernel_decay (N := 2 * N) (by positivity) x
  have h1 := fejerKernel_decay hN x
  have hmono : (1 + (N : ℝ) * ‖x‖) ^ 2 ≤ (1 + 2 * (N : ℝ) * ‖x‖) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hn.le (norm_nonneg x)]) _
  have h2' : TauCeti.fejerKernel (2 * N) x ≤
      (8 * N : ℝ) / (1 + (N : ℝ) * ‖x‖) ^ 2 := by
    apply h2.trans
    push_cast
    rw [show (4 : ℝ) * (2 * N) = 8 * N by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmono
  unfold valleePoussinKernel
  calc
    _ ≤ ‖(2 : ℂ) * TauCeti.fejerKernel (2 * N) x‖ + ‖(TauCeti.fejerKernel N x : ℂ)‖ :=
      norm_sub_le _ _
    _ = 2 * TauCeti.fejerKernel (2 * N) x + TauCeti.fejerKernel N x := by
      simp [norm_mul, Complex.norm_real, abs_of_nonneg (TauCeti.fejerKernel_nonneg _ _)]
    _ ≤ 2 * ((8 * N : ℝ) / (1 + (N : ℝ) * ‖x‖) ^ 2) +
        4 * (N : ℝ) / (1 + (N : ℝ) * ‖x‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- An absolutely integrable periodic reproducing kernel acts as the
identity on all frequencies in the dyadic bandwidth. -/
theorem valleePoussinKernel_reproduces_fourier {N : ℕ} (hN : 0 < N) (n : ℤ)
    (hn : n.natAbs ≤ N) (x : UnitAddCircle) :
    (∫ y, valleePoussinKernel N y * AddCircle.fourier n (x - y) ∂AddCircle.haarAddCircle) =
      AddCircle.fourier n x := by
  simp_rw [TauCeti.fourier_apply_sub]
  calc
    _ = AddCircle.fourier n x * AddCircle.fourierCoeff (valleePoussinKernel N) n := by
      unfold AddCircle.fourierCoeff
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun _ => by simp only [smul_eq_mul]; ring)
    _ = _ := by rw [valleePoussinKernel_fourierCoeff_eq_one hN n hn, mul_one]

/-- Reproduction for all trigonometric polynomials in the frequency range. -/
theorem valleePoussinKernel_reproduces {N : ℕ} (hN : 0 < N)
    (s : Finset ℤ) (c : ℤ → ℂ) (hs : ∀ n ∈ s, n.natAbs ≤ N) (x : UnitAddCircle) :
    (∫ y, valleePoussinKernel N y * (∑ n ∈ s, c n * AddCircle.fourier n (x - y))
      ∂AddCircle.haarAddCircle) = ∑ n ∈ s, c n * AddCircle.fourier n x := by
  simp_rw [Finset.mul_sum, mul_left_comm (valleePoussinKernel N _) (c _)]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [integral_const_mul, valleePoussinKernel_reproduces_fourier hN n (hs n hn)]
  · intro n _
    have hcont : Continuous fun y : UnitAddCircle =>
        c n * (valleePoussinKernel N y * AddCircle.fourier n (x - y)) := by
      exact continuous_const.mul ((continuous_valleePoussinKernel N).mul
        ((AddCircle.fourier n).continuous.comp (continuous_const.sub continuous_id)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SparseGridCertificate
