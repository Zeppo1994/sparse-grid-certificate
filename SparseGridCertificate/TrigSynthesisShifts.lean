import SparseGridCertificate.TrigSynthesis

open scoped ENNReal Classical

namespace SparseGridCertificate

/-- The nonnegative compression shifts relevant for a finite input family. -/
def trigSynthesisShifts {d : ℕ} (S : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (S.sup (fun v => v i) + 2))

/-- The input level corresponding to an output level and a compression
shift, allowing one extra Fourier band above each input coordinate. -/
def trigSynthesisSource {d : ℕ} (u h : Fin d → ℕ) (i : Fin d) : ℕ := u i + h i - 1

def trigSynthesisShiftValid {d : ℕ} (u h : Fin d → ℕ) : Prop := ∀ i, 1 ≤ u i + h i

/-- A fixed shift is injective on its valid output levels. -/
theorem trigSynthesisSource_injOn {d : ℕ} (h : Fin d → ℕ) :
    Set.InjOn (fun u => trigSynthesisSource u h) {u | trigSynthesisShiftValid u h} := by
  intro u hu v hv he
  funext i
  have hu' := hu i
  have hv' := hv i
  have h := congrFun he i
  dsimp only [trigSynthesisSource] at h
  omega

/-- A finite sum with one-level coordinate support is a sum over nonnegative
compression shifts, in a common finite rectangle independent of the output. -/
theorem sum_trigSynthesisShifts {d : ℕ} {E : Type*} [AddCommMonoid E]
    (S : Finset (Fin d → ℕ)) (u : Fin d → ℕ) (A : (Fin d → ℕ) → E)
    (hzero : ∀ v ∈ S, ¬ (∀ i, u i ≤ v i + 1) → A v = 0) :
    ∑ v ∈ S, A v = ∑ h ∈ trigSynthesisShifts S,
      if trigSynthesisShiftValid u h ∧ trigSynthesisSource u h ∈ S then A (trigSynthesisSource u h) else 0 := by
  classical
  let T := S.filter (fun v => ∀ i, u i ≤ v i + 1)
  let shift (v : Fin d → ℕ) (i : Fin d) := v i + 1 - u i
  let src (h : Fin d → ℕ) := trigSynthesisSource u h
  have hback (v : Fin d → ℕ) (hv : v ∈ T) : src (shift v) = v := by
    funext i
    have hb := (Finset.mem_filter.mp hv).2 i
    change u i + (v i + 1 - u i) - 1 = v i
    omega
  have hti : (T : Set (Fin d → ℕ)).InjOn shift := fun v hv w hw h =>
    (hback v hv).symm.trans ((congrArg src h).trans (hback w hw))
  have he : T.image shift = (trigSynthesisShifts S).filter (fun h => trigSynthesisShiftValid u h ∧ src h ∈ S) := by
    ext h
    constructor
    · intro hh
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hh
      have hsv := (Finset.mem_filter.mp hv).1
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), fun i => ?_, (hback v hv).symm ▸ hsv⟩
      · apply Finset.mem_range.mpr
        have hs : v i ≤ S.sup (fun v => v i) := Finset.le_sup (f := fun v => v i) hsv
        change v i + 1 - u i < S.sup (fun v => v i) + 2
        omega
      · have hb := (Finset.mem_filter.mp hv).2 i
        change 1 ≤ u i + (v i + 1 - u i)
        omega
    · intro hh
      obtain ⟨_, hvalid, hmem⟩ := Finset.mem_filter.mp hh
      refine Finset.mem_image.mpr ⟨src h, Finset.mem_filter.mpr ⟨hmem, fun i => ?_⟩, ?_⟩
      · have hi := hvalid i
        change u i ≤ u i + h i - 1 + 1
        omega
      · funext i
        have hi := hvalid i
        change u i + h i - 1 + 1 - u i = h i
        omega
  calc
    _ = ∑ v ∈ T, A v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : ∀ i, u i ≤ v i + 1
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, hzero v hv h]
    _ = ∑ h ∈ T.image shift, A (src h) := by
      rw [Finset.sum_image (fun _ hv _ hw h => hti hv hw h)]
      exact Finset.sum_congr rfl (fun v hv => (congrArg A (hback v hv)).symm)
    _ = _ := by rw [he, Finset.sum_filter]

/-- The ratio of the two product dyadic weights is determined by the
compression shift. -/
theorem trigSynthesisShift_weight {d : ℕ} (s : ℝ) (u h : Fin d → ℕ)
    (hv : trigSynthesisShiftValid u h) :
    Rd.mixedWeight s u =
      (2 : ℝ≥0∞) ^ (s * d) * ((2 : ℝ≥0∞) ^ (-s)) ^ (∑ i, h i) *
        Rd.mixedWeight s (trigSynthesisSource u h) := by
  have he (i : Fin d) : u i + h i = trigSynthesisSource u h i + 1 := by
    have hi := hv i
    unfold trigSynthesisSource
    omega
  have hsum : (∑ i, u i) + (∑ i, h i) = (∑ i, trigSynthesisSource u h i) + d := by
    rw [← Finset.sum_add_distrib]
    simp only [he, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one, Nat.cast_id]
  have hR : ((∑ i, u i : ℕ) : ℝ) + ((∑ i, h i : ℕ) : ℝ) =
      ((∑ i, trigSynthesisSource u h i : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hsum
  have hrw (v : Fin d → ℕ) : Rd.mixedWeight s v = (2 : ℝ≥0∞) ^ (s * (∑ i, v i : ℕ)) := by
    rw [trig_mixedWeight_eq_ofReal, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [hrw, hrw, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_add, ← ENNReal.rpow_add]
  · congr 1
    linarith [congrArg (s * ·) hR]
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end SparseGridCertificate
