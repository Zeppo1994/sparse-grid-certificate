import SparseGridCertificate.FourierAxisBlocks
import SparseGridCertificate.SamplingFourierAnalysis
import TauCeti.MeasureTheory.Function.Lp.Iterated

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev CircleLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure CircleTorus)
private noncomputable abbrev TorusLp (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

section
variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A square bound for independently chosen circle operators transfers by
Fubini to the same family acting in a designated coordinate of the torus. -/
theorem eLpNorm_torusAxisOperator_family_le {d : ℕ} (hp : p ≠ ∞)
    (i : Fin (d + 1)) (B : ι → CircleLp p →L[ℂ] CircleLp p)
    (C : ℝ≥0∞) (hB : ∀ g : ι → CircleLp p,
      eLpNorm (fun t => ENNReal.lqNorm 2 (fun j => ‖B j (g j) t‖ₑ)) p volume ≤
        C * eLpNorm (fun t => ENNReal.lqNorm 2 (fun j => ‖g j t‖ₑ)) p volume)
    (f : ι → TorusLp d p) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖torusAxisOperator hp i (B j) (f j) x‖ₑ)) p volume ≤
      C * eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ)) p volume := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  let g (j : ι) : Lp ℂ p (μ.prod ν) := Lp.compMeasurePreserving E.symm hE.symm (f j)
  let U (j : ι) := circleFirstLift hp (B j) (g j)
  let F (z : CircleTorus × UnitAddTorus (Fin d)) := ENNReal.lqNorm 2 (fun j => ‖U j z‖ₑ)
  let G (z : CircleTorus × UnitAddTorus (Fin d)) := ENNReal.lqNorm 2 (fun j => ‖g j z‖ₑ)
  have hF : AEStronglyMeasurable F (μ.prod ν) :=
    (measurable_lqNorm_comp (fun j => (Lp.stronglyMeasurable (U j)).measurable.eNorm) 2).aestronglyMeasurable
  have hG : AEStronglyMeasurable G (μ.prod ν) :=
    (measurable_lqNorm_comp (fun j => (Lp.stronglyMeasurable (g j)).measurable.eNorm) 2).aestronglyMeasurable
  have hFcoe : (fun x => ENNReal.lqNorm 2 (fun j => ‖torusAxisOperator hp i (B j) (f j) x‖ₑ)) =ᵐ[volume] F ∘ E := by
    filter_upwards [ae_all_iff.2 (fun j : ι => Lp.coeFn_compMeasurePreserving (U j) hE)] with x hx
    change ENNReal.lqNorm 2 (fun j => ‖(Lp.compMeasurePreserving E hE (U j)) x‖ₑ) =
      ENNReal.lqNorm 2 (fun j => ‖U j (E x)‖ₑ)
    exact congrArg (ENNReal.lqNorm 2) (funext fun j => congrArg eNorm (hx j))
  have hgcoe : ∀ᵐ z ∂μ.prod ν, ∀ j : ι, g j z = f j (E.symm z) :=
    ae_all_iff.2 (fun j => Lp.coeFn_compMeasurePreserving (f j) hE.symm)
  have hGcoe : G =ᵐ[μ.prod ν]
      (fun x => ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ)) ∘ E.symm := by
    filter_upwards [hgcoe] with z hz
    simp [G, hz]
  have hGmeas : AEStronglyMeasurable (fun x => ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ)) volume :=
    (measurable_lqNorm_comp (fun j => (Lp.stronglyMeasurable (f j)).measurable.eNorm) 2).aestronglyMeasurable
  have hbound : ∀ᵐ r ∂ν, eLpNorm (fun t => F (t, r)) p μ ≤ C * eLpNorm (fun t => G (t, r)) p μ := by
    have hsec := ae_all_iff.2 (fun j : ι => circleFirstLift_sections hp (B j) (g j))
    filter_upwards [hsec] with r hr
    let l (j : ι) := circleFirstSection hp (g j) r
    have hFsec : (fun t => F (t, r)) =ᵐ[μ] fun t => ENNReal.lqNorm 2 (fun j => ‖B j (l j) t‖ₑ) := by
      filter_upwards [ae_all_iff.2 (fun j : ι => (hr j).2)] with t ht
      simp [F, U, l, ht]
    have hGsec : (fun t => G (t, r)) =ᵐ[μ] fun t => ENNReal.lqNorm 2 (fun j => ‖l j t‖ₑ) := by
      filter_upwards [ae_all_iff.2 (fun j : ι => (hr j).1)] with t ht
      simp [G, l, ht]
    rw [eLpNorm_congr_ae hFsec, eLpNorm_congr_ae hGsec]
    exact hB l
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  rw [eLpNorm_congr_ae hFcoe, eLpNorm_comp_measurePreserving hF hE,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left (p := p) hF]
  calc
    _ ≤ eLpNorm (fun r => C * eLpNorm (fun t => G (t, r)) p μ) p ν := by
      apply eLpNorm_mono_eNorm_ae hF.eLpNorm_prod_left
      simpa only [eNorm_eq_self] using hbound
    _ = _ := by
      rw [eLpNorm_const_mul_ennreal_of_pos hp0,
        ← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left (p := p) hG,
        eLpNorm_congr_ae hGcoe, eLpNorm_comp_measurePreserving hGmeas hE.symm]

/-- Iterating the coordinatewise square bounds costs one constant per axis. -/
theorem eLpNorm_torusTensorOperator_family_le {d : ℕ} (hp : p ≠ ∞)
    (B : Fin (d + 1) → ι → CircleLp p →L[ℂ] CircleLp p)
    (C : ℝ≥0∞) (hB : ∀ (i : Fin (d + 1)) (g : ι → CircleLp p),
      eLpNorm (fun t => ENNReal.lqNorm 2 (fun j => ‖B i j (g j) t‖ₑ)) p volume ≤
        C * eLpNorm (fun t => ENNReal.lqNorm 2 (fun j => ‖g j t‖ₑ)) p volume)
    (f : ι → TorusLp d p) (axes : List (Fin (d + 1))) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j =>
      ‖(axes.foldr (fun i A => (torusAxisOperator hp i (B i j)).comp A) (ContinuousLinearMap.id ℂ _))
        (f j) x‖ₑ)) p volume ≤
      C ^ axes.length * eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ)) p volume := by
  induction axes with
  | nil => simp
  | cons i axes ih =>
    let g (j : ι) := (axes.foldr (fun i A => (torusAxisOperator hp i (B i j)).comp A)
      (ContinuousLinearMap.id ℂ _)) (f j)
    have h := eLpNorm_torusAxisOperator_family_le hp i (B i) C (hB i) g
    simp only [List.foldr_cons, ContinuousLinearMap.comp_apply, List.length_cons]
    refine h.trans ((mul_le_mul_right ih C).trans_eq ?_)
    rw [pow_succ']
    ring

end

section
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Applying the coordinate multipliers to a sharp block multiplies its
Fourier coefficients by the product of their one-coordinate symbols. -/
theorem mFourierCoeff_torusTensorOperator_fourierBlock {d : ℕ} (hp : p ≠ ∞)
    (k : Fin (d + 1) → ℕ) (B : Fin (d + 1) → CircleLp p →L[ℂ] CircleLp p)
    (w : Fin (d + 1) → ℤ → ℂ)
    (hB : ∀ i m, m ∈ frequencyBand (k i) →
      B i (mFourierLp p (fun _ : Fin 1 => m)) = w i m • mFourierLp p (fun _ : Fin 1 => m))
    (f : TorusLp d p) (n : Fin (d + 1) → ℤ) :
    mFourierCoeff ((List.finRange (d + 1)).foldr
      (fun i A => (torusAxisOperator hp i (B i)).comp A) (ContinuousLinearMap.id ℂ _)
      (fourierBlockLp p k f)) n =
      if n ∈ frequencyBox k then (∏ i, w i (n i)) * mFourierCoeff f n else 0 := by
  classical
  let M (axes : List (Fin (d + 1))) : TorusLp d p →L[ℂ] TorusLp d p :=
    axes.foldr (fun i A => (torusAxisOperator hp i (B i)).comp A) (ContinuousLinearMap.id ℂ _)
  have he (m : Fin (d + 1) → ℤ) (hm : m ∈ frequencyBox k) (axes : List (Fin (d + 1))) :
      M axes (mFourierLp p m) = (axes.map (fun i => w i (m i))).prod • mFourierLp p m := by
    induction axes with
    | nil => simp [M]
    | cons i axes ih =>
      have hmi : m i ∈ frequencyBand (k i) :=
        (mem_frequencyBand _ _).2 ((mem_frequencyBox _ _).1 hm i)
      change torusAxisOperator hp i (B i) (M axes (mFourierLp p m)) = _
      rw [ih, map_smul, torusAxisOperator_character hp i (B i) m (w i (m i)) (hB i (m i) hmi),
        smul_smul, List.map_cons, List.prod_cons, mul_comm]
  have hfull (m : Fin (d + 1) → ℤ) (hm : m ∈ frequencyBox k) :
      M (List.finRange (d + 1)) (mFourierLp p m) = (∏ i, w i (m i)) • mFourierLp p m := by
    rw [he m hm, ← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  let T := M (List.finRange (d + 1))
  change mFourierCoeff (T (fourierBlockLp p k f)) n = _
  rw [← Torus.coeffCLM_apply, ← fourierBlockCLM_apply, fourierBlockCLM, sum_apply, map_sum, map_sum]
  have hterm (m : Fin (d + 1) → ℤ) (hm : m ∈ frequencyBox k) :
      Torus.coeffCLM p n (T ((Torus.coeffCLM p m).smulRight (mFourierLp p m) f)) =
        if m = n then (∏ i, w i (n i)) * mFourierCoeff f n else 0 := by
    rw [ContinuousLinearMap.smulRight_apply, map_smul, show T (mFourierLp p m) = _ from hfull m hm,
      map_smul]
    have hc : Torus.coeffCLM p n (mFourierLp p m) = if m = n then 1 else 0 :=
      Torus.mFourierCoeff_mFourierLp m n
    rw [map_smul, hc]
    by_cases h : m = n
    · subst m
      simp [Torus.coeffCLM_apply, mul_comm]
    · simp [h]
  rw [Finset.sum_congr rfl hterm]
  simp


set_option maxHeartbeats 600000 in
/-- The sequence estimate for varying circle operators can be iterated
directly over the rectangular tensor levels. -/
theorem eLpNorm_torusTensorOperator_level_le {d : ℕ} (hp : p ≠ ∞)
    (B : ℕ → CircleLp p →L[ℂ] CircleLp p) (C : ℝ≥0∞)
    (hB : ∀ (k : ℕ → ℕ) (g : ℕ → CircleLp p),
      eLpNorm (fun t => ENNReal.lqNorm 2 (fun j => ‖B (k j) (g j) t‖ₑ)) p volume ≤
        C * eLpNorm (fun t => ENNReal.lqNorm 2 (fun j => ‖g j t‖ₑ)) p volume)
    (F : (Fin (d + 1) → ℕ) → TorusLp d p) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ =>
      ‖((List.finRange (d + 1)).foldr
        (fun i A => (torusAxisOperator hp i (B (k i))).comp A)
        (ContinuousLinearMap.id ℂ _)) (F k) x‖ₑ)) p volume ≤
      C ^ (d + 1) * eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖F k x‖ₑ)) p volume := by
  let T := Fin (d + 1) → ℕ
  letI : Infinite T := Infinite.of_injective (fun n _ => n) (fun _ _ h => congrFun h 0)
  obtain ⟨de⟩ := nonempty_denumerable T
  letI : Denumerable T := de
  let e : ℕ ≃ T := (Denumerable.eqv T).symm
  have H (i : Fin (d + 1)) (g : T → CircleLp p) :
      eLpNorm (fun t => ENNReal.lqNorm 2 (fun k : T => ‖B (k i) (g k) t‖ₑ)) p volume ≤
        C * eLpNorm (fun t => ENNReal.lqNorm 2 (fun k : T => ‖g k t‖ₑ)) p volume := by
    have H₀ := hB (fun n => e n i) (fun n => g (e n))
    have h₁ (x : CircleTorus) : ENNReal.lqNorm 2 (fun n => ‖B (e n i) (g (e n)) x‖ₑ) =
        ENNReal.lqNorm 2 (fun k : T => ‖B (k i) (g k) x‖ₑ) :=
      ENNReal.lqNorm_comp_equiv e (fun k : T => ‖B (k i) (g k) x‖ₑ)
    have h₂ (x : CircleTorus) : ENNReal.lqNorm 2 (fun n => ‖g (e n) x‖ₑ) =
        ENNReal.lqNorm 2 (fun k : T => ‖g k x‖ₑ) :=
      ENNReal.lqNorm_comp_equiv e (fun k : T => ‖g k x‖ₑ)
    simpa only [h₁, h₂] using H₀
  simpa only [List.length_finRange] using
    eLpNorm_torusTensorOperator_family_le (ι := Fin (d + 1) → ℕ) (d := d)
      hp (fun i k => B (k i)) C H F (List.finRange (d + 1))

end
end SparseGridCertificate
