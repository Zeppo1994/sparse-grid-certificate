import SparseGridCertificate.FourierLpConvergence
import SparseGridCertificate.HaarAnalysisAxisAdjoint
import FunctionSpaces.Torus.EuclideanConvolutionIdentities

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

section
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem sum_clm_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) (D : ι → E →L[ℂ] F) (x : E) :
    (∑ j ∈ s, D j) x = ∑ j ∈ s, D j x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, ih]

/-- The sharp rectangular Fourier block as a bounded finite-rank operator. -/
noncomputable def fourierBlockCLM {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin d → ℕ) :
    Lp ℂ p (volume : Measure (X d)) →L[ℂ] Lp ℂ p (volume : Measure (X d)) :=
  ∑ n ∈ frequencyBox k, (Torus.coeffCLM p n).smulRight (mFourierLp p n)

theorem fourierBlockCLM_apply {d : ℕ} (k : Fin d → ℕ)
    (f : Lp ℂ p (volume : Measure (X d))) :
    fourierBlockCLM p k f = fourierBlockLp p k f := by
  apply Lp.ext
  change ⇑((∑ n ∈ frequencyBox k, (Torus.coeffCLM p n).smulRight (mFourierLp p n)) f) =ᵐ[volume] _
  rw [sum_clm_apply]
  filter_upwards [Lp.coeFn_finsetSum (frequencyBox k) (fun n => ((Torus.coeffCLM p n).smulRight (mFourierLp p n)) f),
    ae_all_iff.2 (fun n => Lp.coeFn_smul ((Torus.coeffCLM p n) f) (mFourierLp p n)),
    ae_all_iff.2 (coeFn_mFourierLp p), fourierBlockLp_ae p k f] with x hsum hs hc hf
  rw [hsum, hf, fourierBlock]
  simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hs n]
  change Torus.coeffCLM p n f * (mFourierLp p n) x = _
  rw [hc n]
  rfl

theorem fourierBlockCLM_character {d : ℕ} (k : Fin d → ℕ) (n : Fin d → ℤ) :
    fourierBlockCLM p k (mFourierLp p n) =
      if n ∈ frequencyBox k then mFourierLp p n else 0 := by
  rw [fourierBlockCLM, sum_clm_apply]
  have hc (j : Fin d → ℤ) :
      Torus.coeffCLM p j (mFourierLp p n) = if n = j then 1 else 0 :=
    Torus.mFourierCoeff_mFourierLp n j
  simp only [ContinuousLinearMap.smulRight_apply, hc]
  by_cases hn : n ∈ frequencyBox k
  · rw [ite_eq_left hn, Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : n ≠ j := fun h => hn (h ▸ hj)
    simp [hne]

/-- The character separates exactly into its selected coordinate and its remaining coordinates. -/
theorem mFourier_torusAxisCoordinates_symm {d : ℕ} (i : Fin (d + 1)) (n : Fin (d + 1) → ℤ)
    (t : CircleTorus) (r : X d) :
    mFourier n ((torusAxisCoordinates i).symm (t, r)) =
      mFourier (fun _ : Fin 1 => n i) t * mFourier (n ∘ i.succAbove) r := by
  rw [show (torusAxisCoordinates i).symm (t, r) = i.insertNth (t 0) r from rfl]
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Fin.prod_univ_succAbove _ i]
  simp

/-- The first-coordinate `Lp` section obtained by Fubini, defined almost everywhere in the other coordinates. -/
noncomputable def circleFirstSection {d : ℕ} (hp : p ≠ ∞)
    (f : Lp ℂ p ((volume : Measure CircleTorus).prod (volume : Measure (X d)))) :
    X d → Lp ℂ p (volume : Measure CircleTorus) :=
  Lp.curryEquiv ℂ ℂ _ _ hp (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap f)

/-- The lifted operator acts on almost every section in the selected coordinate. -/
theorem circleFirstLift_sections {d : ℕ} (hp : p ≠ ∞)
    (L : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus))
    (f : Lp ℂ p ((volume : Measure CircleTorus).prod (volume : Measure (X d)))) :
    ∀ᵐ r ∂(volume : Measure (X d)),
      (∀ᵐ t ∂(volume : Measure CircleTorus), circleFirstSection hp f r t = f (t, r)) ∧
        ∀ᵐ t ∂(volume : Measure CircleTorus),
          circleFirstLift hp L f (t, r) = L (circleFirstSection hp f r) t := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (X d))
  let sf : Lp ℂ p (ν.prod μ) := Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap f
  let E := Lp.curryEquiv ℂ ℂ ν μ hp
  let B := L.compLpL p ν (E sf)
  let out : Lp ℂ p (ν.prod μ) := E.symm B
  have hsf : sf =ᵐ[ν.prod μ] f ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving f Measure.measurePreserving_swap
  have hf : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, E sf r t = f (t, r) := by
    filter_upwards [Lp.ae_ae_curryₗᵢ_apply ℂ hp sf, Measure.ae_ae_of_ae_prod hsf] with r H H'
    filter_upwards [H, H'] with t H H'
    exact H.trans H'
  have hb : B =ᵐ[ν] fun r => L (E sf r) := L.coeFn_compLpL (E sf)
  have hout : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, B r t = out (r, t) := by
    simpa only [B, E, out] using Lp.ae_ae_curryEquiv_symm_apply ℂ hp B
  have hswap : circleFirstLift hp L f =ᵐ[μ.prod ν] fun z => out z.swap := by
    change Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap out =ᵐ[μ.prod ν] _
    exact Lp.coeFn_compMeasurePreserving out Measure.measurePreserving_swap
  have hswap' : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, circleFirstLift hp L f (t, r) = out (r, t) := by
    have H := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hswap
    simpa only [Function.comp_def, Prod.swap_prod_mk, Prod.swap_swap] using Measure.ae_ae_of_ae_prod H
  filter_upwards [hf, hb, hout, hswap'] with r hfr hbr hor hsr
  rw [hbr] at hor
  refine ⟨hfr, ?_⟩
  filter_upwards [hsr, hor] with t hs ho
  exact hs.trans ho.symm

/-- Lifting a circle Fourier multiplier to an axis preserves its eigenvalue on the selected frequency. -/
theorem torusAxisOperator_character {d : ℕ} (hp : p ≠ ∞) (i : Fin (d + 1))
    (L : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus))
    (n : Fin (d + 1) → ℤ) (c : ℂ)
    (hL : L (mFourierLp p (fun _ : Fin 1 => n i)) = c • mFourierLp p (fun _ : Fin 1 => n i)) :
    torusAxisOperator hp i L (mFourierLp p n) = c • mFourierLp p n := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (X d))
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  let f := mFourierLp p n
  let g : Lp ℂ p (μ.prod ν) := Lp.compMeasurePreserving E.symm hE.symm f
  let a := mFourierLp p (fun _ : Fin 1 => n i)
  let b := mFourier (n ∘ i.succAbove)
  have hg : g =ᵐ[μ.prod ν] fun z => a z.1 * b z.2 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f hE.symm,
      hE.symm.quasiMeasurePreserving.ae (coeFn_mFourierLp p n),
      Measure.quasiMeasurePreserving_fst.ae (coeFn_mFourierLp p (fun _ : Fin 1 => n i))]
      with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans ((mFourier_torusAxisCoordinates_symm i n z.1 z.2).trans (by rw [h₃])))
  let G := circleFirstSection hp g
  have hG := circleFirstLift_sections hp L g
  have hg' : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, g (t, r) = a t * b r := by
    have H := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hg
    exact Measure.ae_ae_of_ae_prod H
  have hout : circleFirstLift hp L g = c • g := by
    apply Lp.ext
    have hv : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, circleFirstLift hp L g (t, r) = (c • g) (t, r) := by
      have hs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (Lp.coeFn_smul c g))
      filter_upwards [hG, hg', hs] with r hGr hgr hsr
      have hGa : G r = b r • a := by
        apply Lp.ext
        filter_upwards [hGr.1, hgr, Lp.coeFn_smul (b r) a] with t h₁ h₂ h₃
        rw [h₁, h₂, h₃]
        exact mul_comm _ _
      have hLa : L (G r) = (b r * c) • a := by rw [hGa, map_smul, hL, smul_smul]
      filter_upwards [hGr.2, hgr, hsr, Lp.coeFn_smul (b r * c) a] with t h₁ h₂ h₃ h₄
      change (c • g) (t, r) = c * g (t, r) at h₃
      rw [h₁, hLa, h₄, h₃, h₂]
      change (b r * c) * a t = c * (a t * b r)
      ring
    have hs : ∀ᵐ z ∂ν.prod μ, circleFirstLift hp L g z.swap = (c • g) z.swap :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((Lp.stronglyMeasurable _).measurable.comp measurable_swap)
        ((Lp.stronglyMeasurable _).measurable.comp measurable_swap))).2 hv
    change ∀ᵐ z ∂μ.prod ν, circleFirstLift hp L g z = (c • g) z
    simpa using Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs
  change Lp.compMeasurePreserving E hE (circleFirstLift hp L g) = c • f
  rw [hout]
  change (Lp.compMeasurePreservingₗᵢ ℂ E hE) (c • g) = c • f
  rw [map_smul]
  congr 1
  exact equiv_pullback_inverse E.symm hE.symm f


/-- Sharp projection in one coordinate, acting on the full torus. -/
noncomputable def torusAxisFourierBlock {d : ℕ} (hp : p ≠ ∞) (i : Fin (d + 1)) (k : ℕ) :
    Lp ℂ p (volume : Measure (X (d + 1))) →L[ℂ] Lp ℂ p (volume : Measure (X (d + 1))) :=
  torusAxisOperator hp i (fourierBlockCLM p (fun _ : Fin 1 => k))

theorem torusAxisFourierBlock_character {d : ℕ} (hp : p ≠ ∞) (i : Fin (d + 1))
    (k : ℕ) (n : Fin (d + 1) → ℤ) :
    torusAxisFourierBlock hp i k (mFourierLp p n) =
      if n i ∈ frequencyBand k then mFourierLp p n else 0 := by
  have hb : (fun _ : Fin 1 => n i) ∈ frequencyBox (fun _ : Fin 1 => k) ↔ n i ∈ frequencyBand k := by
    rw [mem_frequencyBox, mem_frequencyBand]
    simp
  unfold torusAxisFourierBlock
  by_cases h : n i ∈ frequencyBand k
  · rw [ite_eq_left h]
    simpa only [one_smul] using torusAxisOperator_character hp i (fourierBlockCLM p (fun _ => k))
      n 1 (by rw [fourierBlockCLM_character, ite_eq_left (hb.mpr h), one_smul])
  · rw [ite_eq_right h]
    simpa only [zero_smul] using torusAxisOperator_character hp i (fourierBlockCLM p (fun _ => k))
      n 0 (by rw [fourierBlockCLM_character, ite_eq_right (mt hb.mp h), zero_smul])

/-- The product of the selected coordinate frequency projections. -/
noncomputable def torusTensorFourierBlock {d : ℕ} (hp : p ≠ ∞)
    (axes : List (Fin (d + 1))) (k : Fin (d + 1) → ℕ) :
    Lp ℂ p (volume : Measure (X (d + 1))) →L[ℂ] Lp ℂ p (volume : Measure (X (d + 1))) :=
  axes.foldr (fun i A => (torusAxisFourierBlock hp i (k i)).comp A) (ContinuousLinearMap.id ℂ _)

private theorem torusTensorFourierBlock_character {d : ℕ} (hp : p ≠ ∞)
    (axes : List (Fin (d + 1))) (k : Fin (d + 1) → ℕ) (n : Fin (d + 1) → ℤ) :
    torusTensorFourierBlock hp axes k (mFourierLp p n) =
      if ∀ i ∈ axes, n i ∈ frequencyBand (k i) then mFourierLp p n else 0 := by
  induction axes with
  | nil => simp [torusTensorFourierBlock]
  | cons i axes ih =>
    simp only [torusTensorFourierBlock, List.foldr_cons, ContinuousLinearMap.comp_apply, List.forall_mem_cons]
    change torusAxisFourierBlock hp i (k i) (torusTensorFourierBlock hp axes k (mFourierLp p n)) =
      if _ then _ else _
    rw [ih]
    by_cases h : ∀ j ∈ axes, n j ∈ frequencyBand (k j)
    · rw [ite_eq_left h, torusAxisFourierBlock_character]
      by_cases hi : n i ∈ frequencyBand (k i)
      · rw [ite_eq_left hi, ite_eq_left ⟨hi, h⟩]
      · rw [ite_eq_right hi, ite_eq_right (fun hs => hi hs.1)]
    · rw [ite_eq_right h, map_zero, ite_eq_right (fun hboth => h hboth.2)]

theorem torusTensorFourierBlock_eq_fourierBlockCLM {d : ℕ} (hp : p ≠ ∞) (k : Fin (d + 1) → ℕ) :
    torusTensorFourierBlock hp (List.finRange (d + 1)) k = fourierBlockCLM p k := by
  apply Torus.ext_mFourierLp hp
  intro n
  rw [torusTensorFourierBlock_character, fourierBlockCLM_character]
  simp [mem_frequencyBox, mem_frequencyBand]

end
end SparseGridCertificate
