import SparseGridCertificate.HaarAnalysisAxisProjection
import SparseGridCertificate.HaarAnalysisL2

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar InnerProductSpace
namespace SparseGridCertificate
noncomputable section

/-- Self-adjointness passes to an L2 family of Hilbert-space sections. -/
theorem inner_compLpL_selfAdjoint {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (hL : ∀ a b, ⟪L a, b⟫_ℂ = ⟪a, L b⟫_ℂ)
    (u v : Lp E 2 μ) : ⟪L.compLpL 2 μ u, v⟫_ℂ = ⟪u, L.compLpL 2 μ v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL u, L.coeFn_compLpL v] with x hx hy
  rw [hx, hy, hL]

/-- The measure-preserving circle transport preserves self-adjointness. -/
theorem inner_circleHaarOperator_selfAdjoint
    (L : Lp ℂ 2 (volume : Measure I) →L[ℂ] Lp ℂ 2 (volume : Measure I))
    (hL : ∀ a b, ⟪L a, b⟫_ℂ = ⟪a, L b⟫_ℂ)
    (f g : Lp ℂ 2 (volume : Measure CircleTorus)) :
    ⟪circleHaarOperator L f, g⟫_ℂ = ⟪f, circleHaarOperator L g⟫_ℂ := by
  let S : Lp ℂ 2 (volume : Measure CircleTorus) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure I) :=
    Lp.compMeasurePreservingₗᵢ ℂ intervalToCircleTorus measurePreserving_intervalToCircleTorus
  rw [← S.inner_map_map (circleHaarOperator L f) g, ← S.inner_map_map f (circleHaarOperator L g)]
  change ⟪Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus
    (Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval
      (L (Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus f))), S g⟫_ℂ = _
  rw [interval_circle_pullback_inverse]
  change ⟪L (S f), S g⟫_ℂ = ⟪S f,
    Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus
      (Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval (L (S g)))⟫_ℂ
  rw [interval_circle_pullback_inverse]
  exact hL _ _

/-- The Fubini lift of a self-adjoint circle operator is self-adjoint. -/
theorem inner_circleFirstLift_selfAdjoint {d : ℕ}
    (L : Lp ℂ 2 (volume : Measure CircleTorus) →L[ℂ] Lp ℂ 2 (volume : Measure CircleTorus))
    (hL : ∀ a b, ⟪L a, b⟫_ℂ = ⟪a, L b⟫_ℂ)
    (f g : Lp ℂ 2 ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d))))) :
    ⟪circleFirstLift (by norm_num) L f, g⟫_ℂ = ⟪f, circleFirstLift (by norm_num) L g⟫_ℂ := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let E := Lp.curryEquiv ℂ ℂ ν μ (p := 2) (by norm_num)
  let S : Lp ℂ 2 (μ.prod ν) →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  have hS (u : Lp ℂ 2 (μ.prod ν)) : S (circleFirstLift (by norm_num) L u) =
      E.symm (L.compLpL 2 ν (E (S u))) := by
    change Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
      (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
        (E.symm (L.compLpL 2 ν (E (S u))))) = _
    exact prodSwap_pullback_inverse _
  rw [← S.inner_map_map (circleFirstLift (by norm_num) L f) g,
    ← S.inner_map_map f (circleFirstLift (by norm_num) L g)]
  rw [hS, hS]
  rw [← E.inner_map_map (E.symm (L.compLpL 2 ν (E (S f)))) (S g),
    ← E.inner_map_map (S f) (E.symm (L.compLpL 2 ν (E (S g))))]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact inner_compLpL_selfAdjoint L hL _ _

/-- Axis conjugation preserves self-adjointness on L2. -/
theorem inner_torusAxisOperator_selfAdjoint {d : ℕ} (i : Fin (d + 1))
    (L : Lp ℂ 2 (volume : Measure CircleTorus) →L[ℂ] Lp ℂ 2 (volume : Measure CircleTorus))
    (hL : ∀ a b, ⟪L a, b⟫_ℂ = ⟪a, L b⟫_ℂ)
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ⟪torusAxisOperator (by norm_num) i L f, g⟫_ℂ =
      ⟪f, torusAxisOperator (by norm_num) i L g⟫_ℂ := by
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  let S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1)))) →ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d)))) :=
    Lp.compMeasurePreservingₗᵢ ℂ E.symm hE.symm
  have hS (u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
      S (torusAxisOperator (by norm_num) i L u) = circleFirstLift (by norm_num) L (S u) := by
    change Lp.compMeasurePreserving E.symm hE.symm
      (Lp.compMeasurePreserving E hE (circleFirstLift (by norm_num) L (S u))) = _
    exact equiv_pullback_inverse E hE _
  rw [← S.inner_map_map (torusAxisOperator (by norm_num) i L f) g,
    ← S.inner_map_map f (torusAxisOperator (by norm_num) i L g), hS, hS]
  exact inner_circleFirstLift_selfAdjoint L hL _ _

/-- Every actual torus axis Haar projection is self-adjoint on L2. -/
theorem inner_torusAxisHaarProjection_selfAdjoint {d : ℕ} (i : Fin (d + 1)) (j : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ⟪torusAxisHaarProjection (by norm_num) i j f, g⟫_ℂ =
      ⟪f, torusAxisHaarProjection (by norm_num) i j g⟫_ℂ := by
  rw [torusAxisHaarProjection_eq_transport]
  exact inner_torusAxisOperator_selfAdjoint i _
    (fun a b => inner_circleHaarOperator_selfAdjoint (haarBlock j) (inner_haarBlock_left_eq_right j) a b) f g

end
end SparseGridCertificate
