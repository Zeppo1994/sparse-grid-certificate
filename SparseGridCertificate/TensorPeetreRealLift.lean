import SparseGridCertificate.TensorStrongPeetreBandwidth

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The product Peetre envelope evaluated at arbitrary real lifts, rather
than at the canonical representatives of their torus classes. -/
noncomputable def liftedProductPeetre {d : ℕ} (b : Fin (d + 1) → ℝ) (a : ℝ)
    (G : X d → ℝ≥0∞) (x : Fin (d + 1) → Line) : ℝ≥0∞ :=
  ⨆ y : Fin (d + 1) → Line,
    G (fun i => Torus.quotientProj (y i) 0) *
      ∏ i, torusBandwidthPeetreWeight (b i) a (x i) (y i)

/-- The product Peetre envelope is independent of the chosen real lift of
its torus base point. -/
theorem liftedProductPeetre_eq_torus {d : ℕ} (b : Fin (d + 1) → ℝ) (a : ℝ)
    (G : X d → ℝ≥0∞) (x : Fin (d + 1) → Line) :
    liftedProductPeetre b a G x =
      torusProductPeetreAtBandwidth b a G (fun i => Torus.quotientProj (x i) 0) := by
  let r (i : Fin (d + 1)) := torusCoordinateLift (fun _ => Torus.quotientProj (x i) 0)
  let Δ (i : Fin (d + 1)) := x i - r i
  have hr (i : Fin (d + 1)) : Torus.quotientProj (r i) = Torus.quotientProj (x i) := by
    rw [quotientProj_torusCoordinateLift]
    funext j
    fin_cases j
    rfl
  have hΔ (i : Fin (d + 1)) : Torus.quotientProj (Δ i) = 0 := by
    simp only [Δ, map_sub, hr, sub_self]
  unfold liftedProductPeetre torusProductPeetreAtBandwidth
  apply le_antisymm
  · apply iSup_le
    intro y
    apply le_iSup_of_le (fun i => y i - Δ i)
    have he (i : Fin (d + 1)) : Torus.quotientProj (y i - Δ i) = Torus.quotientProj (y i) := by
      rw [map_sub, hΔ, sub_zero]
    have hw (i : Fin (d + 1)) :
        torusBandwidthPeetreWeight (b i) a (x i) (y i) =
          torusBandwidthPeetreWeight (b i) a (r i) (y i - Δ i) := by
      unfold torusBandwidthPeetreWeight
      congr 3
      dsimp [Δ]
      congr 1
      abel
    change G (fun i => Torus.quotientProj (y i) 0) *
      (∏ i, torusBandwidthPeetreWeight (b i) a (x i) (y i)) ≤
      G (fun i => Torus.quotientProj (y i - Δ i) 0) *
        (∏ i, torusBandwidthPeetreWeight (b i) a (r i) (y i - Δ i))
    simp only [he, ← hw]
    exact le_rfl
  · apply iSup_le
    intro y
    apply le_iSup_of_le (fun i => y i + Δ i)
    have he (i : Fin (d + 1)) : Torus.quotientProj (y i + Δ i) = Torus.quotientProj (y i) := by
      rw [map_add, hΔ, add_zero]
    have hw (i : Fin (d + 1)) :
        torusBandwidthPeetreWeight (b i) a (r i) (y i) =
          torusBandwidthPeetreWeight (b i) a (x i) (y i + Δ i) := by
      unfold torusBandwidthPeetreWeight
      congr 3
      dsimp [Δ]
      congr 1
      abel
    change G (fun i => Torus.quotientProj (y i) 0) *
      (∏ i, torusBandwidthPeetreWeight (b i) a (r i) (y i)) ≤
      G (fun i => Torus.quotientProj (y i + Δ i) 0) *
        (∏ i, torusBandwidthPeetreWeight (b i) a (x i) (y i + Δ i))
    simp only [he, ← hw]
    exact le_rfl

/-- Translating an interval by a period leaves its torus probability
measure unchanged. -/
theorem torusIntervalProbability_add_period (a b : ℝ) (δ : Line)
    (hδ : Torus.quotientProj δ = 0) :
    torusIntervalProbability (a + δ 0) (b + δ 0) = torusIntervalProbability a b := by
  let Q : Line → UnitAddCircle := fun y => Torus.quotientProj y 0
  let τ : Line → Line := fun y => y + δ
  have hτ : MeasurePreserving τ (volume : Measure Line) volume := measurePreserving_add_right volume δ
  have hpre : τ ⁻¹' lineInterval (a + δ 0) (b + δ 0) = lineInterval a b := by
    ext y
    simp only [Set.mem_preimage, lineInterval, Set.mem_setOf_eq, Set.mem_Ioo, τ, PiLp.add_apply]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hmap : Measure.map τ ((volume : Measure Line).restrict (lineInterval a b)) =
      (volume : Measure Line).restrict (lineInterval (a + δ 0) (b + δ 0)) := by
    have hh := hτ.restrict_preimage (measurableSet_lineInterval (a + δ 0) (b + δ 0))
    rw [hpre] at hh
    exact hh.map_eq
  have hQ : Measurable Q := (measurable_pi_apply 0).comp Torus.measurable_quotientProj
  have hq : Q ∘ τ = Q := by
    funext y
    simp only [Function.comp_apply, Q, τ, map_add, hδ, Pi.add_apply, Pi.zero_apply, add_zero]
  unfold torusIntervalProbability
  have hlen : b + δ 0 - (a + δ 0) = b - a := by ring
  rw [hlen, ← hmap]
  change (ENNReal.ofReal (b - a))⁻¹ • Measure.map Q (Measure.map τ (volume.restrict (lineInterval a b))) =
    (ENNReal.ofReal (b - a))⁻¹ • Measure.map Q (volume.restrict (lineInterval a b))
  rw [Measure.map_map hQ hτ.measurable, hq]

/-- The noncentered strong maximal function at an arbitrary real lift,
with the supremum taken over all real product rectangles containing it. -/
noncomputable def liftedStrongMax {d : ℕ} (g : X d → ℝ≥0∞) (x : Fin (d + 1) → Line) : ℝ≥0∞ :=
  ⨆ a : Fin (d + 1) → ℝ, ⨆ b : Fin (d + 1) → ℝ,
    if (∀ i, a i < b i ∧ a i ≤ x i 0 ∧ x i 0 ≤ b i) then
      ∫⁻ z, g z ∂Measure.pi (fun i => torusIntervalProbability (a i) (b i))
    else 0

/-- The rational canonical-lift strong maximal value is bounded by the
ordinary real-rectangle supremum at every real lift. -/
theorem torusStrongMax_le_liftedStrongMax {d : ℕ} (g : X d → ℝ≥0∞)
    (x : Fin (d + 1) → Line) :
    torusStrongMax g (fun i => Torus.quotientProj (x i) 0) ≤ liftedStrongMax g x := by
  let r (i : Fin (d + 1)) := torusCoordinateLift (fun _ => Torus.quotientProj (x i) 0)
  let Δ (i : Fin (d + 1)) := x i - r i
  have hr (i : Fin (d + 1)) : Torus.quotientProj (r i) = Torus.quotientProj (x i) := by
    rw [quotientProj_torusCoordinateLift]
    funext j
    fin_cases j
    rfl
  have hΔ (i : Fin (d + 1)) : Torus.quotientProj (Δ i) = 0 := by
    simp only [Δ, map_sub, hr, sub_self]
  unfold torusStrongMax
  apply iSup_le
  intro a
  apply iSup_le
  intro b
  by_cases hx : (fun i => Torus.quotientProj (x i) 0) ∈
      {z : X d | ∀ i, (a i : ℝ) < torusCoordinateLift (fun _ => z i) 0 ∧
        torusCoordinateLift (fun _ => z i) 0 < (b i : ℝ)}
  · rw [Set.indicator_of_mem hx]
    unfold liftedStrongMax
    refine le_iSup_of_le (fun i => (a i : ℝ) + Δ i 0) (le_iSup_of_le (fun i => (b i : ℝ) + Δ i 0) ?_)
    have hb (i : Fin (d + 1)) : (a i : ℝ) + Δ i 0 < (b i : ℝ) + Δ i 0 ∧
        (a i : ℝ) + Δ i 0 ≤ x i 0 ∧ x i 0 ≤ (b i : ℝ) + Δ i 0 := by
      have hh := hx i
      change (a i : ℝ) < r i 0 ∧ r i 0 < (b i : ℝ) at hh
      simp only [Δ, PiLp.sub_apply]
      refine ⟨?_, ?_, ?_⟩ <;> linarith [hh.1, hh.2]
    rw [if_pos hb]
    have he : (fun i => torusIntervalProbability ((a i : ℝ) + Δ i 0) ((b i : ℝ) + Δ i 0)) =
        (fun i => torusIntervalProbability (a i) (b i)) := by
      funext i
      exact torusIntervalProbability_add_period _ _ (Δ i) (hΔ i)
    rw [he]
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

/-- Appendix A's scalar Peetre inequality at arbitrary real lifts, with the
strong maximal function taken over actual product rectangles. -/
theorem liftedPolynomial_productPeetre_endpoint {d : ℕ} {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (has : 1 ≤ a * σ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Fin (d + 1) → ℝ)
      (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ),
      (∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i) →
      ∀ x : Fin (d + 1) → Line,
        liftedProductPeetre b a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x ≤
          C * (liftedStrongMax (fun z => ‖torusFinitePolynomial S c z‖ₑ ^ σ) x) ^ σ⁻¹ := by
  obtain ⟨C, hC, h⟩ := torusPolynomial_productPeetreAtBandwidth_endpoint (d := d) ha hσ has
  refine ⟨C ^ σ⁻¹, ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ.le) hC, ?_⟩
  intro b S c hS x
  let G := fun z => ‖torusFinitePolynomial S c z‖ₑ
  let t : X d := fun i => Torus.quotientProj (x i) 0
  have hp := (h b S c hS t).trans (mul_le_mul_right
    (torusStrongMax_le_liftedStrongMax (fun z => G z ^ σ) x) C)
  have hh := ENNReal.rpow_le_rpow hp (inv_nonneg.mpr hσ.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hσ.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hσ.le)] at hh
  rw [liftedProductPeetre_eq_torus]
  exact hh

/-- Conversely every real rectangle average is represented by the torus
strong maximal function at the same torus point. -/
theorem liftedStrongMax_le_torusStrongMax {d : ℕ} (g : X d → ℝ≥0∞) (hg : Measurable g)
    (x : Fin (d + 1) → Line) :
    liftedStrongMax g x ≤ torusStrongMax g (fun i => Torus.quotientProj (x i) 0) := by
  let r (i : Fin (d + 1)) := torusCoordinateLift (fun _ => Torus.quotientProj (x i) 0)
  let Δ (i : Fin (d + 1)) := r i - x i
  have hr (i : Fin (d + 1)) : Torus.quotientProj (r i) = Torus.quotientProj (x i) := by
    rw [quotientProj_torusCoordinateLift]
    funext j
    fin_cases j
    rfl
  have hΔ (i : Fin (d + 1)) : Torus.quotientProj (Δ i) = 0 := by
    simp only [Δ, map_sub, hr, sub_self]
  unfold liftedStrongMax
  apply iSup_le
  intro a
  apply iSup_le
  intro b
  by_cases hab : ∀ i, a i < b i ∧ a i ≤ x i 0 ∧ x i 0 ≤ b i
  · rw [if_pos hab]
    have hb (i : Fin (d + 1)) : a i + Δ i 0 < b i + Δ i 0 := by
      have hh := hab i
      linarith [hh.1]
    have hbox (i : Fin (d + 1)) : a i + Δ i 0 ≤ r i 0 ∧ r i 0 ≤ b i + Δ i 0 := by
      have hh := hab i
      simp only [Δ, PiLp.sub_apply]
      constructor <;> linarith [hh.2.1, hh.2.2]
    have hh := torusRectangle_mean_le_strongMax (fun i => a i + Δ i 0) (fun i => b i + Δ i 0)
      (fun i => Torus.quotientProj (x i) 0) g hg hb hbox
    have he : (fun i => torusIntervalProbability (a i + Δ i 0) (b i + Δ i 0)) =
        (fun i => torusIntervalProbability (a i) (b i)) := by
      funext i
      exact torusIntervalProbability_add_period _ _ (Δ i) (hΔ i)
    rwa [he] at hh
  · simp [hab]

/-- The rational torus and arbitrary-real-lift strong maximal functions
are the same for measurable periodic inputs. -/
theorem liftedStrongMax_eq_torusStrongMax {d : ℕ} (g : X d → ℝ≥0∞) (hg : Measurable g)
    (x : Fin (d + 1) → Line) :
    liftedStrongMax g x = torusStrongMax g (fun i => Torus.quotientProj (x i) 0) :=
  le_antisymm (liftedStrongMax_le_torusStrongMax g hg x) (torusStrongMax_le_liftedStrongMax g x)

end SparseGridCertificate
