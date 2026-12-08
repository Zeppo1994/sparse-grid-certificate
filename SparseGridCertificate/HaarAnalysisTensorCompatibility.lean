import SparseGridCertificate.HaarAnalysisTensorProjection

open MeasureTheory
open scoped ENNReal unitInterval Topology

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

/-- Almost-everywhere equality of measurable product functions can be checked
on almost every section. -/
theorem ae_eq_prod_of_ae_ae {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableEq E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f g : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = g (x, y)) : f =ᵐ[μ.prod ν] g := by
  let f' := hf.mk f
  let g' := hg.mk g
  have hfg : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f' (x, y) = g' (x, y) := by
    filter_upwards [h, Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with x hx hfx hgx
    filter_upwards [hx, hfx, hgx] with y h1 h2 h3
    exact h2.symm.trans (h1.trans h3)
  have he : f' =ᵐ[μ.prod ν] g' :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable
      hg.stronglyMeasurable_mk.measurable)).2 hfg
  exact hf.ae_eq_mk.trans (he.trans hg.ae_eq_mk.symm)


/-- Second-coordinate Haar blocks agree across exponents whenever the input
classes have the same representative almost everywhere. -/
theorem haarBlockSecond_ae_eq_of_ae_eq {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (j : ℕ) {f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))}
    {g : Lp 𝕜 q ((volume : Measure I).prod (volume : Measure I))}
    (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    haarBlockSecond hp j f =ᵐ[(volume : Measure I).prod (volume : Measure I)]
      haarBlockSecond hq j g := by
  let Ep := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let Eq := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hq
  let Fp := (haarBlock (𝕜 := 𝕜) (p := p) j).compLpL p (volume : Measure I) (Ep f)
  let Fq := (haarBlock (𝕜 := 𝕜) (p := q) j).compLpL q (volume : Measure I) (Eq g)
  have hfp : ∀ᵐ x ∂(volume : Measure I), ∀ᵐ y ∂(volume : Measure I),
      Ep f x y = f (x, y) := by
    simpa only [Ep, Lp.curryEquiv_apply] using Lp.ae_ae_curryₗᵢ_apply 𝕜 hp f
  have hfg' := Measure.ae_ae_of_ae_prod hfg
  have hfq : ∀ᵐ x ∂(volume : Measure I), ∀ᵐ y ∂(volume : Measure I),
      Eq g x y = g (x, y) := by
    simpa only [Eq, Lp.curryEquiv_apply] using Lp.ae_ae_curryₗᵢ_apply 𝕜 hq g
  have hcp : Fp =ᵐ[(volume : Measure I)] fun x => haarBlock j (Ep f x) :=
    (haarBlock (𝕜 := 𝕜) (p := p) j).coeFn_compLpL (Ep f)
  have hcq : Fq =ᵐ[(volume : Measure I)] fun x => haarBlock j (Eq g x) :=
    (haarBlock (𝕜 := 𝕜) (p := q) j).coeFn_compLpL (Eq g)
  have hip : ∀ᵐ x ∂(volume : Measure I), ∀ᵐ y ∂(volume : Measure I),
      Fp x y = haarBlockSecond hp j f (x, y) := by
    simpa only [Fp, Ep, haarBlockSecond, liftSecond] using
      Lp.ae_ae_curryEquiv_symm_apply 𝕜 hp Fp
  have hiq : ∀ᵐ x ∂(volume : Measure I), ∀ᵐ y ∂(volume : Measure I),
      Fq x y = haarBlockSecond hq j g (x, y) := by
    simpa only [Fq, Eq, haarBlockSecond, liftSecond] using
      Lp.ae_ae_curryEquiv_symm_apply 𝕜 hq Fq
  apply ae_eq_prod_of_ae_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [hfp, hfq, hfg', hcp, hcq, hip, hiq] with x hp' hq' hfgx hpx hqx hipx hiqx
  have hx : Ep f x =ᵐ[(volume : Measure I)] Eq g x := by
    filter_upwards [hp', hq', hfgx] with y h1 h2 h3
    exact h1.trans (h3.trans h2.symm)
  have hb := haarBlock_ae_eq_of_ae_eq j hx
  rw [hpx] at hipx
  rw [hqx] at hiqx
  filter_upwards [hipx, hb, hiqx] with y h1 h2 h3
  exact h1.symm.trans (h2.trans h3)


/-- Swapping the two unit-square coordinates as an Lp isometry. -/
def squareSwap {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) →ₗᵢ[𝕜]
      Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  Lp.compMeasurePreservingₗᵢ 𝕜 Prod.swap Measure.measurePreserving_swap

/-- Interchanging iterated Lp factors agrees with swapping the physical square. -/
theorem curry_squareSwap {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    (Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp) (squareSwap f) =
      TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
        ((Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp) f) := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
  let A := E.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (squareSwap (𝕜 := 𝕜) (p := p)).toContinuousLinearMap
  let B := S.toContinuousLinearEquiv.toContinuousLinearMap.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  have h : A = B := by
    apply Lp.continuousLinearMap_ext_indicatorConstLp_prod hp
    intro U V hU hV hμU hμV c
    change E (squareSwap (indicatorConstLp p (hU.prod hV) (Measure.prod_prod_ne_top hμU hμV) c)) =
      S (E (indicatorConstLp p (hU.prod hV) (Measure.prod_prod_ne_top hμU hμV) c))
    change E (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
      (indicatorConstLp p (hU.prod hV) (Measure.prod_prod_ne_top hμU hμV) c)) = _
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    simp only [Set.preimage_swap_prod, E, Lp.curryEquiv_apply, S, TauCeti.lpLpComm_apply]
    change (Lp.curryₗᵢ 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp)
      (indicatorConstLp p (hV.prod hU) (Measure.prod_prod_ne_top hμV hμU) c) =
      (TauCeti.minkowskiContraction 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p p)
      ((Lp.curryₗᵢ 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp)
        (indicatorConstLp p (hU.prod hV) (Measure.prod_prod_ne_top hμU hμV) c))
    rw [Lp.curryₗᵢ_indicatorConstLp_prod, Lp.curryₗᵢ_indicatorConstLp_prod,
      TauCeti.minkowskiContraction_indicatorConstLp le_rfl hp] <;> assumption
  exact congrArg (fun T => T f) h


/-- Swapping the coordinates twice is the identity on Lp. -/
theorem squareSwap_squareSwap {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    squareSwap (squareSwap f) = f := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  apply E.injective
  change E (squareSwap (squareSwap f)) = E f
  rw [curry_squareSwap hp, curry_squareSwap hp]
  rw [← TauCeti.lpLpComm_symm hp]
  exact LinearIsometryEquiv.symm_apply_apply _ _

/-- A first-coordinate operator is a second-coordinate operator conjugated
by the physical swap. -/
theorem liftFirst_eq_squareSwap_liftSecond {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftFirst hp L f = squareSwap (liftSecond hp L (squareSwap f)) := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
  apply E.injective
  change E (liftFirst hp L f) = E (squareSwap (liftSecond hp L (squareSwap f)))
  have hfirst : E (liftFirst hp L f) = S.symm (L.compLpL p (volume : Measure I) (S (E f))) := by
    dsimp only [E, S, liftFirst]
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hsecond (g : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
      E (liftSecond hp L g) = L.compLpL p (volume : Measure I) (E g) := by
    dsimp only [E, liftSecond]
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hfirst, curry_squareSwap hp, hsecond, curry_squareSwap hp]
  exact congrArg (fun T => T (L.compLpL p (volume : Measure I) (S (E f))))
    (TauCeti.lpLpComm_symm (𝕜 := 𝕜) (X := 𝕜) (μ := (volume : Measure I))
      (ν := (volume : Measure I)) hp)


/-- Coordinate swapping preserves common representatives across exponents. -/
theorem squareSwap_ae_eq_of_ae_eq {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))}
    {g : Lp 𝕜 q ((volume : Measure I).prod (volume : Measure I))}
    (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    squareSwap f =ᵐ[(volume : Measure I).prod (volume : Measure I)] squareSwap g := by
  have hf : squareSwap f =ᵐ[(volume : Measure I).prod (volume : Measure I)] f ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving f Measure.measurePreserving_swap
  have hg : squareSwap g =ᵐ[(volume : Measure I).prod (volume : Measure I)] g ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving g Measure.measurePreserving_swap
  exact hf.trans ((Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hfg).trans hg.symm)

/-- First-coordinate Haar blocks agree across exponents on common inputs. -/
theorem haarBlockFirst_ae_eq_of_ae_eq {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (j : ℕ) {f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))}
    {g : Lp 𝕜 q ((volume : Measure I).prod (volume : Measure I))}
    (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    liftFirst hp (haarBlock j) f =ᵐ[(volume : Measure I).prod (volume : Measure I)]
      liftFirst hq (haarBlock j) g := by
  rw [liftFirst_eq_squareSwap_liftSecond, liftFirst_eq_squareSwap_liftSecond]
  apply squareSwap_ae_eq_of_ae_eq
  exact haarBlockSecond_ae_eq_of_ae_eq hp hq j (squareSwap_ae_eq_of_ae_eq hfg)

/-- The actual tensor Haar blocks agree across exponents on common inputs. -/
theorem tensorHaarBlock_ae_eq_of_ae_eq {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (j k : ℕ) {f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))}
    {g : Lp 𝕜 q ((volume : Measure I).prod (volume : Measure I))}
    (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] g) :
    tensorHaarBlock hp j k f =ᵐ[(volume : Measure I).prod (volume : Measure I)]
      tensorHaarBlock hq j k g := by
  exact haarBlockFirst_ae_eq_of_ae_eq hp hq j (haarBlockSecond_ae_eq_of_ae_eq hp hq k hfg)


/-- The tensor square upper estimate for an L² class measured in a second
finite exponent, allowing an infinite right-hand side. -/
theorem eLpNorm_tensorHaarSquare_common_le {𝕜 : Type*} [RCLike 𝕜]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (g : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm (fun x => (∑' u : ℕ × ℕ,
      ‖tensorHaarBlock (p := 2) (by norm_num) u.2 u.1 g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q
      ((volume : Measure I).prod (volume : Measure I)) ≤
    (1 + 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)) *
      eLpNorm g q ((volume : Measure I).prod (volume : Measure I)) := by
  let μ := (volume : Measure I).prod (volume : Measure I)
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  by_cases hg : MemLp (fun x => g x) q μ
  · let gq : Lp 𝕜 q μ := hg.toLp _
    have hfg : ⇑g =ᵐ[μ] ⇑gq := hg.coeFn_toLp.symm
    have hsquare : (fun x => (∑' u : ℕ × ℕ,
        ‖tensorHaarBlock (p := 2) (by norm_num) u.2 u.1 g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[μ]
        fun x => (∑' u : ℕ × ℕ, ‖tensorHaarBlock hq u.2 u.1 gq x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
      filter_upwards [ae_all_iff.2 fun u : ℕ × ℕ =>
        tensorHaarBlock_ae_eq_of_ae_eq (by norm_num) hq u.2 u.1 hfg] with x hx
      simp only [hx]
    rw [eLpNorm_congr_ae hsquare]
    have hC : 0 ≤ (2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2 := sq_nonneg _
    calc
      _ ≤ 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2 * ‖gq‖) :=
        eLpNorm_tensorHaarSquare_tsum_le hq1 hq gq
      _ = (9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)) *
          eLpNorm g q μ := by
        rw [ENNReal.ofReal_mul hC, ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hfg]
        ring
      _ ≤ _ := by gcongr; exact le_add_left le_rfl
  · have htop : eLpNorm g q μ = ∞ :=
      top_unique (not_lt.mp ((memLp_iff_eLpNorm_of_ne_zero hq0).not.mp hg))
    rw [htop, ENNReal.mul_top]
    · exact le_top
    · simp

/-- The unconditional reverse tensor square inequality for L² classes at
arbitrary Hölder-conjugate exponents. -/
theorem eLpNorm_le_tensorHaarSquare_common {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hq1 : 1 < q) (hq : q ≠ ∞)
    (f : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm f p ((volume : Measure I).prod (volume : Measure I)) ≤
      (1 + 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)) *
      eLpNorm (fun x => (∑' u : ℕ × ℕ,
        ‖tensorHaarBlock (p := 2) (by norm_num) u.2 u.1 f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        ((volume : Measure I).prod (volume : Measure I)) := by
  let : Fact (1 ≤ q) := ⟨le_of_lt hq1⟩
  exact eLpNorm_le_tensorHaarSquare_of_dual_bound (eLpNorm_tensorHaarSquare_common_le hq1 hq) f


/-- The tensor square seminorm is subadditive when comparing a common L²
representative with two Lp inputs. -/
theorem eLpNorm_tensorHaarSquare_split {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f g : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    {g₂ : Lp 𝕜 2 ((volume : Measure I).prod (volume : Measure I))}
    (hg : g =ᵐ[(volume : Measure I).prod (volume : Measure I)] g₂) :
    eLpNorm (fun z => (∑' u : ℕ × ℕ,
      ‖tensorHaarBlock (p := 2) (by norm_num) u.2 u.1 g₂ z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        ((volume : Measure I).prod (volume : Measure I)) ≤
    eLpNorm (fun z => (∑' u : ℕ × ℕ,
      ‖tensorHaarBlock hp u.2 u.1 f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        ((volume : Measure I).prod (volume : Measure I)) +
    eLpNorm (fun z => (∑' u : ℕ × ℕ,
      ‖tensorHaarBlock hp u.2 u.1 (g - f) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        ((volume : Measure I).prod (volume : Measure I)) := by
  have hadd : ∀ᵐ z ∂((volume : Measure I).prod (volume : Measure I)), ∀ u : ℕ × ℕ,
      ‖tensorHaarBlock hp u.2 u.1 g z‖ₑ ≤
        ‖tensorHaarBlock hp u.2 u.1 f z‖ₑ + ‖tensorHaarBlock hp u.2 u.1 (g - f) z‖ₑ := by
    filter_upwards [ae_all_iff.2 fun u : ℕ × ℕ =>
      Lp.coeFn_add (tensorHaarBlock hp u.2 u.1 f) (tensorHaarBlock hp u.2 u.1 (g - f))] with z hz u
    have hb : tensorHaarBlock hp u.2 u.1 g =
        tensorHaarBlock hp u.2 u.1 f + tensorHaarBlock hp u.2 u.1 (g - f) := by
      change tensorHaarBlockL hp u.2 u.1 g = tensorHaarBlockL hp u.2 u.1 f +
        tensorHaarBlockL hp u.2 u.1 (g - f)
      rw [← map_add]
      simp
    rw [hb, hz u]
    exact eNorm_add_le _ _
  have hg₂ := ae_all_iff.2 fun u : ℕ × ℕ =>
    tensorHaarBlock_ae_eq_of_ae_eq hp (by norm_num) u.2 u.1 hg
  refine (eLpNorm_mono_eNorm_ae ((AEMeasurable.tsum fun u : ℕ × ℕ =>
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable ?_).trans
      (eLpNorm_add_le Fact.out)
  filter_upwards [hadd, hg₂] with z hz hz₂
  simp only [Pi.add_apply, eNorm_eq_self]
  have key := ENNReal.Lp_add_le_tsum (fun u : ℕ × ℕ => ‖tensorHaarBlock hp u.2 u.1 f z‖ₑ)
    (fun u : ℕ × ℕ => ‖tensorHaarBlock hp u.2 u.1 (g - f) z‖ₑ) one_le_two
  simp only [ENNReal.rpow_two, one_div] at key
  refine le_trans ?_ key
  gcongr with u
  rw [← hz₂ u]
  exact hz u


/-- The reverse tensor Haar square inequality for every Lp class when p and q
are Hölder conjugate and 1 < p,q < ∞. -/
theorem eLpNorm_le_tensorHaarSquare {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) (hq : q ≠ ∞)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    eLpNorm f p ((volume : Measure I).prod (volume : Measure I)) ≤
      (1 + 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)) *
      eLpNorm (fun z => (∑' u : ℕ × ℕ,
        ‖tensorHaarBlock hp u.2 u.1 f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        ((volume : Measure I).prod (volume : Measure I)) := by
  let μ := (volume : Measure I).prod (volume : Measure I)
  let C : ℝ≥0∞ := 1 + 9 * ENNReal.ofReal ((2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1)) ^ 2)
  let C' : ℝ≥0∞ := 9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2)
  have hup (u : Lp 𝕜 p μ) :
      eLpNorm (fun z => (∑' i : ℕ × ℕ, ‖tensorHaarBlock hp i.2 i.1 u z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤
        C' * ‖u‖ₑ := by
    have h := eLpNorm_tensorHaarSquare_tsum_le hp1 hp u
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm] at h
    simpa only [C', mul_assoc] using h
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let K : ℝ≥0∞ := C * C' + 1
  have hK : K ≠ ∞ := by simp [K, C, C', ENNReal.mul_eq_top]
  obtain ⟨g, hg₂, hfg⟩ := EMetric.mem_closure_iff.1 (Lp.dense_setOf_memLp hp 2 f)
    (ε / K) (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') hK)
  let g₂ : Lp 𝕜 2 μ := hg₂.toLp g
  have hg : g =ᵐ[μ] g₂ := hg₂.coeFn_toLp.symm
  have hfg' : ‖f - g‖ₑ ≤ ε / K := ((eDist_eq_eNorm_sub f g).symm.trans_lt hfg).le
  have hgf : ‖g - f‖ₑ ≤ ε / K := by rwa [← eNorm_neg, neg_sub]
  have hS₁ := eLpNorm_tensorHaarSquare_split hp f g hg
  have hS₂ : eLpNorm (fun z => (∑' i : ℕ × ℕ,
      ‖tensorHaarBlock hp i.2 i.1 (g - f) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤
      C' * (ε / K) := (hup (g - f)).trans (mul_le_mul_right hgf _)
  change eLpNorm f p μ ≤ C * eLpNorm (fun z => (∑' i : ℕ × ℕ,
      ‖tensorHaarBlock hp i.2 i.1 f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ + ε
  rw [← Lp.eNorm_def]
  calc
    ‖f‖ₑ = ‖g + (f - g)‖ₑ := by rw [add_sub_cancel]
    _ ≤ eLpNorm g₂ p μ + ε / K := by
      refine (eNorm_add_le _ _).trans (add_le_add (le_of_eq ?_) hfg')
      rw [Lp.eNorm_def, eLpNorm_congr_ae hg]
    _ ≤ C * (eLpNorm (fun z => (∑' i : ℕ × ℕ,
        ‖tensorHaarBlock hp i.2 i.1 f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ + C' * (ε / K)) + ε / K := by
      gcongr
      exact (eLpNorm_le_tensorHaarSquare_common hq1 hq g₂).trans
        (mul_le_mul_right (hS₁.trans (add_le_add le_rfl hS₂)) _)
    _ = C * eLpNorm (fun z => (∑' i : ℕ × ℕ,
        ‖tensorHaarBlock hp i.2 i.1 f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ + K * (ε / K) := by ring
    _ ≤ _ := by gcongr; exact ENNReal.mul_div_le

end
end SparseGridCertificate
