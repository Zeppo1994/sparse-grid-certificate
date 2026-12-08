import FunctionSpaces.Torus.FeffermanStein
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open MeasureTheory Set
open scoped ENNReal TorusHaar Topology

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- The open interval in the coordinate of the one-dimensional Euclidean space
used by the periodic maximal-function library. -/
def lineInterval (a b : ℝ) : Set Line := {y | y 0 ∈ Ioo a b}

theorem measurableSet_lineInterval (a b : ℝ) : MeasurableSet (lineInterval a b) :=
  measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable

theorem volume_lineInterval (a b : ℝ) : volume (lineInterval a b) = ENNReal.ofReal (b - a) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
    (measurableSet_lineInterval a b).nullMeasurableSet]
  have hset : (fun x : Fin 1 → ℝ => WithLp.toLp 2 x) ⁻¹' lineInterval a b =
      Set.pi Set.univ (fun _ : Fin 1 => Ioo a b) := by
    ext x
    simp [lineInterval, Fin.forall_fin_one]
  rw [hset, volume_pi_pi, Fin.prod_univ_one, Real.volume_Ioo]

private theorem line_dist (x y : Line) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem line_ball_eq_interval (x : Line) (r : ℝ) :
    Metric.ball x r = lineInterval (x 0 - r) (x 0 + r) := by
  ext y
  rw [Metric.mem_ball, line_dist]
  change |y 0 - x 0| < r ↔ x 0 - r < y 0 ∧ y 0 < x 0 + r
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Every mean on a bounded interval containing the point in its closure is
bounded by twice the centered Hardy–Littlewood maximal function. -/
theorem line_interval_average_le (g : Line → ℝ≥0∞) (x : Line) {a b : ℝ}
    (hab : a < b) (hax : a ≤ x 0) (hxb : x 0 ≤ b) :
    (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in lineInterval a b, g y ≤
      2 * Rd.maximalFunction g x := by
  have hr : 0 < b - a := sub_pos.mpr hab
  have hs : lineInterval a b ⊆ Metric.ball x (b - a) := by
    intro y hy
    change a < y 0 ∧ y 0 < b at hy
    rw [Metric.mem_ball, line_dist, abs_lt]
    exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hvol : volume (Metric.ball (0 : Line) (b - a)) = 2 * ENNReal.ofReal (b - a) := by
    rw [line_ball_eq_interval, volume_lineInterval]
    have he : (0 : Line) 0 + (b - a) - ((0 : Line) 0 - (b - a)) = 2 * (b - a) := by ring
    rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hn : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  calc
    _ ≤ (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Metric.ball x (b - a), g y :=
      by gcongr
    _ ≤ (ENNReal.ofReal (b - a))⁻¹ *
        (volume (Metric.ball (0 : Line) (b - a)) * Rd.maximalFunction g x) :=
      by
        gcongr
        exact Rd.setLIntegral_ball_le_mul_maximalFunction hr g x
    _ = _ := by
      rw [hvol]
      calc
        _ = ((ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (b - a)) *
            (2 * Rd.maximalFunction g x) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top, one_mul]

/-- The periodic Fefferman–Stein bound for any measurable sequence of
quantities dominated by the maximal functions of periodic lifts. -/
theorem periodic_dominated_sequence_bound {d : Type*} [Fintype d] {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q)
    (g : ℕ → UnitAddTorus d → ℝ≥0∞) (hg : ∀ j, AEMeasurable (g j) volume)
    (a : ℕ → EuclideanSpace ℝ d → ℝ≥0∞)
    (ha : ∀ j, AEMeasurable (a j) (volume.restrict (Torus.periodBox 0))) (C : ℝ≥0∞)
    (hdom : ∀ x j, a j x ≤ C * Rd.maximalFunction (fun y => g j (Torus.quotientProj y)) x) :
    eLpNorm (fun x => ENNReal.lqNorm q (fun j => a j x)) p
        (volume.restrict (Torus.periodBox 0)) ≤
      C * Torus.periodicFSConst d p q * eLpNorm (fun t => ENNReal.lqNorm q (fun j => g j t)) p volume := by
  let Mg (x : EuclideanSpace ℝ d) := ENNReal.lqNorm q
    (fun j => Rd.maximalFunction (fun y => g j (Torus.quotientProj y)) x)
  have hmono : eLpNorm (fun x => ENNReal.lqNorm q (fun j => a j x)) p
      (volume.restrict (Torus.periodBox 0)) ≤
        eLpNorm (fun x => C * Mg x) p (volume.restrict (Torus.periodBox 0)) := by
    apply eLpNorm_mono_eNorm (aemeasurable_lqNorm_comp ha q).aestronglyMeasurable
    intro x
    change ENNReal.lqNorm q (fun j => a j x) ≤ C * Mg x
    rw [← ENNReal.lqNorm_const_mul]
    exact ENNReal.lqNorm_mono (hdom x)
  apply hmono.trans
  rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp1), mul_assoc]
  gcongr
  exact Torus.feffermanStein_periodic hp1 hp hq1 g hg

/-- Lift a uniform scalar (L^p) bound on slices through a product measure. -/
theorem eLpNorm_prod_le_of_sections {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {η : Measure Z} [SFinite μ] [SFinite ν] [SFinite η]
    {p C : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hC : C ≠ ∞)
    {A : X × Z → ℝ≥0∞} {B : Y × Z → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (h : ∀ z, eLpNorm (fun x => A (x, z)) p μ ≤ C * eLpNorm (fun y => B (y, z)) p ν) :
    eLpNorm A p (μ.prod η) ≤ C * eLpNorm B p (ν.prod η) := by
  let t := p.toReal
  have ht : 0 < t := ENNReal.toReal_pos hp0 hp
  have hC' : C ^ t ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ht.le hC
  have hsection (z : Z) :
      (∫⁻ x, A (x, z) ^ t ∂μ) ≤ C ^ t * ∫⁻ y, B (y, z) ^ t ∂ν := by
    have hz := h z
    have hAz : Measurable (fun x => A (x, z)) := hA.comp measurable_prodMk_right
    have hBz : Measurable (fun y => B (y, z)) := hB.comp measurable_prodMk_right
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hAz.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hBz.aestronglyMeasurable] at hz
    change (∫⁻ x, A (x, z) ^ t ∂μ) ^ (1 / t) ≤ C * (∫⁻ y, B (y, z) ^ t ∂ν) ^ (1 / t) at hz
    have hz' := ENNReal.rpow_le_rpow hz ht.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel ht.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hz'
    exact hz'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hA.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hB.aestronglyMeasurable]
  change (∫⁻ w, A w ^ t ∂μ.prod η) ^ (1 / t) ≤ C * (∫⁻ w, B w ^ t ∂ν.prod η) ^ (1 / t)
  rw [lintegral_prod_symm' _ (hA.pow_const _), lintegral_prod_symm' _ (hB.pow_const _)]
  have hs : (∫⁻ z, ∫⁻ x, A (x, z) ^ t ∂μ ∂η) ≤
      C ^ t * ∫⁻ z, ∫⁻ y, B (y, z) ^ t ∂ν ∂η := by
    rw [← lintegral_const_mul' _ _ hC']
    exact lintegral_mono hsection
  refine (ENNReal.rpow_le_rpow hs (by positivity)).trans_eq ?_
  have hti : 0 ≤ 1 / t := by positivity
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hti, ← ENNReal.rpow_mul,
    mul_one_div_cancel ht.ne', ENNReal.rpow_one]

/-- The periodic vector-valued maximal inequality applies on one group of
coordinates of a product, with the same bound after integrating the other
coordinates. Taking `d = Fin 1` gives the directional step in Appendix A.3. -/
theorem periodic_slice_sequence_bound {d Z : Type*} [Fintype d] [MeasurableSpace Z]
    {η : Measure Z} [SFinite η] {p q : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q)
    (g : ℕ → UnitAddTorus d × Z → ℝ≥0∞) (hg : ∀ j, Measurable (g j))
    (a : ℕ → EuclideanSpace ℝ d × Z → ℝ≥0∞) (ha : ∀ j, Measurable (a j)) {C : ℝ≥0∞}
    (hC : C ≠ ∞)
    (hdom : ∀ x z j, a j (x, z) ≤ C * Rd.maximalFunction (fun y => g j (Torus.quotientProj y, z)) x) :
    eLpNorm (fun w => ENNReal.lqNorm q (fun j => a j w)) p
        ((volume.restrict (Torus.periodBox 0)).prod η) ≤
      (C * Torus.periodicFSConst d p q) *
        eLpNorm (fun w => ENNReal.lqNorm q (fun j => g j w)) p (volume.prod η) := by
  refine eLpNorm_prod_le_of_sections (zero_lt_one.trans hp1).ne' hp
    (ENNReal.mul_ne_top hC (Torus.periodicFSConst_ne_top hp1 hp hq1))
    (measurable_lqNorm_comp ha q) (measurable_lqNorm_comp hg q) (fun z => ?_)
  exact periodic_dominated_sequence_bound hp1 hp hq1
    (fun j w => g j (w, z)) (fun j => ((hg j).comp measurable_prodMk_right).aemeasurable)
    (fun j w => a j (w, z)) (fun j => ((ha j).comp measurable_prodMk_right).aemeasurable)
    C (fun x j => hdom x z j)

/-- The noncentered maximal function on the line, using open intervals with
rational endpoints. Real-endpoint intervals are recovered by enlargement. -/
noncomputable def rationalIntervalMax (g : Line → ℝ≥0∞) (x : Line) : ℝ≥0∞ :=
  ⨆ a : ℚ, ⨆ b : ℚ,
    (lineInterval a b).indicator
      (fun _ => (ENNReal.ofReal ((b : ℝ) - a))⁻¹ * ∫⁻ y in lineInterval a b, g y) x

theorem rationalIntervalMax_le_centered (g : Line → ℝ≥0∞) (x : Line) :
    rationalIntervalMax g x ≤ 2 * Rd.maximalFunction g x := by
  apply iSup_le
  intro a
  apply iSup_le
  intro b
  by_cases hx : x ∈ lineInterval a b
  · have hax : (a : ℝ) < x 0 := hx.1
    have hxb : x 0 < (b : ℝ) := hx.2
    rw [Set.indicator_of_mem hx]
    exact line_interval_average_le g x (hax.trans hxb) hax.le hxb.le
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

/-- Rational intervals dominate every real-endpoint interval mean, even at
an endpoint of that interval. -/
theorem line_interval_average_le_rationalMax (g : Line → ℝ≥0∞) (x : Line) {a b : ℝ}
    (hab : a < b) (hax : a ≤ x 0) (hxb : x 0 ≤ b) :
    (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in lineInterval a b, g y ≤ rationalIntervalMax g x := by
  let M := rationalIntervalMax g x
  by_cases hM : M = ∞
  · change _ ≤ M
    rw [hM]
    exact le_top
  · have hpos : 0 < b - a := sub_pos.mpr hab
    have heps (ε : ℝ) (hε : 0 < ε) :
        (∫⁻ y in lineInterval a b, g y) ≤ ENNReal.ofReal (b - a + ε) * M := by
      obtain ⟨a', ha₁, ha₂⟩ := exists_rat_btwn (show a - ε / 2 < a by linarith)
      obtain ⟨b', hb₁, hb₂⟩ := exists_rat_btwn (show b < b + ε / 2 by linarith)
      have hx : x ∈ lineInterval a' b' := ⟨ha₂.trans_le hax, hxb.trans_lt hb₁⟩
      have hlen : 0 < (b' : ℝ) - a' := sub_pos.mpr ((ha₂.trans hab).trans hb₁)
      have hm : (ENNReal.ofReal ((b' : ℝ) - a'))⁻¹ *
          ∫⁻ y in lineInterval a' b', g y ≤ M := by
        unfold M rationalIntervalMax
        refine le_iSup_of_le a' (le_iSup_of_le b' ?_)
        rw [Set.indicator_of_mem hx]
      have hincl : lineInterval a b ⊆ lineInterval a' b' :=
        fun _ hy => ⟨ha₂.trans hy.1, hy.2.trans hb₁⟩
      calc
        _ ≤ ∫⁻ y in lineInterval a' b', g y := lintegral_mono_set hincl
        _ ≤ ENNReal.ofReal ((b' : ℝ) - a') * M :=
          (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hlen).ne' ENNReal.ofReal_ne_top).mp hm
        _ ≤ _ := by
          gcongr
          linarith
    have ht : Filter.Tendsto (fun n : ℕ => b - a + 1 / ((n : ℝ) + 1)) Filter.atTop
        (𝓝 (b - a)) := by
      simpa using
        (tendsto_const_nhds (x := b - a)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht' : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal (b - a + 1 / ((n : ℝ) + 1)) * M) Filter.atTop
        (𝓝 (ENNReal.ofReal (b - a) * M)) :=
      (ENNReal.continuous_mul_const hM).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
    exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mpr
      (ge_of_tendsto ht' (Filter.Eventually.of_forall fun (n : ℕ) => by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        exact heps (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (by linarith))))

/-- The rational-interval representation is jointly measurable in the
evaluation point and in a measurable family of functions. -/
theorem measurable_rationalIntervalMax_family {Z : Type*} [MeasurableSpace Z]
    {g : Line × Z → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun w : Line × Z => rationalIntervalMax (fun y => g (y, w.2)) w.1) := by
  unfold rationalIntervalMax
  apply Measurable.iSup
  intro a
  apply Measurable.iSup
  intro b
  have hg' : Measurable (fun z : Z => ∫⁻ y in lineInterval a b, g (y, z)) :=
    hg.lintegral_prod_left'
  have hmean : Measurable (fun w : Line × Z =>
      (ENNReal.ofReal ((b : ℝ) - a))⁻¹ * ∫⁻ y in lineInterval a b, g (y, w.2)) :=
    measurable_const.mul (hg'.comp measurable_snd)
  exact hmean.indicator ((measurableSet_lineInterval a b).preimage measurable_fst)

/-- Taking a positive power inside both the sequence norm and the spatial
norm rescales both exponents by the same factor. -/
theorem eLpNorm_lqNorm_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : ℕ → X → ℝ≥0∞) (ha : ∀ j, AEMeasurable (a j) μ)
    (p q : ℝ≥0∞) {σ : ℝ} (hσ : 0 < σ) :
    eLpNorm (fun x => ENNReal.lqNorm q (fun j => a j x ^ σ)) p μ =
      eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => a j x))
        (p * ENNReal.ofReal σ) μ ^ σ := by
  have he (x : X) :
      ENNReal.lqNorm q (fun j => a j x ^ σ) =
        ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => a j x) ^ σ :=
    eLpNorm_fun_rpow (measurable_of_countable (fun j => a j x)).aemeasurable hσ q
  simp_rw [he]
  exact eLpNorm_fun_rpow (aemeasurable_lqNorm_comp ha _) hσ p

/-- The powered variant of the periodic Fefferman–Stein inequality, for
measurable quantities and almost everywhere dominating lifts. -/
theorem periodic_powered_sequence_bound {d : Type*} [Fintype d] {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {σ : ℝ} (hσ : 0 < σ)
    (g : ℕ → UnitAddTorus d → ℝ≥0∞) (hg : ∀ j, AEMeasurable (g j) volume)
    (a : ℕ → EuclideanSpace ℝ d → ℝ≥0∞)
    (ha : ∀ j, AEMeasurable (a j) (volume.restrict (Torus.periodBox 0))) (C : ℝ≥0∞)
    (hdom : ∀ x j, a j x ^ σ ≤ C *
      Rd.maximalFunction (fun y => g j (Torus.quotientProj y) ^ σ) x) :
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => a j x))
        (p * ENNReal.ofReal σ) (volume.restrict (Torus.periodBox 0)) ≤
      (C * Torus.periodicFSConst d p q) ^ (1 / σ) *
        eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => g j x))
          (p * ENNReal.ofReal σ) volume := by
  have h := periodic_dominated_sequence_bound hp1 hp hq1 (fun j x => g j x ^ σ)
    (fun j => (hg j).pow_const _) (fun j x => a j x ^ σ)
    (fun j => (ha j).pow_const _) C hdom
  rw [eLpNorm_lqNorm_rpow a ha p q hσ, eLpNorm_lqNorm_rpow g hg p q hσ] at h
  have hh := ENNReal.rpow_le_rpow h (show 0 ≤ 1 / σ by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / σ),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hσ.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at hh
  exact hh

end SparseGridCertificate
