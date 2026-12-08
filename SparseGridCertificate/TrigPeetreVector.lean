import SparseGridCertificate.PeriodicPeetreVector
import SparseGridCertificate.TrigTensorVector
import SparseGridCertificate.PeriodicDirectionalMaximal

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

variable {d : Type*} [Fintype d]

/-- The periodic vector Peetre bound remains uniform when the sequence
components have independently chosen bandwidth levels. -/
theorem trigPeriodicBand_vectorPeetre_le {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {a σ : ℝ}
    (hσ : 1 < σ) (hs : (Fintype.card d : ℝ) < a * σ) (M : ℕ) (hM : a * σ ≤ M)
    (levels : ℕ → ℕ) (S : ℕ → Finset (d → ℤ)) (c : ℕ → (d → ℤ) → ℂ)
    (hS : ∀ i n, n ∈ S i → ‖Torus.latticeVec n‖ ≤ (2 : ℝ) ^ (levels i + 1)) :
    let G (i : ℕ) (t : UnitAddTorus d) := ∑ n ∈ S i, c i n * UnitAddTorus.mFourier n t
    let P (i : ℕ) (x : EuclideanSpace ℝ d) :=
      periodicPeetre (levels i) a (fun y => G i (Torus.quotientProj y)) x
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => P i x))
        (p * ENNReal.ofReal σ) (volume.restrict (Torus.periodBox 0)) ≤
      (periodicPeetreConst d M (a * σ) σ * Torus.periodicFSConst d p q) ^ (1 / σ) *
        eLpNorm (fun t => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => ‖G i t‖ₑ))
          (p * ENNReal.ofReal σ) volume := by
  let G (i : ℕ) (t : UnitAddTorus d) := ∑ n ∈ S i, c i n * UnitAddTorus.mFourier n t
  let P (i : ℕ) (x : EuclideanSpace ℝ d) := periodicPeetre (levels i) a (fun y => G i (Torus.quotientProj y)) x
  have hG (i : ℕ) : Continuous (G i) :=
    continuous_finsetSum _ (fun n _ => continuous_const.mul (UnitAddTorus.mFourier n).continuous)
  refine periodic_powered_sequence_bound hp1 hp hq1 (zero_lt_one.trans hσ)
    (fun i t => ‖G i t‖ₑ) (fun i => (hG i).enorm.measurable.aemeasurable) P
    (fun i => (measurable_periodicPeetre (levels i) a _).aemeasurable) _ ?_
  intro x i
  change periodicPeetre (levels i) a (fun y => G i (Torus.quotientProj y)) x ^ σ ≤ _
  unfold periodicPeetre
  rw [ENNReal.iSup_rpow_of_pos (zero_lt_one.trans hσ)]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hσ).le,
    ENNReal.inv_rpow, ← ENNReal.rpow_mul]
  exact iSup_le (fun y => periodicPolynomial_peetre_le (levels i) M hs hσ hM (S i) (c i) (hS i) x y)

/-- The arbitrary-band vector Peetre estimate on the one-dimensional torus,
with no dependence on the individual bandwidth levels. -/
theorem trigCircleTorusBand_vectorPeetre_le {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {a σ : ℝ}
    (hσ : 1 < σ) (hs : 1 < a * σ) (M : ℕ) (hM : a * σ ≤ M)
    (levels : ℕ → ℕ) (S : ℕ → Finset (Fin 1 → ℤ)) (c : ℕ → (Fin 1 → ℤ) → ℂ)
    (hS : ∀ i n, n ∈ S i → ‖Torus.latticeVec n‖ ≤ (2 : ℝ) ^ (levels i + 1)) :
    let G (i : ℕ) (t : UnitAddTorus (Fin 1)) := ∑ n ∈ S i, c i n * UnitAddTorus.mFourier n t
    let P (i : ℕ) (t : UnitAddTorus (Fin 1)) :=
      periodicPeetre (levels i) a (fun y => G i (Torus.quotientProj y)) (torusCoordinateLift t)
    eLpNorm (fun t => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => P i t))
        (p * ENNReal.ofReal σ) volume ≤
      (periodicPeetreConst (Fin 1) M (a * σ) σ * Torus.periodicFSConst (Fin 1) p q) ^ (1 / σ) *
        eLpNorm (fun t => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => ‖G i t‖ₑ))
          (p * ENNReal.ofReal σ) volume := by
  let G (i : ℕ) (t : UnitAddTorus (Fin 1)) := ∑ n ∈ S i, c i n * UnitAddTorus.mFourier n t
  let P (i : ℕ) (t : UnitAddTorus (Fin 1)) :=
    periodicPeetre (levels i) a (fun y => G i (Torus.quotientProj y)) (torusCoordinateLift t)
  have hP (i : ℕ) : Measurable (P i) :=
    (measurable_periodicPeetre (levels i) a _).comp measurable_torusCoordinateLift
  have hsum : Measurable (fun t => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => P i t)) :=
    measurable_lqNorm_comp hP _
  have he : (fun x : EuclideanSpace ℝ (Fin 1) =>
      ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => P i (Torus.quotientProj x))) =ᵐ[
        volume.restrict (Torus.periodBox 0)]
      (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ)
        (fun i => periodicPeetre (levels i) a (fun y => G i (Torus.quotientProj y)) x)) := by
    filter_upwards [torusCoordinateLift_quotientProj_ae] with x hx
    simp only [P, hx, id_eq]
  have h := trigPeriodicBand_vectorPeetre_le (d := Fin 1) hp1 hp hq1 hσ (by simpa using hs)
    M hM levels S c hS
  change eLpNorm (fun t => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => P i t))
    (p * ENNReal.ofReal σ) volume ≤ _
  rw [← eLpNorm_comp_measurePreserving hsum.aestronglyMeasurable
    (Torus.measurePreserving_quotientProj_periodBox (0 : Fin 1 → ℝ))]
  simp only [Function.comp_def]
  rw [eLpNorm_congr_ae he]
  exact h

/-- The uniform vector Peetre bound for the manuscript's sharp circle
frequency bands, with arbitrary levels in the sequence. -/
theorem trigCircleBand_vectorPeetre_le {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {a σ : ℝ}
    (hσ : 1 < σ) (hs : 1 < a * σ) (M : ℕ) (hM : a * σ ≤ M)
    (levels : ℕ → ℕ) (c : ℕ → ℤ → ℂ) :
    let G (i : ℕ) := circleBandPolynomial (levels i) (c i)
    let P (i : ℕ) (t : UnitAddTorus (Fin 1)) :=
      periodicPeetre (levels i) a (G i ∘ Torus.quotientProj) (torusCoordinateLift t)
    eLpNorm (fun t => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => P i t))
        (p * ENNReal.ofReal σ) volume ≤
      (periodicPeetreConst (Fin 1) M (a * σ) σ * Torus.periodicFSConst (Fin 1) p q) ^ (1 / σ) *
        eLpNorm (fun t => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => ‖G i t‖ₑ))
          (p * ENNReal.ofReal σ) volume := by
  have h := trigCircleTorusBand_vectorPeetre_le hp1 hp hq1 hσ hs M hM levels
    (fun i => (frequencyBand (levels i)).image (fun n => ![n])) (fun i n => c i (n 0))
    (fun i n hn => circleBandPolynomial_support (levels i) n hn)
  simpa only [← circleBandPolynomial_eq_finset, Function.comp_def] using h

/-- The periodic Peetre supremum on the circle is measurable, even for an
arbitrary input function. -/
theorem measurable_trigCirclePeetre (k : ℕ) (a : ℝ) (f : UnitAddCircle → ℂ) :
    Measurable (trigCirclePeetre k a f) := by
  have hl : Continuous trigRealLinePoint := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id)
  exact (measurable_periodicPeetre k a (trigCircleLift f)).comp
    (hl.measurable.comp (measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)))

/-- Evaluation is a measure-preserving equivalence between the one-coordinate
torus and its circle coordinate. -/
theorem trigCircleTorus_eval_measurePreserving :
    MeasurePreserving (fun t : UnitAddTorus (Fin 1) => t 0) volume
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  exact measurePreserving_eval (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) 0

/-- Passing between a scalar circle function and its one-coordinate torus
form preserves the Peetre supremum. -/
theorem trigCirclePeetre_eq_circleTorus (k : ℕ) (a : ℝ) (f : UnitAddCircle → ℂ)
    (t : UnitAddTorus (Fin 1)) :
    trigCirclePeetre k a f (t 0) =
      periodicPeetre k a ((fun z : UnitAddTorus (Fin 1) => f (z 0)) ∘ Torus.quotientProj)
        (torusCoordinateLift t) := by
  have hpoint : torusCoordinateLift t = trigRealLinePoint (AddCircle.equivIco 1 0 (t 0)) := by
    apply PiLp.ext
    intro i
    fin_cases i
    rfl
  rw [hpoint]
  rfl

/-- The arbitrary-level sharp-band vector Peetre estimate on the actual
scalar circle, in the coordinates used by the sampled interpolant. -/
theorem trigScalarCircleBand_vectorPeetre_le {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {a σ : ℝ}
    (hσ : 1 < σ) (hs : 1 < a * σ) (M : ℕ) (hM : a * σ ≤ M)
    (levels : ℕ → ℕ) (c : ℕ → ℤ → ℂ) :
    let F (i : ℕ) (x : UnitAddCircle) := ∑ n ∈ frequencyBand (levels i), c i n * AddCircle.fourier n x
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ)
      (fun i => trigCirclePeetre (levels i) a (F i) x))
        (p * ENNReal.ofReal σ) AddCircle.haarAddCircle ≤
      (periodicPeetreConst (Fin 1) M (a * σ) σ * Torus.periodicFSConst (Fin 1) p q) ^ (1 / σ) *
        eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => ‖F i x‖ₑ))
          (p * ENNReal.ofReal σ) AddCircle.haarAddCircle := by
  let F (i : ℕ) (x : UnitAddCircle) := ∑ n ∈ frequencyBand (levels i), c i n * AddCircle.fourier n x
  have hF (i : ℕ) : Continuous (F i) := by
    apply continuous_finsetSum
    intro n hn
    exact continuous_const.mul (AddCircle.fourier n).continuous
  have hP : Measurable (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ)
      (fun i => trigCirclePeetre (levels i) a (F i) x)) :=
    measurable_lqNorm_comp (fun i => measurable_trigCirclePeetre (levels i) a (F i)) _
  have hG : Measurable (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => ‖F i x‖ₑ)) :=
    measurable_lqNorm_comp (fun i => (hF i).enorm.measurable) _
  have h := trigCircleBand_vectorPeetre_le hp1 hp hq1 hσ hs M hM levels c
  change eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ)
      (fun i => trigCirclePeetre (levels i) a (F i) x)) (p * ENNReal.ofReal σ) _ ≤ _
  rw [← eLpNorm_comp_measurePreserving hP.aestronglyMeasurable trigCircleTorus_eval_measurePreserving,
    ← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable trigCircleTorus_eval_measurePreserving]
  simp only [Function.comp_def, trigCirclePeetre_eq_circleTorus]
  exact h

/-- The circle Peetre supremum commutes with a scalar multiplier. -/
theorem trigCirclePeetre_const_mul (k : ℕ) (a : ℝ) (z : ℂ)
    (f : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    trigCirclePeetre k a (fun y => z * f y) x = ‖z‖ₑ * trigCirclePeetre k a f x := by
  simp only [trigCirclePeetre, periodicPeetre, trigCircleLift, eNorm_mul,
    mul_assoc, ENNReal.mul_iSup]

/-- The vector Peetre inequality also permits an independent scalar weight
on every sharp frequency component. -/
theorem trigScalarCircleBand_weighted_vectorPeetre_le {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {a σ : ℝ}
    (hσ : 1 < σ) (hs : 1 < a * σ) (M : ℕ) (hM : a * σ ≤ M)
    (levels : ℕ → ℕ) (c : ℕ → ℤ → ℂ) (z : ℕ → ℂ) :
    let F (i : ℕ) (x : UnitAddCircle) := ∑ n ∈ frequencyBand (levels i), c i n * AddCircle.fourier n x
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ)
      (fun i => ‖z i‖ₑ * trigCirclePeetre (levels i) a (F i) x))
        (p * ENNReal.ofReal σ) AddCircle.haarAddCircle ≤
      (periodicPeetreConst (Fin 1) M (a * σ) σ * Torus.periodicFSConst (Fin 1) p q) ^ (1 / σ) *
        eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun i => ‖z i‖ₑ * ‖F i x‖ₑ))
          (p * ENNReal.ofReal σ) AddCircle.haarAddCircle := by
  let F (i : ℕ) (x : UnitAddCircle) := ∑ n ∈ frequencyBand (levels i), c i n * AddCircle.fourier n x
  have he (i : ℕ) : (fun x : UnitAddCircle => ∑ n ∈ frequencyBand (levels i),
      (z i * c i n) * AddCircle.fourier n x) = fun x => z i * F i x := by
    funext x
    simp only [F, Finset.mul_sum, mul_assoc]
  have h := trigScalarCircleBand_vectorPeetre_le hp1 hp hq1 hσ hs M hM levels (fun i n => z i * c i n)
  change eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ)
      (fun i => ‖z i‖ₑ * trigCirclePeetre (levels i) a (F i) x))
        (p * ENNReal.ofReal σ) AddCircle.haarAddCircle ≤ _
  have heval (i : ℕ) (x : UnitAddCircle) :
      (∑ n ∈ frequencyBand (levels i), (z i * c i n) * AddCircle.fourier n x) = z i * F i x :=
    congrFun (he i) x
  dsimp only at h
  simp_rw [he, trigCirclePeetre_const_mul, heval, eNorm_mul] at h
  exact h

/-- The hierarchy vector estimate for arbitrary independently chosen sharp
bands, with the two adjacent sample-level weights explicit. -/
theorem trigDifference_vector_sharpBand_le (p a σ : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ → ℕ) (c : ℕ → ℤ → ℂ),
      let F (i : ℕ) (x : UnitAddCircle) := ∑ n ∈ frequencyBand (k i), c i n * AddCircle.fourier n x
      eLpNorm (fun x => (∑' i, ‖trigDifference (j i) (F i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        B * (eLpNorm (fun x => (∑' i,
          (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * ‖F i x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
            (ENNReal.ofReal p) AddCircle.haarAddCircle +
          eLpNorm (fun x => (∑' i,
          (ENNReal.ofReal (((2 : ℝ) ^ (k i - (j i - 1))) ^ a) * ‖F i x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
            (ENNReal.ofReal p) AddCircle.haarAddCircle) := by
  let p₀ := ENNReal.ofReal (p / σ)
  let q₀ := ENNReal.ofReal (2 / σ)
  let D := (periodicPeetreConst (Fin 1) M (a * σ) σ * Torus.periodicFSConst (Fin 1) p₀ q₀) ^ (1 / σ)
  have hσ0 := zero_lt_one.trans hσ
  have hp0 := hσ0.trans hσp
  have hp₁ : 1 < p₀ := by
    dsimp [p₀]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ((one_lt_div hσ0).mpr hσp)
  have hq₁ : 1 < q₀ := by
    dsimp [q₀]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ((one_lt_div hσ0).mpr hσ₂)
  have hpw : p₀ * ENNReal.ofReal σ = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp0.le hσ0.le), div_mul_cancel₀ _ hσ0.ne']
  have hqw : q₀ * ENNReal.ofReal σ = 2 := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) hσ0.le), div_mul_cancel₀ _ hσ0.ne', ENNReal.ofReal_ofNat]
  have hD : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (periodicPeetreConst_ne_top (d := Fin 1) M (by simpa using hs) hσ)
      (Torus.periodicFSConst_ne_top hp₁ ENNReal.ofReal_ne_top hq₁))
  obtain ⟨C, hC, hdiff⟩ := trigDifference_vector_peetre_le p a hp ha m hm hpm
  refine ⟨C * D, ENNReal.mul_ne_top hC hD, ?_⟩
  intro j k c
  let F (i : ℕ) (x : UnitAddCircle) := ∑ n ∈ frequencyBand (k i), c i n * AddCircle.fourier n x
  let w (l : ℕ → ℕ) (i : ℕ) : ℝ := ((2 : ℝ) ^ (k i - l i)) ^ a
  have hw (l : ℕ → ℕ) (i : ℕ) : ‖((w l i : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (w l i) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hpeetre (l : ℕ → ℕ) := trigScalarCircleBand_weighted_vectorPeetre_le
    hp₁ ENNReal.ofReal_ne_top hq₁ hσ hs M hM k c (fun i => (w l i : ℂ))
  have hP (l : ℕ → ℕ) :
      eLpNorm (fun x => (∑' i, (ENNReal.ofReal (w l i) * trigCirclePeetre (k i) a (F i) x) ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        D * eLpNorm (fun x => (∑' i, (ENNReal.ofReal (w l i) * ‖F i x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    have h := hpeetre l
    dsimp only at h
    rw [hpw, hqw] at h
    simp_rw [hw l, ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp)] at h
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two] at h
    simpa only [D, one_div] using h
  have h := hdiff j k F
  calc
    _ ≤ C * (_ + _) := h
    _ ≤ C * (D * _ + D * _) := mul_le_mul_right (add_le_add (hP j) (hP (fun i => j i - 1))) _
    _ = _ := by dsimp [w, F]; simp only [← mul_add, mul_assoc]

/-- The previous sample level changes the bandwidth growth factor by at most
one dyadic power. -/
theorem trigBandGrowth_previous_le (a : ℝ) (ha : 0 ≤ a) (j k : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ (k - (j - 1))) ^ a) ≤
      ENNReal.ofReal ((2 : ℝ) ^ a) * ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) := by
  have he : k - (j - 1) ≤ (k - j) + 1 := by omega
  have hb : (2 : ℝ) ^ (k - (j - 1)) ≤ 2 ^ ((k - j) + 1) :=
    pow_le_pow_right₀ (by norm_num) he
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ (k - (j - 1))) hb ha
  rw [pow_succ, Real.mul_rpow (by positivity) (by positivity)] at hh
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm] using hh)

/-- The exact hierarchy differences satisfy the one-axis sharp-band vector
estimate with a single bandwidth-to-mesh weight. -/
theorem trigDifference_vector_sharpBand_oneWeight_le (p a σ : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ → ℕ) (c : ℕ → ℤ → ℂ),
      let F (i : ℕ) (x : UnitAddCircle) := ∑ n ∈ frequencyBand (k i), c i n * AddCircle.fourier n x
      eLpNorm (fun x => (∑' i, ‖trigDifference (j i) (F i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        B * eLpNorm (fun x => (∑' i,
          (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * ‖F i x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
            (ENNReal.ofReal p) AddCircle.haarAddCircle := by
  obtain ⟨C, hC, h⟩ := trigDifference_vector_sharpBand_le p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  let Q : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ a)
  refine ⟨C * (1 + Q), ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩), ?_⟩
  intro j k c
  let F (i : ℕ) (x : UnitAddCircle) := ∑ n ∈ frequencyBand (k i), c i n * AddCircle.fourier n x
  let U : UnitAddCircle → ℝ≥0∞ := fun x => (∑' i,
    (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * ‖F i x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)
  let V : UnitAddCircle → ℝ≥0∞ := fun x => (∑' i,
    (ENNReal.ofReal (((2 : ℝ) ^ (k i - (j i - 1))) ^ a) * ‖F i x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)
  have hF (i : ℕ) : Continuous (F i) := by
    apply continuous_finsetSum
    intro n hn
    exact continuous_const.mul (AddCircle.fourier n).continuous
  have hV : AEStronglyMeasurable V AddCircle.haarAddCircle := by
    apply Measurable.aestronglyMeasurable
    dsimp [V]
    apply Measurable.pow_const
    apply Measurable.tsum
    intro i
    exact ((hF i).enorm.measurable.const_mul _).pow_const 2
  have hpoint (x : UnitAddCircle) : V x ≤ Q * U x := by
    dsimp [V, U]
    calc
      _ ≤ (∑' i, (Q * (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * ‖F i x‖ₑ)) ^ 2) ^ (2⁻¹ : ℝ) := by
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        apply ENNReal.tsum_le_tsum
        intro i
        apply ENNReal.pow_le_pow_left
        exact (mul_le_mul_left (trigBandGrowth_previous_le a ha (j i) (k i)) _).trans_eq (by rw [mul_assoc])
      _ = _ := ENNReal.tsum_mul_sq_rpow_inv_two Q _
  have hVU : eLpNorm V (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      Q * eLpNorm U (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    calc
      _ ≤ eLpNorm (fun x => Q * U x) _ _ := by
        apply eLpNorm_mono_eNorm hV
        intro x
        simpa only [eNorm_eq_self] using hpoint x
      _ = _ := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)
  have hh := h j k c
  calc
    _ ≤ C * (eLpNorm U _ _ + eLpNorm V _ _) := hh
    _ ≤ C * (eLpNorm U _ _ + Q * eLpNorm U _ _) := mul_le_mul_right (add_le_add_right hVU _) _
    _ = _ := by dsimp [F, U, Q]; simp only [one_add_mul, one_mul, mul_assoc]

/-- The weighted input square function for band-limited circle sections. -/
noncomputable def trigProductBandInputSquare (a : ℝ) (j k : ℕ → ℕ)
    (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ) (w : UnitAddCircle × UnitAddCircle) : ℝ≥0∞ :=
  (∑' i, (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * ‖f i w‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)

/-- The weighted input square function is jointly measurable for continuous
families. -/
theorem measurable_trigProductBandInputSquare (a : ℝ) (j k : ℕ → ℕ)
    (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ) (hf : ∀ i, Continuous (f i)) :
    Measurable (trigProductBandInputSquare a j k f) := by
  unfold trigProductBandInputSquare
  apply Measurable.pow_const
  apply Measurable.tsum
  intro i
  exact ((hf i).enorm.measurable.const_mul _).pow_const 2

set_option maxHeartbeats 1000000 in
/-- The one-axis sharp-band vector estimate on the two-dimensional product,
for sections with independently chosen sharp frequency levels. -/
theorem trigDifference_product_sharpBand_le (p a σ : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ → ℕ)
      (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ), (∀ i, Continuous (f i)) →
      (∀ i y, ∃ c : ℤ → ℂ, ∀ x, f i (x, y) =
        ∑ n ∈ frequencyBand (k i), c n * AddCircle.fourier n x) →
      eLpNorm (trigProductDifferenceSquare j f) (ENNReal.ofReal p)
          ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) ≤
        B * eLpNorm (trigProductBandInputSquare a j k f) (ENNReal.ofReal p)
          ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) := by
  obtain ⟨B, hB, hslice⟩ := trigDifference_vector_sharpBand_oneWeight_le p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  refine ⟨B, hB, ?_⟩
  intro j k f hf hband
  let μ := (AddCircle.haarAddCircle : Measure UnitAddCircle).prod (AddCircle.haarAddCircle : Measure UnitAddCircle)
  let U := trigProductDifferenceSquare j f
  let V := trigProductBandInputSquare a j k f
  have hU : AEStronglyMeasurable U μ := (measurable_trigProductDifferenceSquare j f hf).aestronglyMeasurable
  have hV : AEStronglyMeasurable V μ := (measurable_trigProductBandInputSquare a j k f hf).aestronglyMeasurable
  have hsec (y : UnitAddCircle) : eLpNorm (fun x => U (x, y)) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      B * eLpNorm (fun x => V (x, y)) (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    let c : ℕ → ℤ → ℂ := fun i => Classical.choose (hband i y)
    let g : ℕ → UnitAddCircle → ℂ := fun i x => ∑ n ∈ frequencyBand (k i), c i n * AddCircle.fourier n x
    have he : g = fun i x => f i (x, y) := by
      funext i x
      exact (Classical.choose_spec (hband i y) x).symm
    have hh := hslice j k c
    change eLpNorm (fun x => (∑' i, ‖trigDifference (j i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      B * eLpNorm (fun x => (∑' i,
        (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * ‖g i x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
        (ENNReal.ofReal p) AddCircle.haarAddCircle at hh
    rw [he] at hh
    change eLpNorm (fun x => (∑' i, ‖trigDifference (j i) (fun z => f i (z, y)) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      B * eLpNorm (fun x => (∑' i,
        (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) * ‖f i (x, y)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
        (ENNReal.ofReal p) AddCircle.haarAddCircle
    exact hh
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hU,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hV]
  calc
    _ ≤ eLpNorm (fun y => B * eLpNorm (fun x => V (x, y)) (ENNReal.ofReal p) AddCircle.haarAddCircle)
        (ENNReal.ofReal p) AddCircle.haarAddCircle := by
      apply eLpNorm_mono_eNorm hU.eLpNorm_prod_left
      intro y
      simpa only [eNorm_eq_self] using hsec y
    _ = _ := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)

/-- The hierarchy-difference square function in the second circle coordinate. -/
noncomputable def trigProductDifferenceSquareSecond (j : ℕ → ℕ)
    (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ) (w : UnitAddCircle × UnitAddCircle) : ℝ≥0∞ :=
  (∑' i, ‖trigDifference (j i) (fun y => f i (w.1, y)) w.2‖ₑ ^ 2) ^ (2⁻¹ : ℝ)

/-- The same uniform sharp-band vector estimate in the second coordinate. -/
theorem trigDifference_productSecond_sharpBand_le (p a σ : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ → ℕ)
      (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ), (∀ i, Continuous (f i)) →
      (∀ i x, ∃ c : ℤ → ℂ, ∀ y, f i (x, y) =
        ∑ n ∈ frequencyBand (k i), c n * AddCircle.fourier n y) →
      eLpNorm (trigProductDifferenceSquareSecond j f) (ENNReal.ofReal p)
          ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) ≤
        B * eLpNorm (trigProductBandInputSquare a j k f) (ENNReal.ofReal p)
          ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) := by
  obtain ⟨B, hB, hfirst⟩ := trigDifference_product_sharpBand_le p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  refine ⟨B, hB, ?_⟩
  intro j k f hf hband
  let g : ℕ → UnitAddCircle × UnitAddCircle → ℂ := fun i => f i ∘ Prod.swap
  have hg (i : ℕ) : Continuous (g i) := (hf i).comp continuous_swap
  have hgb : ∀ i y, ∃ c : ℤ → ℂ, ∀ x, g i (x, y) =
      ∑ n ∈ frequencyBand (k i), c n * AddCircle.fourier n x := hband
  let μ := (AddCircle.haarAddCircle : Measure UnitAddCircle).prod (AddCircle.haarAddCircle : Measure UnitAddCircle)
  have hswap : MeasurePreserving (Prod.swap : UnitAddCircle × UnitAddCircle → UnitAddCircle × UnitAddCircle) μ μ :=
    Measure.measurePreserving_swap
  have hU : AEStronglyMeasurable (trigProductDifferenceSquare j g) μ :=
    (measurable_trigProductDifferenceSquare j g hg).aestronglyMeasurable
  have hV : AEStronglyMeasurable (trigProductBandInputSquare a j k g) μ :=
    (measurable_trigProductBandInputSquare a j k g hg).aestronglyMeasurable
  have h := hfirst j k g hg hgb
  change eLpNorm (trigProductDifferenceSquareSecond j f) (ENNReal.ofReal p) μ ≤
    B * eLpNorm (trigProductBandInputSquare a j k f) (ENNReal.ofReal p) μ
  change eLpNorm (trigProductDifferenceSquare j g ∘ Prod.swap) (ENNReal.ofReal p) μ ≤
    B * eLpNorm (trigProductBandInputSquare a j k g ∘ Prod.swap) (ENNReal.ofReal p) μ
  rw [eLpNorm_comp_measurePreserving hU hswap, eLpNorm_comp_measurePreserving hV hswap]
  exact h

/-- The hierarchy difference is linear on circle functions. -/
theorem trigDifference_add_functions (j : ℕ) (f g : UnitAddCircle → ℂ) :
    trigDifference j (f + g) = trigDifference j f + trigDifference j g := by
  by_cases hj : j = 0
  · simp [trigDifference, hj]
  · simp only [trigDifference, hj, if_false, trigInterpolant_add]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

theorem trigDifference_smul_functions (j : ℕ) (z : ℂ) (f : UnitAddCircle → ℂ) :
    trigDifference j (z • f) = z • trigDifference j f := by
  by_cases hj : j = 0
  · simp [trigDifference, hj]
  · simp only [trigDifference, hj, if_false, trigInterpolant_smul]
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

theorem trigDifference_finset_sum {ι : Type*} (j : ℕ) (s : Finset ι) (f : ι → UnitAddCircle → ℂ) :
    trigDifference j (∑ i ∈ s, f i) = ∑ i ∈ s, trigDifference j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext x
    by_cases hj : j = 0 <;> simp [trigDifference, hj, trigInterpolant, trigSampleCoeff]
  | insert i s hi ih => simp only [Finset.sum_insert hi, trigDifference_add_functions, ih]

theorem trigDifference_mul_const (j : ℕ) (f : UnitAddCircle → ℂ) (z : ℂ) :
    trigDifference j (fun x => f x * z) = fun x => trigDifference j f x * z := by
  have he : (fun x => f x * z) = z • f := by
    funext x
    simp [smul_eq_mul, mul_comm]
  rw [he, trigDifference_smul_functions]
  funext x
  simp [smul_eq_mul, mul_comm]

/-- A hierarchy difference in the first variable preserves every sharp band
in the second variable. -/
theorem trigDifference_first_preserves_second_band (j k : ℕ)
    (f : UnitAddCircle × UnitAddCircle → ℂ)
    (hband : ∀ x, ∃ c : ℤ → ℂ, ∀ y, f (x, y) =
      ∑ n ∈ frequencyBand k, c n * AddCircle.fourier n y) (x : UnitAddCircle) :
    ∃ c : ℤ → ℂ, ∀ y, trigDifference j (fun z => f (z, y)) x =
      ∑ n ∈ frequencyBand k, c n * AddCircle.fourier n y := by
  let c : UnitAddCircle → ℤ → ℂ := fun z => Classical.choose (hband z)
  refine ⟨fun n => trigDifference j (fun z => c z n) x, ?_⟩
  intro y
  have he : (fun z => f (z, y)) = ∑ n ∈ frequencyBand k, (fun z => c z n * AddCircle.fourier n y) := by
    funext z
    simpa only [Finset.sum_apply] using Classical.choose_spec (hband z) y
  rw [he, trigDifference_finset_sum]
  simp only [Finset.sum_apply, trigDifference_mul_const]

/-- The tensor hierarchy-difference square function on two circle coordinates. -/
noncomputable def trigProductTensorDifferenceSquare (j₁ j₂ : ℕ → ℕ)
    (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ) (w : UnitAddCircle × UnitAddCircle) : ℝ≥0∞ :=
  (∑' i, ‖trigDifference (j₂ i)
    (fun y => trigDifference (j₁ i) (fun x => f i (x, y)) w.1) w.2‖ₑ ^ 2) ^ (2⁻¹ : ℝ)

/-- The complete two-coordinate sharp-band vector analysis estimate, for
arbitrary continuous families with independently chosen rectangular bands. -/
theorem trigTensorDifference_product_sharpBand_le (p a σ : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j₁ j₂ k₁ k₂ : ℕ → ℕ)
      (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ), (∀ i, Continuous (f i)) →
      (∀ i y, ∃ c : ℤ → ℂ, ∀ x, f i (x, y) =
        ∑ n ∈ frequencyBand (k₁ i), c n * AddCircle.fourier n x) →
      (∀ i x, ∃ c : ℤ → ℂ, ∀ y, f i (x, y) =
        ∑ n ∈ frequencyBand (k₂ i), c n * AddCircle.fourier n y) →
      eLpNorm (trigProductTensorDifferenceSquare j₁ j₂ f) (ENNReal.ofReal p)
          ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) ≤
        B * eLpNorm (fun w => (∑' i,
          (ENNReal.ofReal (((2 : ℝ) ^ (k₁ i - j₁ i)) ^ a) *
           ENNReal.ofReal (((2 : ℝ) ^ (k₂ i - j₂ i)) ^ a) * ‖f i w‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) := by
  obtain ⟨B₁, hB₁, hfirst⟩ := trigDifference_product_sharpBand_le p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  obtain ⟨B₂, hB₂, hsecond⟩ := trigDifference_productSecond_sharpBand_le p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  refine ⟨B₂ * B₁, ENNReal.mul_ne_top hB₂ hB₁, ?_⟩
  intro j₁ j₂ k₁ k₂ f hf hband₁ hband₂
  let g : ℕ → UnitAddCircle × UnitAddCircle → ℂ := fun i w =>
    trigDifference (j₁ i) (fun x => f i (x, w.2)) w.1
  have hg (i : ℕ) : Continuous (g i) := continuous_trigDifference_section (j₁ i) (f i) (hf i)
  have hgb : ∀ i x, ∃ c : ℤ → ℂ, ∀ y, g i (x, y) =
      ∑ n ∈ frequencyBand (k₂ i), c n * AddCircle.fourier n y := by
    intro i x
    exact trigDifference_first_preserves_second_band (j₁ i) (k₂ i) (f i) (hband₂ i) x
  let w₂ (i : ℕ) : ℝ := ((2 : ℝ) ^ (k₂ i - j₂ i)) ^ a
  let H : ℕ → UnitAddCircle × UnitAddCircle → ℂ := fun i w => (w₂ i : ℂ) • f i w
  have hw (i : ℕ) : ‖(w₂ i : ℂ)‖ₑ = ENNReal.ofReal (w₂ i) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hH (i : ℕ) : Continuous (H i) := by
    change Continuous ((fun _ : UnitAddCircle × UnitAddCircle => (w₂ i : ℂ)) • f i)
    exact continuous_const.smul (hf i)
  have hHb : ∀ i y, ∃ c : ℤ → ℂ, ∀ x, H i (x, y) =
      ∑ n ∈ frequencyBand (k₁ i), c n * AddCircle.fourier n x := by
    intro i y
    obtain ⟨c, hc⟩ := hband₁ i y
    refine ⟨fun n => (w₂ i : ℂ) * c n, fun x => ?_⟩
    simp only [H, smul_eq_mul, hc x, Finset.mul_sum, mul_assoc]
  have heU : trigProductDifferenceSquare j₁ H = trigProductBandInputSquare a j₂ k₂ g := by
    funext w
    dsimp only [trigProductDifferenceSquare, trigProductBandInputSquare]
    congr 2
    funext i
    have he : (fun x => H i (x, w.2)) = (w₂ i : ℂ) • (fun x => f i (x, w.2)) := rfl
    rw [he, trigDifference_smul_functions]
    simp only [Pi.smul_apply, eNorm_smul, hw, g, w₂]
  have heV : trigProductBandInputSquare a j₁ k₁ H = (fun w => (∑' i,
      (ENNReal.ofReal (((2 : ℝ) ^ (k₁ i - j₁ i)) ^ a) *
       ENNReal.ofReal (((2 : ℝ) ^ (k₂ i - j₂ i)) ^ a) * ‖f i w‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) := by
    funext w
    dsimp only [trigProductBandInputSquare]
    congr 2
    funext i
    simp only [H, eNorm_smul, hw, w₂, mul_assoc]
  have h₁ := hfirst j₁ k₁ H hH hHb
  rw [heU, heV] at h₁
  have h₂ := hsecond j₂ k₂ g hg hgb
  change eLpNorm (trigProductTensorDifferenceSquare j₁ j₂ f) _ _ ≤ _
  change eLpNorm (trigProductDifferenceSquareSecond j₂ g) _ _ ≤ _
  exact h₂.trans ((mul_le_mul_right h₁ B₂).trans_eq (by rw [mul_assoc]))

end SparseGridCertificate
