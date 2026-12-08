import SparseGridCertificate.PeriodicDirectionalMaximal
import SparseGridCertificate.PeriodicPeetreVector
import SparseGridCertificate.FourierShells

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

abbrev CircleTorus := UnitAddTorus (Fin 1)
private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev PairTorus := CircleTorus × CircleTorus

/-- The noncentered maximal function in the second coordinate. -/
noncomputable def torusSecondCoordinateMax (g : PairTorus → ℝ≥0∞) (x : PairTorus) : ℝ≥0∞ :=
  torusCoordinateMax (g ∘ Prod.swap) x.swap

theorem measurable_torusSecondCoordinateMax {g : PairTorus → ℝ≥0∞} (hg : Measurable g) :
    Measurable (torusSecondCoordinateMax g) :=
  (measurable_torusCoordinateMax (hg.comp measurable_swap)).comp measurable_swap

/-- The actual directional maximal estimates compose on the product torus. -/
theorem torusTwoCoordinateMax_sequence_bound {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q)
    (g : ℕ → PairTorus → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
    eLpNorm (fun x => ENNReal.lqNorm q (fun j => torusCoordinateMax (torusSecondCoordinateMax (g j)) x)) p μ ≤
      (2 * Torus.periodicFSConst (Fin 1) p q) ^ 2 *
        eLpNorm (fun x => ENNReal.lqNorm q (fun j => g j x)) p μ := by
  let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
  let C := 2 * Torus.periodicFSConst (Fin 1) p q
  have hswap : MeasurePreserving (Prod.swap : PairTorus → PairTorus) μ μ := Measure.measurePreserving_swap
  have hs₁ : Measurable (fun x : PairTorus => ENNReal.lqNorm q
      (fun j => torusCoordinateMax (g j ∘ Prod.swap) x)) := by
    exact measurable_lqNorm_comp (fun j => measurable_torusCoordinateMax ((hg j).comp measurable_swap)) q
  have hs₂ : Measurable (fun x : PairTorus => ENNReal.lqNorm q (fun j => g j x)) :=
    measurable_lqNorm_comp hg q
  have h₁ := torusCoordinateMax_sequence_bound (η := (volume : Measure CircleTorus))
    hp1 hp hq1 (fun j => torusSecondCoordinateMax (g j)) (fun j => measurable_torusSecondCoordinateMax (hg j))
  have h₂ := torusCoordinateMax_sequence_bound (η := (volume : Measure CircleTorus))
    hp1 hp hq1 (fun j => g j ∘ Prod.swap) (fun j => (hg j).comp measurable_swap)
  change eLpNorm _ p μ ≤ C * eLpNorm _ p μ at h₁ h₂
  have h₂' : eLpNorm (fun x => ENNReal.lqNorm q (fun j => torusSecondCoordinateMax (g j) x)) p μ ≤
      C * eLpNorm (fun x => ENNReal.lqNorm q (fun j => g j x)) p μ := by
    change eLpNorm ((fun x => ENNReal.lqNorm q (fun j => torusCoordinateMax (g j ∘ Prod.swap) x)) ∘ Prod.swap)
      p μ ≤ _
    rw [eLpNorm_comp_measurePreserving hs₁.aestronglyMeasurable hswap]
    rw [← eLpNorm_comp_measurePreserving hs₂.aestronglyMeasurable hswap]
    exact h₂
  change _ ≤ C ^ 2 * _
  rw [pow_two, mul_assoc]
  exact h₁.trans (mul_le_mul_right h₂' C)

/-- A one-coordinate trigonometric polynomial with frequencies in a fixed
sharp Fourier band. -/
noncomputable def circleBandPolynomial (k : ℕ) (c : ℤ → ℂ) (t : CircleTorus) : ℂ :=
  ∑ n ∈ frequencyBand k, c n * AddCircle.fourier n (t 0)

theorem circleBandPolynomial_eq_finset (k : ℕ) (c : ℤ → ℂ) (t : CircleTorus) :
    circleBandPolynomial k c t =
      ∑ m ∈ (frequencyBand k).image (fun n => ![n]), c (m 0) * UnitAddTorus.mFourier m t := by
  unfold circleBandPolynomial
  rw [Finset.sum_image]
  · simp [UnitAddTorus.mFourier]
  · intro a _ b _ h
    exact congrFun h 0

theorem circleBandPolynomial_support (k : ℕ) (m : Fin 1 → ℤ)
    (hm : m ∈ (frequencyBand k).image (fun n => ![n])) :
    ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (k + 1) := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
  have h := (mem_frequencyBand k n).mp hn
  have ha : (n.natAbs : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast h.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  have he : Torus.latticeVec (![n] : Fin 1 → ℤ) 0 = (n : ℝ) := rfl
  have hcast : |(n : ℝ)| = (n.natAbs : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n).symm
    simpa only [Int.cast_abs, Int.cast_natCast] using h
  rw [he, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, hcast, pow_succ]
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]

/-- The Peetre weight used along a single lifted coordinate. -/
noncomputable def coordinatePeetreWeight (k : ℕ) (a : ℝ) (x y : Line) : ℝ≥0∞ :=
  ((1 + (2 : ℝ≥0∞) ^ k * ‖x - y‖ₑ) ^ a)⁻¹

theorem circleBandPolynomial_weighted_le (k M : ℕ) {s σ : ℝ}
    (hs : 1 < s) (hσ : 1 < σ) (hM : s ≤ M) (c : ℤ → ℂ) (x y : Line) :
    ‖circleBandPolynomial k c (Torus.quotientProj y)‖ₑ ^ σ * coordinatePeetreWeight k s x y ≤
      periodicPeetreConst (Fin 1) M s σ *
        Rd.maximalFunction (fun z => ‖circleBandPolynomial k c (Torus.quotientProj z)‖ₑ ^ σ) x := by
  have h := periodicPolynomial_peetre_le k M (d := Fin 1) (by simpa using hs) hσ hM
    ((frequencyBand k).image fun n => ![n]) (fun m => c (m 0))
    (circleBandPolynomial_support k) x y
  simpa only [← circleBandPolynomial_eq_finset, coordinatePeetreWeight] using h

/-- A sharp-band function in each of the two coordinates separately. -/
def HasProductBands (k : Fin 2 → ℕ) (g : PairTorus → ℂ) : Prop :=
  (∀ t, ∃ c, ∀ u, g (u, t) = circleBandPolynomial (k 0) c u) ∧
  (∀ t, ∃ c, ∀ u, g (t, u) = circleBandPolynomial (k 1) c u)

/-- The supremum over independent displacements in the two coordinates. -/
noncomputable def productPeetre (k : Fin 2 → ℕ) (a : ℝ) (g : PairTorus → ℂ) (t : PairTorus) : ℝ≥0∞ :=
  ⨆ x : Line, ⨆ y : Line, ‖g (Torus.quotientProj x, Torus.quotientProj y)‖ₑ *
    coordinatePeetreWeight (k 0) a (torusCoordinateLift t.1) x *
    coordinatePeetreWeight (k 1) a (torusCoordinateLift t.2) y

/-- The product Peetre supremum is bounded by the two actual directional
Hardy–Littlewood maximal functions, with a scale-independent constant. -/
theorem productPeetre_rpow_le (k : Fin 2 → ℕ) (a σ : ℝ) (M : ℕ) (hs : 1 < a * σ)
    (hσ : 1 < σ) (hM : a * σ ≤ M) (g : PairTorus → ℂ) (hg : HasProductBands k g)
    (t : PairTorus) :
    productPeetre k a g t ^ σ ≤ (periodicPeetreConst (Fin 1) M (a * σ) σ) ^ 2 *
      torusCoordinateMax (torusSecondCoordinateMax (fun x => ‖g x‖ₑ ^ σ)) t := by
  let s := a * σ
  let C := periodicPeetreConst (Fin 1) M s σ
  let G (x : PairTorus) := ‖g x‖ₑ ^ σ
  let x₀ := torusCoordinateLift t.1
  let y₀ := torusCoordinateLift t.2
  have hC : C ≠ ∞ := periodicPeetreConst_ne_top (d := Fin 1) M (by simpa using hs) hσ
  have hw (j : ℕ) (u v : Line) : (coordinatePeetreWeight j a u v) ^ σ = coordinatePeetreWeight j s u v := by
    simp only [coordinatePeetreWeight, ENNReal.inv_rpow, ← ENNReal.rpow_mul, s]
  unfold productPeetre
  simp_rw [ENNReal.iSup_rpow_of_pos (zero_lt_one.trans hσ),
    ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hσ).le, hw]
  refine iSup₂_le fun x y => ?_
  obtain ⟨c, hc⟩ := hg.1 (Torus.quotientProj y)
  have h₁ : G (Torus.quotientProj x, Torus.quotientProj y) * coordinatePeetreWeight (k 0) s x₀ x ≤
      C * Rd.maximalFunction (fun u => G (Torus.quotientProj u, Torus.quotientProj y)) x₀ := by
    simpa only [G, hc] using circleBandPolynomial_weighted_le (k 0) M hs hσ hM c x₀ x
  have h₂ (u : Line) : coordinatePeetreWeight (k 1) s y₀ y * G (Torus.quotientProj u, Torus.quotientProj y) ≤
      C * torusSecondCoordinateMax G (Torus.quotientProj u, t.2) := by
    obtain ⟨c, hc⟩ := hg.2 (Torus.quotientProj u)
    rw [mul_comm]
    have hp : G (Torus.quotientProj u, Torus.quotientProj y) * coordinatePeetreWeight (k 1) s y₀ y ≤
        C * Rd.maximalFunction (fun v => G (Torus.quotientProj u, Torus.quotientProj v)) y₀ := by
      simpa only [G, hc] using circleBandPolynomial_weighted_le (k 1) M hs hσ hM c y₀ y
    exact hp.trans (mul_le_mul_right (maximalFunction_le_torusCoordinateMax (G ∘ Prod.swap)
      (t.2, Torus.quotientProj u)) C)
  let W := coordinatePeetreWeight (k 1) s y₀ y
  have hW : W ≠ ∞ := by
    refine ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos_of_nonneg ?_ (zero_lt_one.trans hs).le).ne'
    exact zero_lt_one.trans_le le_self_add
  let H := torusSecondCoordinateMax G
  change G (Torus.quotientProj x, Torus.quotientProj y) * coordinatePeetreWeight (k 0) s x₀ x * W ≤ _
  calc
    _ ≤ (C * Rd.maximalFunction (fun u => G (Torus.quotientProj u, Torus.quotientProj y)) x₀) * W :=
      mul_le_mul_left h₁ _
    _ = C * Rd.maximalFunction (fun u => W * G (Torus.quotientProj u, Torus.quotientProj y)) x₀ := by
      rw [Rd.maximalFunction_const_mul hW]
      ring
    _ ≤ C * Rd.maximalFunction (fun u => C * H (Torus.quotientProj u, t.2)) x₀ :=
      mul_le_mul_right (Rd.maximalFunction_mono h₂ _) _
    _ = C ^ 2 * Rd.maximalFunction (fun u => H (Torus.quotientProj u, t.2)) x₀ := by
      rw [Rd.maximalFunction_const_mul hC, pow_two, mul_assoc]
    _ ≤ C ^ 2 * torusCoordinateMax H t := mul_le_mul_right (maximalFunction_le_torusCoordinateMax H t) _

end SparseGridCertificate
