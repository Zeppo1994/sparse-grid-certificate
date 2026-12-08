import SparseGridCertificate.TensorRectangleMaximal
import SparseGridCertificate.TrigRectanglePolynomial
import SparseGridCertificate.PeriodicPeetreEndpoint
import SparseGridCertificate.PeriodicPeetreDerivative

open MeasureTheory Set
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
def torusLiftedRectangle {d : ℕ} (a b : Fin (d + 1) → ℝ) : Set (Fin (d + 1) → Line) :=
  Set.pi Set.univ (fun i => lineInterval (a i) (b i))

private theorem measurable_torusLiftedRectangle {d : ℕ} (a b : Fin (d + 1) → ℝ) :
    MeasurableSet (torusLiftedRectangle a b) :=
  MeasurableSet.univ_pi (fun i => measurableSet_lineInterval (a i) (b i))

private theorem volume_torusLiftedRectangle {d : ℕ} (a b : Fin (d + 1) → ℝ) :
    (volume : Measure (Fin (d + 1) → Line)) (torusLiftedRectangle a b) =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [show (volume : Measure (Fin (d + 1) → Line)) = Measure.pi (fun _ => volume) from volume_pi,
    torusLiftedRectangle, Measure.pi_pi]
  simp only [volume_lineInterval]

/-- A lower bound on a small lifted product rectangle forces a lower bound
for the strong maximal function at every point in a containing rectangle. -/
theorem torusLiftedRectangle_power_le_strongMax {d : ℕ} (a b c e : Fin (d + 1) → ℝ)
    (x : X d) (g : X d → ℝ≥0∞) (hg : Measurable g) (L : ℝ≥0∞)
    (hab : ∀ i, a i < b i) (hce : ∀ i, c i < e i)
    (hsub : ∀ i, a i ≤ c i ∧ e i ≤ b i)
    (hbox : ∀ i, a i ≤ torusCoordinateLift (fun _ => x i) 0 ∧
      torusCoordinateLift (fun _ => x i) 0 ≤ b i)
    (hlocal : ∀ y ∈ torusLiftedRectangle c e, L ≤ g (fun i => Torus.quotientProj (y i) 0)) :
    (∏ i, ENNReal.ofReal (e i - c i)) * L ≤
      (∏ i, ENNReal.ofReal (b i - a i)) * torusStrongMax g x := by
  let Q : (Fin (d + 1) → Line) → X d := fun y i => Torus.quotientProj (y i) 0
  let A := torusLiftedRectangle a b
  let C := torusLiftedRectangle c e
  let V : ℝ≥0∞ := ∏ i, ENNReal.ofReal (b i - a i)
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne')
  have hVt : V ≠ ∞ := ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hsub' : C ⊆ A := by
    intro y hy
    apply Set.mem_univ_pi.mpr
    intro i
    have hi := Set.mem_univ_pi.mp hy i
    exact ⟨(hsub i).1.trans_lt hi.1, hi.2.trans_le (hsub i).2⟩
  have hmin : (∏ i, ENNReal.ofReal (e i - c i)) * L ≤ ∫⁻ y in C, g (Q y) := by
    rw [← volume_torusLiftedRectangle c e, mul_comm, ← setLIntegral_const]
    exact setLIntegral_mono' (measurable_torusLiftedRectangle c e) hlocal
  have hmean := torusRectangle_mean_le_strongMax a b x g hg hab hbox
  rw [torusRectangle_mean_eq_lifted a b g hg hab] at hmean
  change (ENNReal.ofReal (∏ i, (b i - a i)))⁻¹ *
    (∫⁻ y in A, g (Q y)) ≤ torusStrongMax g x at hmean
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (sub_pos.mpr (hab i)).le)] at hmean
  change V⁻¹ * (∫⁻ y in A, g (Q y)) ≤ torusStrongMax g x at hmean
  have hlarge : (∫⁻ y in A, g (Q y)) ≤ V * torusStrongMax g x :=
    (ENNReal.inv_mul_le_iff hV0 hVt).mp hmean
  exact hmin.trans ((lintegral_mono_set hsub').trans hlarge)

/-- The product Peetre supremum over independent real lifts of all torus coordinates. -/
noncomputable def torusProductPeetre {d : ℕ} (k : Fin (d + 1) → ℕ) (a : ℝ)
    (G : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ y : Fin (d + 1) → Line,
    G (fun i => Torus.quotientProj (y i) 0) *
      ∏ i, coordinatePeetreWeight (k i) a (torusCoordinateLift (fun _ => x i)) (y i)

theorem torusProductPeetre_term_le {d : ℕ} (k : Fin (d + 1) → ℕ) (a : ℝ)
    (G : X d → ℝ≥0∞) (x : X d) (y : Fin (d + 1) → Line) :
    G (fun i => Torus.quotientProj (y i) 0) *
      (∏ i, coordinatePeetreWeight (k i) a (torusCoordinateLift (fun _ => x i)) (y i)) ≤
        torusProductPeetre k a G x := by
  unfold torusProductPeetre
  exact le_iSup (fun z : Fin (d + 1) → Line =>
    G (fun i => Torus.quotientProj (z i) 0) *
      ∏ i, coordinatePeetreWeight (k i) a (torusCoordinateLift (fun _ => x i)) (z i)) y

theorem coordinatePeetreWeight_le_one (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (x y : Line) :
    coordinatePeetreWeight k a x y ≤ 1 := by
  unfold coordinatePeetreWeight
  apply ENNReal.inv_le_one.mpr
  simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_le (show
    (1 : ℝ≥0∞) ≤ 1 + 2 ^ k * ‖x - y‖ₑ from le_self_add) ha

/-- The product Peetre supremum is finite whenever its input is bounded. -/
theorem torusProductPeetre_le_bound {d : ℕ} (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (G : X d → ℝ≥0∞) (x : X d) (C : ℝ≥0∞) (hG : ∀ z, G z ≤ C) :
    torusProductPeetre k a G x ≤ C := by
  unfold torusProductPeetre
  apply iSup_le
  intro y
  have hw : (∏ i, coordinatePeetreWeight (k i) a (torusCoordinateLift (fun _ => x i)) (y i)) ≤ 1 :=
    Finset.prod_le_one (fun i _ => coordinatePeetreWeight_le_one (k i) ha _ _)
  exact (mul_le_mul' (hG _) hw).trans_eq (mul_one C)

/-- A local lower bound on an anisotropic box implies the expected product
of one-dimensional distance-to-radius factors. -/
theorem torusStrongMax_of_local_box {d : ℕ} (x : X d) (y : Fin (d + 1) → ℝ)
    (ρ : Fin (d + 1) → ℝ) (hρ : ∀ i, 0 < ρ i)
    (g : X d → ℝ≥0∞) (hg : Measurable g) (L : ℝ≥0∞)
    (hlocal : ∀ z ∈ torusLiftedRectangle (fun i => y i - ρ i) (fun i => y i + ρ i),
      L ≤ g (fun i => Torus.quotientProj (z i) 0)) :
    L ≤ (∏ i, ENNReal.ofReal ((|torusCoordinateLift (fun _ => x i) 0 - y i| + ρ i) / ρ i)) *
      torusStrongMax g x := by
  let X₀ (i : Fin (d + 1)) := torusCoordinateLift (fun _ => x i) 0
  let R (i : Fin (d + 1)) := |X₀ i - y i| + ρ i
  let a i := X₀ i - R i
  let b i := X₀ i + R i
  let c i := y i - ρ i
  let e i := y i + ρ i
  have hR (i) : 0 < R i := add_pos_of_nonneg_of_pos (abs_nonneg _) (hρ i)
  have hab (i) : a i < b i := by dsimp [a, b]; linarith [hR i]
  have hce (i) : c i < e i := by dsimp [c, e]; linarith [hρ i]
  have hsub (i) : a i ≤ c i ∧ e i ≤ b i := by
    dsimp [a, b, c, e, R]
    have h₁ := le_abs_self (X₀ i - y i)
    have h₂ := neg_le_abs (X₀ i - y i)
    constructor <;> linarith
  have hbox (i) : a i ≤ X₀ i ∧ X₀ i ≤ b i := by
    dsimp [a, b]; constructor <;> linarith [hR i]
  have hh := torusLiftedRectangle_power_le_strongMax a b c e x g hg L hab hce hsub hbox hlocal
  let V : ℝ≥0∞ := ∏ i, ENNReal.ofReal (e i - c i)
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hce i))).ne')
  have hVt : V ≠ ∞ := ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hvol : (∏ i, ENNReal.ofReal (b i - a i)) = V *
      (∏ i, ENNReal.ofReal (R i / ρ i)) := by
    unfold V
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (hce i).le)]
    apply congrArg ENNReal.ofReal
    dsimp [a, b, c, e]
    field_simp [ne_of_gt (hρ i)]
    ring
  rw [hvol, mul_assoc] at hh
  change V * L ≤ V * ((∏ i, ENNReal.ofReal (R i / ρ i)) * torusStrongMax g x) at hh
  have hh' := mul_le_mul_right hh V⁻¹
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul] using hh'

/-- The non-inverted Peetre distance factor in one axis. -/
noncomputable def torusPeetreDistance (k : ℕ) (x y : Line) : ℝ≥0∞ :=
  1 + (2 : ℝ≥0∞) ^ k * ‖x - y‖ₑ

theorem torusPeetreDistance_one_le (k : ℕ) (x y : Line) : 1 ≤ torusPeetreDistance k x y := le_self_add

theorem torusPeetreDistance_ne_top (k : ℕ) (x y : Line) : torusPeetreDistance k x y ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) eNorm_ne_top⟩

/-- The product Peetre supremum controls every lifted value with its
corresponding product of growth weights. -/
theorem le_torusProductPeetre_mul_weight {d : ℕ} (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (G : X d → ℝ≥0∞) (x : X d) (y : Fin (d + 1) → Line) :
    G (fun i => Torus.quotientProj (y i) 0) ≤ torusProductPeetre k a G x *
      (∏ i, torusPeetreDistance (k i) (torusCoordinateLift (fun _ => x i)) (y i) ^ a) := by
  let W (i : Fin (d + 1)) := torusPeetreDistance (k i) (torusCoordinateLift (fun _ => x i)) (y i) ^ a
  have hw0 (i) : W i ≠ 0 := (zero_lt_one.trans_le (by
    simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_le
      (torusPeetreDistance_one_le (k i) _ _) ha)).ne'
  have hwt (i) : W i ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha (torusPeetreDistance_ne_top (k i) _ _)
  have hi : (∏ i, (W i)⁻¹) * (∏ i, W i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [ENNReal.inv_mul_cancel (hw0 _) (hwt _), Finset.prod_const_one]
  have h := torusProductPeetre_term_le k a G x y
  change G (fun i => Torus.quotientProj (y i) 0) * (∏ i, (W i)⁻¹) ≤ torusProductPeetre k a G x at h
  have hh := mul_le_mul_left h (∏ i, W i)
  rw [mul_assoc, hi, mul_one] at hh
  exact hh

/-- A one-coordinate Peetre supremum of a section is bounded by the
full product supremum and the other coordinates' growth weights. -/
theorem torusProductPeetre_section_le {d : ℕ} (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (G : X d → ℝ≥0∞) (x : X d) (y : Fin (d + 1) → Line) (i : Fin (d + 1)) :
    (⨆ z : Line, G (fun j => Torus.quotientProj (Function.update y i z j) 0) *
      coordinatePeetreWeight (k i) a (torusCoordinateLift (fun _ => x i)) z) ≤
      torusProductPeetre k a G x *
        (∏ j ∈ Finset.univ.erase i,
          torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a) := by
  apply iSup_le
  intro z
  let W (j : Fin (d + 1)) := torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j))
    ((Function.update y i z) j) ^ a
  have hw0 : W i ≠ 0 := (zero_lt_one.trans_le (by
    simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_le
      (torusPeetreDistance_one_le (k i) _ _) ha)).ne'
  have hwt : W i ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha (torusPeetreDistance_ne_top (k i) _ _)
  have hh := le_torusProductPeetre_mul_weight k ha G x (Function.update y i z)
  change G (fun j => Torus.quotientProj (Function.update y i z j) 0) ≤
    torusProductPeetre k a G x * ∏ j, W j at hh
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)] at hh
  have he : (∏ j ∈ Finset.univ.erase i, W j) =
      ∏ j ∈ Finset.univ.erase i,
        torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [W, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hw : coordinatePeetreWeight (k i) a (torusCoordinateLift (fun _ => x i)) z = (W i)⁻¹ := by
    simp [W, torusPeetreDistance, coordinatePeetreWeight]
  rw [hw]
  have h := mul_le_mul_left hh (W i)⁻¹
  have hc : torusProductPeetre k a G x * ((∏ j ∈ Finset.univ.erase i, W j) * W i) * (W i)⁻¹ =
      torusProductPeetre k a G x * (∏ j ∈ Finset.univ.erase i, W j) := by
    rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hw0 hwt, mul_one]
  rw [hc, he] at h
  exact h

/-- The Peetre size of a finite polynomial section is controlled by the
full product Peetre size and the remaining coordinate weights. -/
theorem torusPolynomial_section_peetre_le {d : ℕ} (k : Fin (d + 1) → ℕ)
    {a : ℝ} (ha : 0 ≤ a) (S : Finset (Fin (d + 1) → ℤ))
    (c : (Fin (d + 1) → ℤ) → ℂ) (x : X d) (y : Fin (d + 1) → Line) (i : Fin (d + 1)) :
    periodicPeetre (k i) a
      (fun z : Line => torusFinitePolynomial (torusPolynomialSectionModes S i)
        (torusPolynomialSectionCoefficients S c i (fun j => Torus.quotientProj (y j) 0))
        (Torus.quotientProj z)) (torusCoordinateLift (fun _ => x i)) ≤
      torusProductPeetre k a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x *
        (∏ j ∈ Finset.univ.erase i,
          torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a) := by
  have hh := torusProductPeetre_section_le k ha (fun z => ‖torusFinitePolynomial S c z‖ₑ) x y i
  apply le_trans _ hh
  apply iSup_le
  intro z
  apply le_iSup_of_le z
  have he : (fun j => Torus.quotientProj (Function.update y i z j) 0) =
      Function.update (fun j => Torus.quotientProj (y j) 0) i (Torus.quotientProj z 0) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  rw [he, torusFinitePolynomial_update_eq_section]
  rfl

/-- A coordinate change of a rectangular-band polynomial has linear small-box
variation controlled by its full product Peetre supremum. -/
theorem torusPolynomial_coordinate_diff_le_productPeetre {d : ℕ}
    (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a) (L : ℕ) (hL : a ≤ L)
    (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ (2 : ℝ) ^ (k i + 1))
    (x : X d) (y : Fin (d + 1) → Line) (i : Fin (d + 1)) (h : Line)
    (hh : ‖((2 : ℝ) ^ (k i)) • h‖ₑ ≤ 1) :
    ‖torusFinitePolynomial S c (fun j => Torus.quotientProj (Function.update y i (y i + h) j) 0) -
      torusFinitePolynomial S c (fun j => Torus.quotientProj (y j) 0)‖ₑ ≤
      ((2 : ℝ≥0∞) ^ (2 + L) * Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (2 + L) *
        Rd.peetreIntegral Line 2) * ‖((2 : ℝ) ^ (k i)) • h‖ₑ *
          (torusProductPeetre k a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x *
            (∏ j, torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a)) := by
  let x₀ : X d := fun j => Torus.quotientProj (y j) 0
  let S₁ := torusPolynomialSectionModes S i
  let c₁ := torusPolynomialSectionCoefficients S c i x₀
  let g (z : Line) := torusFinitePolynomial S₁ c₁ (Torus.quotientProj z)
  have hs : ∀ m ∈ S₁, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (k i + 1) :=
    torusPolynomialSectionModes_support S i _ (fun n hn => hS n hn i)
  have hdiff := periodicPolynomial_diff_le_peetre_order (k i) 2 L ha hL S₁ c₁ hs
    (torusCoordinateLift (fun _ => x i)) (y i) h hh
  change ‖g (y i + h) - g (y i)‖ₑ ≤ _ at hdiff
  have he (z : Line) : g z = torusFinitePolynomial S c
      (fun j => Torus.quotientProj (Function.update y i z j) 0) := by
    have heq : (fun j => Torus.quotientProj (Function.update y i z j) 0) =
        Function.update x₀ i (Torus.quotientProj z 0) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj, x₀]
    rw [heq, torusFinitePolynomial_update_eq_section]
  have hy : (fun j => Torus.quotientProj (Function.update y i (y i) j) 0) = x₀ := by
    simp [x₀, Function.update_eq_self]
  have hp := torusPolynomial_section_peetre_le k ha S c x y i
  change periodicPeetre (k i) a g (torusCoordinateLift (fun _ => x i)) ≤ _ at hp
  have hp' := mul_le_mul_left hp (torusPeetreDistance (k i)
    (torusCoordinateLift (fun _ => x i)) (y i) ^ a)
  have hproduct : (∏ j ∈ Finset.univ.erase i,
      torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a) *
      torusPeetreDistance (k i) (torusCoordinateLift (fun _ => x i)) (y i) ^ a =
      ∏ j, torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  rw [mul_assoc, hproduct] at hp'
  rw [he, he, hy] at hdiff
  exact hdiff.trans (mul_le_mul_right hp' _)

/-- Nearby points change one Peetre distance factor by at most two. -/
theorem torusPeetreDistance_near_le (k : ℕ) (x y z : Line)
    (hnear : ‖((2 : ℝ) ^ k) • (z - y)‖ₑ ≤ 1) :
    torusPeetreDistance k x z ≤ 2 * torusPeetreDistance k x y := by
  have hd : ‖x - z‖ₑ ≤ ‖x - y‖ₑ + ‖z - y‖ₑ := by
    have hh := eNorm_add_le (x - y) (y - z)
    simpa only [sub_add_sub_cancel, eNorm_sub_rev] using hh
  have hs : (2 : ℝ≥0∞) ^ k * ‖z - y‖ₑ ≤ 1 := by
    simpa only [Rd.enorm_two_pow_smul] using hnear
  unfold torusPeetreDistance
  calc
    _ ≤ 1 + (2 : ℝ≥0∞) ^ k * (‖x - y‖ₑ + ‖z - y‖ₑ) :=
      add_le_add_right (mul_le_mul_right hd _) _
    _ ≤ 1 + (2 : ℝ≥0∞) ^ k * ‖x - y‖ₑ + 1 := by
      rw [mul_add, ← add_assoc]
      exact add_le_add_right hs _
    _ ≤ 2 * (1 + (2 : ℝ≥0∞) ^ k * ‖x - y‖ₑ) := by
      calc
        _ ≤ (1 + (2 : ℝ≥0∞) ^ k * ‖x - y‖ₑ) + (1 + 2 ^ k * ‖x - y‖ₑ) :=
          add_le_add_right (le_self_add : (1 : ℝ≥0∞) ≤ 1 + 2 ^ k * ‖x - y‖ₑ) _
        _ = _ := by simp only [two_mul]

/-- Telescope a product-box change into one-coordinate changes. -/
theorem eNorm_pi_sub_le_card_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} (f : (ι → α) → ℂ) (y z : ι → α) (C : ℝ≥0∞)
    (hstep : ∀ (i : ι) (v : ι → α), (∀ j, v j = y j ∨ v j = z j) →
      ‖f (Function.update v i (z i)) - f v‖ₑ ≤ C) :
    ‖f z - f y‖ₑ ≤ (Fintype.card ι : ℝ≥0∞) * C := by
  let v (t : Finset ι) (i : ι) := if i ∈ t then z i else y i
  have hv (t : Finset ι) (i : ι) : v (insert i t) = Function.update (v t) i (z i) := by
    funext j
    by_cases h : j = i
    · subst j; simp [v]
    · simp [v, h, Function.update_of_ne h]
  have hbound (t : Finset ι) : ‖f (v t) - f y‖ₑ ≤ (t.card : ℝ≥0∞) * C := by
    induction t using Finset.induction_on with
    | empty => simp [v]
    | @insert i t hi ih =>
      have hvt : ∀ j, v t j = y j ∨ v t j = z j := by
        intro j
        by_cases hj : j ∈ t <;> simp [v, hj]
      have hs := hstep i (v t) hvt
      rw [← hv] at hs
      calc
        _ ≤ ‖f (v (insert i t)) - f (v t)‖ₑ + ‖f (v t) - f y‖ₑ := by
          simpa only [sub_add_sub_cancel] using eNorm_add_le (f (v (insert i t)) - f (v t)) (f (v t) - f y)
        _ ≤ C + (t.card : ℝ≥0∞) * C := add_le_add hs ih
        _ = _ := by simp [Finset.card_insert_of_notMem hi, Nat.cast_add, add_mul, add_comm]
  have h := hbound Finset.univ
  simpa [v] using h

/-- The product growth weight is stable on a dyadic unit box. -/
theorem torusPeetreDistance_product_near_le {d : ℕ} (k : Fin (d + 1) → ℕ)
    {a : ℝ} (ha : 0 ≤ a) (x : X d) (y z : Fin (d + 1) → Line)
    (hnear : ∀ i, ‖((2 : ℝ) ^ (k i)) • (z i - y i)‖ₑ ≤ 1) :
    (∏ i, torusPeetreDistance (k i) (torusCoordinateLift (fun _ => x i)) (z i) ^ a) ≤
      ((2 : ℝ≥0∞) ^ a) ^ (d + 1) *
        (∏ i, torusPeetreDistance (k i) (torusCoordinateLift (fun _ => x i)) (y i) ^ a) := by
  have h (i : Fin (d + 1)) := ENNReal.rpow_le_rpow
    (torusPeetreDistance_near_le (k i) (torusCoordinateLift (fun _ => x i)) (y i) (z i) (hnear i)) ha
  have hh := Finset.prod_le_prod (s := Finset.univ) (fun i _ => h i)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ ha, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh

/-- Rectangular frequency support gives a uniform oscillation bound on an
anisotropic dyadic box. -/
theorem torusPolynomial_box_diff_le_productPeetre {d : ℕ}
    (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a) (L : ℕ) (hL : a ≤ L)
    (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ (2 : ℝ) ^ (k i + 1))
    (x : X d) (y z : Fin (d + 1) → Line) (δ : ℝ≥0∞) (hδ : δ ≤ 1)
    (hnear : ∀ i, ‖((2 : ℝ) ^ (k i)) • (z i - y i)‖ₑ ≤ δ) :
    ‖torusFinitePolynomial S c (fun j => Torus.quotientProj (z j) 0) -
      torusFinitePolynomial S c (fun j => Torus.quotientProj (y j) 0)‖ₑ ≤
      ((d + 1 : ℕ) : ℝ≥0∞) *
        (((2 : ℝ≥0∞) ^ (2 + L) * Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (2 + L) *
          Rd.peetreIntegral Line 2) * δ *
            (torusProductPeetre k a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x *
              (((2 : ℝ≥0∞) ^ a) ^ (d + 1) *
                (∏ j, torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a)))) := by
  let P := torusProductPeetre k a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x
  let D := (2 : ℝ≥0∞) ^ (2 + L) * Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (2 + L) *
    Rd.peetreIntegral Line 2
  let W := ∏ j, torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a
  let C := D * δ * (P * (((2 : ℝ≥0∞) ^ a) ^ (d + 1) * W))
  let F (v : Fin (d + 1) → Line) := torusFinitePolynomial S c (fun j => Torus.quotientProj (v j) 0)
  have hstep (i : Fin (d + 1)) (v : Fin (d + 1) → Line)
      (hv : ∀ j, v j = y j ∨ v j = z j) : ‖F (Function.update v i (z i)) - F v‖ₑ ≤ C := by
    by_cases hz : v i = z i
    · rw [← hz, Function.update_eq_self, sub_self, eNorm_zero]
      exact zero_le
    · have hvi : v i = y i := (hv i).resolve_right hz
      have hδi : ‖((2 : ℝ) ^ (k i)) • (z i - v i)‖ₑ ≤ δ := by rw [hvi]; exact hnear i
      have hvnear (j) : ‖((2 : ℝ) ^ (k j)) • (v j - y j)‖ₑ ≤ 1 := by
        rcases hv j with hj | hj
        · simp [hj]
        · rw [hj]; exact (hnear j).trans hδ
      have hw := torusPeetreDistance_product_near_le k ha x y v hvnear
      have hdiff := torusPolynomial_coordinate_diff_le_productPeetre k ha L hL S c hS x v i
        (z i - v i) (hδi.trans hδ)
      have he : v i + (z i - v i) = z i := by abel
      rw [he] at hdiff
      change ‖F (Function.update v i (z i)) - F v‖ₑ ≤ _ at hdiff
      apply hdiff.trans
      dsimp only [D, P, W, C] at *
      exact mul_le_mul' (mul_le_mul' le_rfl hδi) (mul_le_mul' le_rfl hw)
  have h := eNorm_pi_sub_le_card_mul F y z C hstep
  simpa [F, C, D, P, W] using h

/-- A nonzero finite product Peetre supremum has a point attaining at least
half its weighted size. -/
theorem exists_torusProductPeetre_half {d : ℕ} (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (G : X d → ℝ≥0∞) (x : X d) (h0 : torusProductPeetre k a G x ≠ 0)
    (ht : torusProductPeetre k a G x ≠ ∞) :
    ∃ y : Fin (d + 1) → Line, (2 : ℝ≥0∞)⁻¹ *
      (torusProductPeetre k a G x *
        (∏ i, torusPeetreDistance (k i) (torusCoordinateLift (fun _ => x i)) (y i) ^ a)) ≤
          G (fun i => Torus.quotientProj (y i) 0) := by
  let P := torusProductPeetre k a G x
  have hhalf : (2 : ℝ≥0∞)⁻¹ * P < P := by
    simpa [P, mul_comm] using
      ENNReal.mul_lt_mul_right h0 ht (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)
  obtain ⟨y, hy⟩ : ∃ y : Fin (d + 1) → Line, (2 : ℝ≥0∞)⁻¹ * P <
      G (fun i => Torus.quotientProj (y i) 0) *
        ∏ i, coordinatePeetreWeight (k i) a (torusCoordinateLift (fun _ => x i)) (y i) :=
    lt_iSup_iff.mp hhalf
  refine ⟨y, ?_⟩
  let W (i : Fin (d + 1)) := torusPeetreDistance (k i) (torusCoordinateLift (fun _ => x i)) (y i) ^ a
  have hw0 (i) : W i ≠ 0 := (zero_lt_one.trans_le (by
    simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_le
      (torusPeetreDistance_one_le (k i) _ _) ha)).ne'
  have hwt (i) : W i ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha (torusPeetreDistance_ne_top (k i) _ _)
  have hi : (∏ i, (W i)⁻¹) * (∏ i, W i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [ENNReal.inv_mul_cancel (hw0 _) (hwt _), Finset.prod_const_one]
  change (2 : ℝ≥0∞)⁻¹ * P < G (fun i => Torus.quotientProj (y i) 0) * ∏ i, (W i)⁻¹ at hy
  have hh := mul_le_mul_left hy.le (∏ i, W i)
  calc
    _ = (2 : ℝ≥0∞)⁻¹ * (P * ∏ i, W i) := rfl
    _ ≤ (G (fun i => Torus.quotientProj (y i) 0) * ∏ i, (W i)⁻¹) * ∏ i, W i := by
      simpa only [mul_assoc] using hh
    _ = _ := by rw [mul_assoc, hi, mul_one]

/-- One-dimensional Euclidean norm in the unique coordinate. -/
theorem torusLine_norm_eq_abs (z : Line) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The box volume ratio at dyadic scale is controlled by one Peetre distance. -/
theorem torusPeetreDistance_volume_ratio (k : ℕ) (x y : Line) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal ((|x 0 - y 0| + δ / (2 : ℝ) ^ k) / (δ / (2 : ℝ) ^ k)) ≤
      torusPeetreDistance k x y * (ENNReal.ofReal δ)⁻¹ := by
  let b : ℝ := (2 : ℝ) ^ k
  have hb : 0 < b := by dsimp [b]; positivity
  have hw : torusPeetreDistance k x y = ENNReal.ofReal (1 + b * |x 0 - y 0|) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul hb.le,
      ENNReal.ofReal_one]
    simp [torusPeetreDistance, b, ← ofReal_norm, torusLine_norm_eq_abs]
  rw [hw, ← ENNReal.ofReal_inv_of_pos hδ, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : (|x 0 - y 0| + δ / b) / (δ / b) = (δ + b * |x 0 - y 0|) * δ⁻¹ := by
    field_simp [ne_of_gt hb, ne_of_gt hδ]
    ring
  change (|x 0 - y 0| + δ / b) / (δ / b) ≤ (1 + b * |x 0 - y 0|) * δ⁻¹
  rw [he]
  exact mul_le_mul_of_nonneg_right (add_le_add hδ1 le_rfl) (inv_nonneg.mpr hδ.le)

/-- The endpoint condition absorbs every rectangle distance factor into the
corresponding powered Peetre weight. -/
theorem productPeetre_cancel_endpoint {ι : Type*} [Fintype ι] (a σ : ℝ)
    (ha : 0 ≤ a) (hσ : 0 < σ) (has : 1 ≤ a * σ)
    (W : ι → ℝ≥0∞) (hW : ∀ i, 1 ≤ W i) (hWt : ∀ i, W i ≠ ∞)
    (P K M : ℝ≥0∞)
    (h : ((4 : ℝ≥0∞)⁻¹ * (P * ∏ i, W i ^ a)) ^ σ ≤ (∏ i, W i) * (K * M)) :
    P ^ σ ≤ ((4 : ℝ≥0∞) ^ σ * K) * M := by
  let Q : ℝ≥0∞ := (∏ i, W i ^ a) ^ σ
  have hQ0 : Q ≠ 0 := by
    apply (ENNReal.rpow_pos _ _).ne'
    · exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ =>
        (zero_lt_one.trans_le (by simpa only [ENNReal.rpow_zero] using
          ENNReal.rpow_le_rpow_of_exponent_le (hW i) ha)).ne'))
    · exact ENNReal.prod_ne_top (fun i _ => ENNReal.rpow_ne_top_of_nonneg ha (hWt i))
  have hQt : Q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hσ.le
    (ENNReal.prod_ne_top (fun i _ => ENNReal.rpow_ne_top_of_nonneg ha (hWt i)))
  have hprod : (∏ i, W i) ≤ Q := by
    unfold Q
    rw [← ENNReal.prod_rpow_of_nonneg hσ.le]
    apply Finset.prod_le_prod
    intro i _
    rw [← ENNReal.rpow_mul]
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le (hW i) has
  have hh := h.trans (mul_le_mul' hprod le_rfl)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
    ENNReal.inv_rpow] at hh
  have hc : ((4 : ℝ≥0∞) ^ σ)⁻¹ * P ^ σ ≤ K * M := by
    have hh' := mul_le_mul_right hh Q⁻¹
    have he : Q⁻¹ * (((4 : ℝ≥0∞) ^ σ)⁻¹ * (P ^ σ * Q)) =
        ((4 : ℝ≥0∞) ^ σ)⁻¹ * P ^ σ := by
      rw [show Q⁻¹ * (((4 : ℝ≥0∞) ^ σ)⁻¹ * (P ^ σ * Q)) =
        (Q⁻¹ * Q) * (((4 : ℝ≥0∞) ^ σ)⁻¹ * P ^ σ) by ring,
        ENNReal.inv_mul_cancel hQ0 hQt, one_mul]
    rw [he, ← mul_assoc, ENNReal.inv_mul_cancel hQ0 hQt, one_mul] at hh'
    exact hh'
  have h40 : (4 : ℝ≥0∞) ^ σ ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have h4t : (4 : ℝ≥0∞) ^ σ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hσ.le (by norm_num)
  have hh' := (ENNReal.inv_mul_le_iff h40 h4t).mp hc
  simpa only [mul_assoc] using hh'

set_option maxHeartbeats 1500000 in
/-- The product Peetre endpoint, controlled by the genuine strong rectangle
maximal function. The power may be below one and equality aσ = 1 is allowed. -/
theorem torusPolynomial_productPeetre_endpoint {d : ℕ} {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (has : 1 ≤ a * σ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (k : Fin (d + 1) → ℕ)
      (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ),
      (∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ (2 : ℝ) ^ (k i + 1)) →
      ∀ x : X d,
        torusProductPeetre k a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x ^ σ ≤
          C * torusStrongMax (fun z => ‖torusFinitePolynomial S c z‖ₑ ^ σ) x := by
  obtain ⟨L, hL⟩ := exists_nat_gt a
  let D := (2 : ℝ≥0∞) ^ (2 + L) * Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (2 + L) *
    Rd.peetreIntegral Line 2
  have hD : D ≠ ∞ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (Rd.schwartzDecayConst_ne_top _ _ _))
    apply Rd.peetreIntegral_ne_top
    rw [finrank_euclideanSpace]
    norm_num
  let A := ((d + 1 : ℕ) : ℝ≥0∞) * D * (((2 : ℝ≥0∞) ^ a) ^ (d + 1))
  have hA : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hD)
    (ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg ha ENNReal.ofNat_ne_top))
  let δ : ℝ := (4 * (1 + A.toReal))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    unfold δ
    apply inv_le_one_of_one_le₀
    linarith [ENNReal.toReal_nonneg (a := A)]
  have hAδ : A * ENNReal.ofReal δ ≤ (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply ENNReal.ofReal_le_ofReal
    unfold δ
    have hpos : (0 : ℝ) < 4 * (1 + A.toReal) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    ring_nf
    linarith
  let C := (4 : ℝ≥0∞) ^ σ * (ENNReal.ofReal δ)⁻¹ ^ (d + 1)
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hσ.le (by norm_num))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hδ).ne')), ?_⟩
  intro k S c hS x
  let g := torusFinitePolynomial S c
  let G : X d → ℝ≥0∞ := fun z => ‖g z‖ₑ
  let P := torusProductPeetre k a G x
  have hP : P ≠ ∞ := by
    have hbound (z : X d) : G z ≤ ∑ n ∈ S, ‖c n‖ₑ := by
      refine (eNorm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro n _
      have hn : ‖UnitAddTorus.mFourier n z‖ₑ = 1 := by
        rw [← ofReal_norm, UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one]
      rw [eNorm_mul, hn, mul_one]
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun _ _ => eNorm_ne_top))
      (torusProductPeetre_le_bound k ha G x _ hbound)
  change P ^ σ ≤ C * torusStrongMax (fun z => G z ^ σ) x
  by_cases hP0 : P = 0
  · rw [hP0, ENNReal.zero_rpow_of_pos hσ]
    exact zero_le
  obtain ⟨y, hy⟩ := exists_torusProductPeetre_half k ha G x hP0 hP
  let W (i : Fin (d + 1)) := torusPeetreDistance (k i) (torusCoordinateLift (fun _ => x i)) (y i)
  let T : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹ * (P * ∏ i, W i ^ a)
  have hWt (i) : W i ≠ ∞ := torusPeetreDistance_ne_top (k i) _ _
  have hTt : T ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top hP (ENNReal.prod_ne_top (fun i _ => ENNReal.rpow_ne_top_of_nonneg ha (hWt i))))
  have htwo : T + T = (2 : ℝ≥0∞)⁻¹ * (P * ∏ i, W i ^ a) := by
    unfold T
    rw [← add_mul]
    congr 1
    apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
    rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
    norm_num
  let ρ (i : Fin (d + 1)) := δ / (2 : ℝ) ^ (k i)
  have hρ (i) : 0 < ρ i := by dsimp [ρ]; positivity
  have hlocal (z : Fin (d + 1) → Line)
      (hz : z ∈ torusLiftedRectangle (fun i => y i 0 - ρ i) (fun i => y i 0 + ρ i)) :
      T ^ σ ≤ G (fun i => Torus.quotientProj (z i) 0) ^ σ := by
    have hnear (i : Fin (d + 1)) : ‖((2 : ℝ) ^ (k i)) • (z i - y i)‖ₑ ≤ ENNReal.ofReal δ := by
      have hi := Set.mem_univ_pi.mp hz i
      have hcoord : |z i 0 - y i 0| ≤ ρ i := by
        have hh : -(ρ i) < z i 0 - y i 0 ∧ z i 0 - y i 0 < ρ i := by
          change y i 0 - ρ i < z i 0 ∧ z i 0 < y i 0 + ρ i at hi
          constructor <;> linarith [hi.1, hi.2]
        exact (abs_lt.mpr hh).le
      rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity), torusLine_norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      have hb : (0 : ℝ) < 2 ^ (k i) := by positivity
      exact (le_div_iff₀' hb).mp hcoord
    have hδ' : ENNReal.ofReal δ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hδ1
    have hd := torusPolynomial_box_diff_le_productPeetre k ha L hL.le S c hS x y z
      (ENNReal.ofReal δ) hδ' hnear
    have hd' : ‖g (fun i => Torus.quotientProj (z i) 0) - g (fun i => Torus.quotientProj (y i) 0)‖ₑ ≤ T := by
      apply hd.trans
      change ((d + 1 : ℕ) : ℝ≥0∞) * (D * ENNReal.ofReal δ * (P * (((2 : ℝ≥0∞) ^ a) ^ (d + 1) * ∏ i, W i ^ a))) ≤ T
      have he : ((d + 1 : ℕ) : ℝ≥0∞) * (D * ENNReal.ofReal δ * (P * (((2 : ℝ≥0∞) ^ a) ^ (d + 1) * ∏ i, W i ^ a))) =
          (A * ENNReal.ofReal δ) * (P * ∏ i, W i ^ a) := by dsimp [A]; ring
      rw [he]
      exact mul_le_mul' hAδ le_rfl
    have htri : G (fun i => Torus.quotientProj (y i) 0) ≤
        G (fun i => Torus.quotientProj (z i) 0) + T := by
      have ht : ‖g (fun i => Torus.quotientProj (y i) 0)‖ₑ ≤
          ‖g (fun i => Torus.quotientProj (z i) 0)‖ₑ +
            ‖g (fun i => Torus.quotientProj (z i) 0) - g (fun i => Torus.quotientProj (y i) 0)‖ₑ := by
        simpa only [sub_sub_cancel, eNorm_sub_rev] using
          (eNorm_sub_le : ‖g (fun i => Torus.quotientProj (z i) 0) -
            (g (fun i => Torus.quotientProj (z i) 0) - g (fun i => Torus.quotientProj (y i) 0))‖ₑ ≤ _)
      exact ht.trans (add_le_add le_rfl hd')
    have hlow : T ≤ G (fun i => Torus.quotientProj (z i) 0) := by
      have h := (htwo.le.trans hy).trans htri
      exact (ENNReal.add_le_add_iff_right hTt).mp h
    exact ENNReal.rpow_le_rpow hlow hσ.le
  have hg : Measurable (fun z => G z ^ σ) := (continuous_torusFinitePolynomial S c).measurable.eNorm.pow_const σ
  have hmax := torusStrongMax_of_local_box x (fun i => y i 0) ρ hρ (fun z => G z ^ σ) hg (T ^ σ) hlocal
  have hratio : (∏ i, ENNReal.ofReal ((|torusCoordinateLift (fun _ => x i) 0 - y i 0| + ρ i) / ρ i)) ≤
      (∏ i, W i) * ((ENNReal.ofReal δ)⁻¹ ^ (d + 1)) := by
    have hh := Finset.prod_le_prod (s := Finset.univ) (fun i _ =>
      torusPeetreDistance_volume_ratio (k i) (torusCoordinateLift (fun _ => x i)) (y i) hδ hδ1)
    simpa only [ρ, W, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
  have hh : ((4 : ℝ≥0∞)⁻¹ * (P * ∏ i, W i ^ a)) ^ σ ≤
      (∏ i, W i) * ((ENNReal.ofReal δ)⁻¹ ^ (d + 1) * torusStrongMax (fun z => G z ^ σ) x) := by
    exact hmax.trans (by simpa only [mul_assoc] using mul_le_mul_left hratio _)
  exact productPeetre_cancel_endpoint a σ ha hσ has W (fun i => torusPeetreDistance_one_le _ _ _) hWt P _ _ hh

end SparseGridCertificate
