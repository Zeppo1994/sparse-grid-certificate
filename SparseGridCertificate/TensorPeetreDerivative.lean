import SparseGridCertificate.TrigCoordinatePeetreDerivative
import SparseGridCertificate.TensorPeetreBandwidth

open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- Taking a partial derivative inside the product Peetre supremum costs
one power of the bandwidth in that coordinate. -/
theorem torusPolynomialCoordinateDerivative_le_productPeetre {d : ℕ}
    (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a) (L : ℕ) (hL : a ≤ L)
    (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ (2 : ℝ) ^ (k i + 1))
    (x : X d) (i : Fin (d + 1)) :
    torusProductPeetre k a (fun z => ‖torusFinitePolynomial S
        (fun n => torusCoordinateDerivativeSymbol i n * c n) z‖ₑ) x ≤
      coordinatePeetreDerivativeConstant 2 L * 2 ^ k i *
        torusProductPeetre k a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x := by
  let D := coordinatePeetreDerivativeConstant 2 L
  let P := torusProductPeetre k a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x
  unfold torusProductPeetre
  apply iSup_le
  intro y
  let t : X d := fun j => Torus.quotientProj (y j) 0
  let W (j : Fin (d + 1)) :=
    torusPeetreDistance (k j) (torusCoordinateLift (fun _ => x j)) (y j) ^ a
  let W₀ := ∏ j ∈ Finset.univ.erase i, W j
  let W₁ := ∏ j ∈ Finset.univ.erase i, (W j)⁻¹
  let ψ := ‖torusFinitePolynomial S (fun n => torusCoordinateDerivativeSymbol i n * c n) t‖ₑ
  have hW (j : Fin (d + 1)) : W j ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ha (torusPeetreDistance_ne_top (k j) _ _)
  have hW₀ (j : Fin (d + 1)) : W j ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (zero_lt_one.trans_le (torusPeetreDistance_one_le (k j) _ _)) ha).ne'
  have hpair : W₀ * W₁ = 1 := by
    unfold W₀ W₁
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    exact ENNReal.mul_inv_cancel (hW₀ j) (hW j)
  let G (z : Line) := torusFinitePolynomial S c (Function.update t i (Torus.quotientProj z 0))
  have hG (z : Line) : G z = torusFinitePolynomial (torusPolynomialSectionModes S i)
      (torusPolynomialSectionCoefficients S c i t) (Torus.quotientProj z) :=
    torusFinitePolynomial_update_eq_section S c i t _
  have h := torusPolynomialCoordinateDerivative_weighted_le 2 L (k i) ha hL S c i
    (fun n hn => hS n hn i) x y
  change ψ * (W i)⁻¹ ≤ D * 2 ^ k i * periodicPeetre (k i) a G (torusCoordinateLift (fun _ => x i)) at h
  have hsec : periodicPeetre (k i) a G (torusCoordinateLift (fun _ => x i)) ≤ P * W₀ := by
    rw [show G = _ from funext hG]
    exact torusPolynomial_section_peetre_le k ha S c x y i
  change ψ * (∏ j, (W j)⁻¹) ≤ D * 2 ^ k i * P
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  calc
    _ = (ψ * (W i)⁻¹) * W₁ := by unfold W₁; ring
    _ ≤ (D * 2 ^ k i * (P * W₀)) * W₁ := mul_le_mul' (h.trans (mul_le_mul' le_rfl hsec)) le_rfl
    _ = _ := by
      rw [show (D * 2 ^ k i * (P * W₀)) * W₁ = (D * 2 ^ k i * P) * (W₀ * W₁) by ring, hpair, mul_one]

/-- Appendix A's mixed derivative estimate for dyadic bandwidth vectors.
The differentiated polynomial implements the actual iterated partials. -/
theorem torusPolynomialPartialDerivatives_le_productPeetre {d : ℕ}
    (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a) (L : ℕ) (hL : a ≤ L)
    (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ (2 : ℝ) ^ (k i + 1))
    (e : Finset (Fin (d + 1))) (x : X d) :
    torusProductPeetre k a (fun z => ‖torusPolynomialPartialDerivatives S c e z‖ₑ) x ≤
      coordinatePeetreDerivativeConstant 2 L ^ e.card * (∏ i ∈ e, (2 : ℝ≥0∞) ^ k i) *
        torusProductPeetre k a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x := by
  let D := coordinatePeetreDerivativeConstant 2 L
  induction e using Finset.induction_on with
  | empty => simp only [torusPolynomialPartialDerivatives_empty, Finset.card_empty, pow_zero,
    Finset.prod_empty, one_mul, le_refl]
  | insert i e hi ih =>
    let c' (n : Fin (d + 1) → ℤ) := (∏ j ∈ e, torusCoordinateDerivativeSymbol j n) * c n
    have hh := torusPolynomialCoordinateDerivative_le_productPeetre k ha L hL S c' hS x i
    have he : torusPolynomialPartialDerivatives S c (insert i e) =
        torusFinitePolynomial S (fun n => torusCoordinateDerivativeSymbol i n * c' n) := by
      simp only [torusPolynomialPartialDerivatives, c', Finset.prod_insert hi, mul_assoc]
    rw [he]
    change _ ≤ D ^ (insert i e).card * (∏ j ∈ insert i e, (2 : ℝ≥0∞) ^ k j) * _
    refine hh.trans ((mul_le_mul' le_rfl ih).trans_eq ?_)
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, pow_succ]
    ring

/-- The mixed partial derivative bound for every rectangular bandwidth
in the range of Appendix A. -/
theorem torusPolynomialPartialDerivatives_le_productPeetreAtBandwidth {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Fin (d + 1) → ℝ) (S : Finset (Fin (d + 1) → ℤ))
      (c : (Fin (d + 1) → ℤ) → ℂ), (∀ i, 1 ≤ b i) → (∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i) →
      ∀ (e : Finset (Fin (d + 1))) (x : X d),
        torusProductPeetreAtBandwidth b a (fun z => ‖torusPolynomialPartialDerivatives S c e z‖ₑ) x ≤
          C * (∏ i ∈ e, ENNReal.ofReal (b i)) *
            torusProductPeetreAtBandwidth b a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x := by
  obtain ⟨L, hL⟩ := exists_nat_gt a
  let D := coordinatePeetreDerivativeConstant 2 L
  let A := (max 1 D) ^ (d + 1)
  let K := ((2 : ℝ≥0∞) ^ a) ^ (d + 1)
  have hD : D ≠ ∞ := coordinatePeetreDerivativeConstant_ne_top (by norm_num)
  have hA : A ≠ ∞ := ENNReal.pow_ne_top (max_lt ENNReal.one_lt_top hD.lt_top).ne
  have hK : K ≠ ∞ := ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg ha (by norm_num))
  refine ⟨A * K, ENNReal.mul_ne_top hA hK, ?_⟩
  intro b S c hb hS e x
  obtain ⟨k, hlo, hhi⟩ := exists_dyadicBandwidthEnvelope b
  have hlow (i : Fin (d + 1)) : (2 : ℝ) ^ k i ≤ b i := by
    simpa only [max_eq_right (hb i)] using hlo i
  have hhigh (i : Fin (d + 1)) : b i ≤ (2 : ℝ) ^ (k i + 1) := by
    simpa only [max_eq_right (hb i)] using (hhi i).le
  let G (z : X d) := ‖torusFinitePolynomial S c z‖ₑ
  let H (z : X d) := ‖torusPolynomialPartialDerivatives S c e z‖ₑ
  have hchange : torusProductPeetre k a G x ≤ K * torusProductPeetreAtBandwidth b a G x := by
    rw [← torusProductPeetreAtBandwidth_dyadic]
    apply torusProductPeetreAtBandwidth_le_of_le_double ha _ G x
    intro i
    simpa only [pow_succ, mul_comm _ (2 : ℝ)] using hhigh i
  have hpow : D ^ e.card ≤ A :=
    (pow_le_pow_left' (le_max_right 1 D) e.card).trans
      (pow_le_pow_right₀ (le_max_left 1 D) (by simpa using e.card_le_univ))
  have hprod : (∏ i ∈ e, (2 : ℝ≥0∞) ^ k i) ≤ ∏ i ∈ e, ENNReal.ofReal (b i) := by
    exact Finset.prod_le_prod (fun i _ => by
      simpa only [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (hlow i))
  calc
    _ ≤ torusProductPeetre k a H x := by
      rw [← torusProductPeetreAtBandwidth_dyadic]
      exact torusProductPeetreAtBandwidth_antitone ha hlow H x
    _ ≤ D ^ e.card * (∏ i ∈ e, (2 : ℝ≥0∞) ^ k i) * torusProductPeetre k a G x :=
      torusPolynomialPartialDerivatives_le_productPeetre k ha L hL.le S c (fun n hn i => (hS n hn i).trans (hhigh i)) e x
    _ ≤ (A * ∏ i ∈ e, ENNReal.ofReal (b i)) * (K * torusProductPeetreAtBandwidth b a G x) :=
      mul_le_mul' (mul_le_mul' hpow hprod) hchange
    _ = _ := by ring

end SparseGridCertificate
