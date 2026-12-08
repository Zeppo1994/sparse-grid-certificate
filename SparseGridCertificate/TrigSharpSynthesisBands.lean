import SparseGridCertificate.TrigSharpSynthesisAxis
import SparseGridCertificate.MixedSobolev
import Mathlib.Basic.Denumerable

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private def bandNegativeLower (k : ℕ) : ℤ := 1 - 2 ^ k
private def bandNegativeUpper (k : ℕ) : ℤ := min 0 (1 - ((2 : ℕ) ^ k / 2 : ℕ))
private def bandPositiveLower (k : ℕ) : ℤ := (2 : ℕ) ^ k / 2
private def bandPositiveUpper (k : ℕ) : ℤ := 2 ^ k

private theorem bandIcc_nonempty_negative (k : ℕ) : bandNegativeLower k ≤ bandNegativeUpper k := by
  have hp : (0 : ℕ) < 2 ^ k := by positivity
  have hv : (2 : ℕ) ^ k / 2 ≤ 2 ^ k := Nat.div_le_self _ _
  unfold bandNegativeLower bandNegativeUpper
  apply le_min
  · have hh : (1 : ℤ) ≤ 2 ^ k := by exact_mod_cast hp
    omega
  · have hh : (((2 : ℕ) ^ k / 2 : ℕ) : ℤ) ≤ 2 ^ k := by exact_mod_cast hv
    omega

private theorem bandIcc_nonempty_positive (k : ℕ) : bandPositiveLower k ≤ bandPositiveUpper k := by
  have hh : (2 : ℕ) ^ k / 2 ≤ 2 ^ k := Nat.div_le_self _ _
  unfold bandPositiveLower bandPositiveUpper
  exact_mod_cast hh

private theorem frequencyBand_eq_two_intervals (k : ℕ) (n : ℤ) :
    n ∈ frequencyBand k ↔
      (bandNegativeLower k ≤ n ∧ n < bandNegativeUpper k) ∨ (bandPositiveLower k ≤ n ∧ n < bandPositiveUpper k) := by
  rw [mem_frequencyBand]
  have hNatAbs : (n.natAbs : ℤ) = |n| := by exact Int.natCast_natAbs n
  have he : ((2 : ℕ) ^ k / 2 ≤ n.natAbs ∧ n.natAbs < (2 : ℕ) ^ k) ↔
      (bandPositiveLower k ≤ |n| ∧ |n| < bandPositiveUpper k) := by
    rw [← hNatAbs]
    unfold bandPositiveLower bandPositiveUpper
    exact_mod_cast Iff.rfl
  rw [he]
  unfold bandNegativeLower bandNegativeUpper bandPositiveLower bandPositiveUpper
  by_cases hn : 0 ≤ n
  · rw [abs_of_nonneg hn]
    have hneg : ¬ n < min 0 (1 - (↑((2 : ℕ) ^ k / 2) : ℤ)) := fun h => (h.trans_le (min_le_left _ _)).not_ge hn
    exact ⟨Or.inr, fun h => h.elim (fun h => False.elim (hneg h.2)) id⟩
  · rw [abs_of_neg (lt_of_not_ge hn), lt_min_iff]
    have hpos : (0 : ℤ) ≤ ((2 : ℕ) ^ k / 2 : ℕ) := by positivity
    omega

private theorem frequencyBand_intervals_disjoint (k : ℕ) (n : ℤ) :
    ¬ ((bandNegativeLower k ≤ n ∧ n < bandNegativeUpper k) ∧ (bandPositiveLower k ≤ n ∧ n < bandPositiveUpper k)) := by
  rintro ⟨hn, hp⟩
  have hlt : n < 0 := hn.2.trans_le (min_le_left _ _)
  have hge : 0 ≤ n := (by unfold bandPositiveLower; positivity : 0 ≤ bandPositiveLower k).trans hp.1
  exact hlt.not_ge hge

/-- The sharp dyadic band extracted along one coordinate from a polynomial. -/
def axisBandFrequencies {d : ℕ} (i : Fin d) (k : ℕ) (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  S.filter (fun n => n i ∈ frequencyBand k)

private theorem torusAxisBandPolynomial_eq_interval_add {d : ℕ} (i : Fin d) (k : ℕ) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    torusFinitePolynomial (axisBandFrequencies i k S) c x =
      torusFinitePolynomial (axisIntervalFrequencies i (bandNegativeLower k) (bandNegativeUpper k) S) c x +
      torusFinitePolynomial (axisIntervalFrequencies i (bandPositiveLower k) (bandPositiveUpper k) S) c x := by
  simp only [torusFinitePolynomial, axisBandFrequencies, axisIntervalFrequencies, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [if_congr (frequencyBand_eq_two_intervals k (n i)) rfl rfl]
  by_cases hn : bandNegativeLower k ≤ n i ∧ n i < bandNegativeUpper k
  · have hp := fun h => frequencyBand_intervals_disjoint k (n i) ⟨hn, h⟩
    rw [ite_eq_left (Or.inl hn), ite_eq_left hn, ite_eq_right hp, add_zero]
  · rw [ite_eq_right hn, zero_add]
    apply if_congr (or_iff_right hn) rfl rfl

/-- The vector estimate for exact sharp band selection along one axis.
Each vector component may use its own dyadic band. -/
theorem torusAxisBand_vector_le {d : ℕ} (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) (i : Fin (d + 1))
    (k : ℕ → ℕ) (S : ℕ → Finset (Fin (d + 1) → ℤ)) (c : ℕ → ((Fin (d + 1) → ℤ) → ℂ)) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (axisBandFrequencies i (k l) (S l)) (c l) x‖ₑ))
        (ENNReal.ofReal p) volume ≤ 2 * axisIntervalVectorConstant p m *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (ENNReal.ofReal p) volume := by
  let C := axisIntervalVectorConstant p m
  let U (l : ℕ) (x : X d) := torusFinitePolynomial (S l) (c l) x
  let V (l : ℕ) (x : X d) := torusFinitePolynomial (axisBandFrequencies i (k l) (S l)) (c l) x
  let F (l : ℕ) (x : X d) := torusFinitePolynomial (axisIntervalFrequencies i (bandNegativeLower (k l)) (bandNegativeUpper (k l)) (S l)) (c l) x
  let G (l : ℕ) (x : X d) := torusFinitePolynomial (axisIntervalFrequencies i (bandPositiveLower (k l)) (bandPositiveUpper (k l)) (S l)) (c l) x
  let Sq (H : ℕ → X d → ℂ) (x : X d) := ENNReal.lqNorm 2 (fun l => ‖H l x‖ₑ)
  have hV : Measurable (Sq V) := measurable_lqNorm_comp (fun _ => (continuous_torusFinitePolynomial _ _).measurable.eNorm) 2
  have hp₁ : 1 ≤ ENNReal.ofReal p := Fact.out
  have hpoint (x : X d) : Sq V x ≤ Sq F x + Sq G x := by
    refine (ENNReal.lqNorm_mono fun l => ?_).trans (ENNReal.lqNorm_add_le (by norm_num) _ _)
    change ‖V l x‖ₑ ≤ ‖F l x‖ₑ + ‖G l x‖ₑ
    rw [show V l x = F l x + G l x from torusAxisBandPolynomial_eq_interval_add _ _ _ _ _]
    exact eNorm_add_le _ _
  have hn := torusAxisInterval_vector_le p hp m hm hpm i (fun l => bandNegativeLower (k l))
    (fun l => bandNegativeUpper (k l)) (fun l => bandIcc_nonempty_negative (k l)) S c
  have hg := torusAxisInterval_vector_le p hp m hm hpm i (fun l => bandPositiveLower (k l))
    (fun l => bandPositiveUpper (k l)) (fun l => bandIcc_nonempty_positive (k l)) S c
  calc
    eLpNorm (Sq V) (ENNReal.ofReal p) volume ≤ eLpNorm (Sq F + Sq G) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_eNorm hV.aestronglyMeasurable (fun x => by simpa only [eNorm_eq_self, Pi.add_apply] using hpoint x)
    _ ≤ _ := eLpNorm_add_le hp₁
    _ ≤ C * eLpNorm (Sq U) (ENNReal.ofReal p) volume + C * eLpNorm (Sq U) (ENNReal.ofReal p) volume := add_le_add hn hg
    _ = _ := by change _ = 2 * C * eLpNorm (Sq U) _ _; ring

/-- Retain the requested product of sharp bands along a list of axes. -/
def axesBandFrequencies {d : ℕ} (is : List (Fin d)) (k : Fin d → ℕ) (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  is.foldr (fun i S' => axisBandFrequencies i (k i) S') S

private theorem mem_axesBandFrequencies {d : ℕ} (is : List (Fin d)) (k : Fin d → ℕ) (S : Finset (Fin d → ℤ))
    (n : Fin d → ℤ) : n ∈ axesBandFrequencies is k S ↔ n ∈ S ∧ ∀ i ∈ is, n i ∈ frequencyBand (k i) := by
  induction is with
  | nil => simp [axesBandFrequencies]
  | cons i is ih =>
    change (n ∈ axisBandFrequencies i (k i) (axesBandFrequencies is k S)) ↔ _
    simp [axisBandFrequencies, ih, and_left_comm, and_assoc, and_comm]

/-- Sharp product-band projections are vector bounded, uniformly in the
choices of component frequency bands. -/
theorem torusAxesBand_vector_nat_le {d : ℕ} (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (is : List (Fin (d + 1))) (k : ℕ → Fin (d + 1) → ℕ) (S : ℕ → Finset (Fin (d + 1) → ℤ))
    (c : ℕ → ((Fin (d + 1) → ℤ) → ℂ)) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (axesBandFrequencies is (k l) (S l)) (c l) x‖ₑ))
        (ENNReal.ofReal p) volume ≤ (2 * axisIntervalVectorConstant p m) ^ is.length *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (ENNReal.ofReal p) volume := by
  induction is with
  | nil => simp [axesBandFrequencies]
  | cons i is ih =>
    have h := torusAxisBand_vector_le p hp m hm hpm i (fun l => k l i)
      (fun l => axesBandFrequencies is (k l) (S l)) c
    refine h.trans ((mul_le_mul_right ih _).trans_eq ?_)
    rw [List.length_cons, pow_succ']
    ac_rfl

theorem axesBandFrequencies_finRange {d : ℕ} (k : Fin d → ℕ) (S : Finset (Fin d → ℤ)) :
    axesBandFrequencies (List.finRange d) k S = S.filter (fun n => n ∈ frequencyBox k) := by
  ext n
  simp [mem_axesBandFrequencies, frequencyBox, Fintype.mem_piFinset]

/-- The sharp product-band vector estimate for any countably infinite
index of polynomial components. -/
theorem torusSharpBands_vector_le {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable I] [Infinite I] {d : ℕ}
    (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (k : I → Fin (d + 1) → ℕ) (S : I → Finset (Fin (d + 1) → ℤ))
    (c : I → ((Fin (d + 1) → ℤ) → ℂ)) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun l =>
      ‖torusFinitePolynomial ((S l).filter (fun n => n ∈ frequencyBox (k l))) (c l) x‖ₑ))
        (ENNReal.ofReal p) volume ≤ (2 * axisIntervalVectorConstant p m) ^ (d + 1) *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ))
          (ENNReal.ofReal p) volume := by
  obtain ⟨de⟩ := nonempty_denumerable I
  letI : Denumerable I := de
  let e := (Denumerable.eqv I).symm
  have h := torusAxesBand_vector_nat_le p hp m hm hpm (List.finRange (d + 1))
    (fun l => k (e l)) (fun l => S (e l)) (fun l => c (e l))
  simp only [axesBandFrequencies_finRange, List.length_finRange] at h
  simp_rw [show ∀ x : X d, ENNReal.lqNorm 2 (fun l =>
      ‖torusFinitePolynomial ((S (e l)).filter (fun n => n ∈ frequencyBox (k (e l)))) (c (e l)) x‖ₑ) =
      ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial
        ((S l).filter (fun n => n ∈ frequencyBox (k l))) (c l) x‖ₑ) from fun x =>
          ENNReal.lqNorm_comp_equiv e (fun l =>
            ‖torusFinitePolynomial ((S l).filter (fun n => n ∈ frequencyBox (k l))) (c l) x‖ₑ),
    show ∀ x : X d, ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (S (e l)) (c (e l)) x‖ₑ) =
      ENNReal.lqNorm 2 (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ) from fun x =>
        ENNReal.lqNorm_comp_equiv e (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)] at h
  exact h

end SparseGridCertificate
