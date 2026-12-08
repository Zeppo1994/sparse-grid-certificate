import SparseGridCertificate.TensorStrongPeetreEndpoint

open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- The Peetre weight in a single variable at a real bandwidth. -/
noncomputable def torusBandwidthPeetreWeight (b a : ℝ) (x y : Line) : ℝ≥0∞ :=
  ((1 + ENNReal.ofReal b * ‖x - y‖ₑ) ^ a)⁻¹

/-- The product Peetre supremum at independent, real coordinate bandwidths. -/
noncomputable def torusProductPeetreAtBandwidth {d : ℕ} (b : Fin (d + 1) → ℝ)
    (a : ℝ) (G : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ y : Fin (d + 1) → Line,
    G (fun i => Torus.quotientProj (y i) 0) *
      ∏ i, torusBandwidthPeetreWeight (b i) a (torusCoordinateLift (fun _ => x i)) (y i)

theorem torusProductPeetreAtBandwidth_dyadic {d : ℕ} (k : Fin (d + 1) → ℕ) (a : ℝ)
    (G : X d → ℝ≥0∞) (x : X d) :
    torusProductPeetreAtBandwidth (fun i => (2 : ℝ) ^ k i) a G x = torusProductPeetre k a G x := by
  simp only [torusProductPeetreAtBandwidth, torusProductPeetre, torusBandwidthPeetreWeight,
    coordinatePeetreWeight, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

theorem torusBandwidthPeetreWeight_le_one (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (x y : Line) :
    torusBandwidthPeetreWeight b a x y ≤ 1 := by
  unfold torusBandwidthPeetreWeight
  apply ENNReal.inv_le_one.mpr
  simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal b * ‖x - y‖ₑ from le_self_add) ha

theorem torusBandwidthPeetreWeight_antitone {b c a : ℝ} (ha : 0 ≤ a) (hbc : b ≤ c) (x y : Line) :
    torusBandwidthPeetreWeight c a x y ≤ torusBandwidthPeetreWeight b a x y := by
  unfold torusBandwidthPeetreWeight
  apply ENNReal.inv_le_inv.mpr
  exact ENNReal.rpow_le_rpow (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hbc) le_rfl)) ha

theorem torusBandwidthPeetreWeight_le_of_le_double {b c a : ℝ} (ha : 0 ≤ a)
    (hc : c ≤ 2 * b) (x y : Line) :
    torusBandwidthPeetreWeight b a x y ≤ (2 : ℝ≥0∞) ^ a * torusBandwidthPeetreWeight c a x y := by
  let W (b : ℝ) : ℝ≥0∞ := (1 + ENNReal.ofReal b * ‖x - y‖ₑ) ^ a
  have hW₀ (b : ℝ) : W b ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (zero_lt_one.trans_le le_self_add) ha).ne'
  have hW (b : ℝ) : W b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top⟩)
  have he : ENNReal.ofReal c ≤ (2 : ℝ≥0∞) * ENNReal.ofReal b := by
    simpa only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hc
  have hbase : 1 + ENNReal.ofReal c * ‖x - y‖ₑ ≤
      (2 : ℝ≥0∞) * (1 + ENNReal.ofReal b * ‖x - y‖ₑ) := by
    calc
      _ ≤ 2 + ((2 : ℝ≥0∞) * ENNReal.ofReal b) * ‖x - y‖ₑ := add_le_add (by norm_num) (mul_le_mul' he le_rfl)
      _ = _ := by ring
  have hw : W c ≤ (2 : ℝ≥0∞) ^ a * W b := by
    unfold W
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ha]
    exact ENNReal.rpow_le_rpow hbase ha
  change (W b)⁻¹ ≤ (2 : ℝ≥0∞) ^ a * (W c)⁻¹
  calc
    _ = (W c * (W b)⁻¹) * (W c)⁻¹ := by
      rw [show (W c * (W b)⁻¹) * (W c)⁻¹ = (W c * (W c)⁻¹) * (W b)⁻¹ by ring,
        ENNReal.mul_inv_cancel (hW₀ c) (hW c), one_mul]
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      exact (ENNReal.mul_inv_le_iff (hW₀ b) (hW b)).mpr hw

/-- Increasing the bandwidth shrinks the corresponding product Peetre
supremum. -/
theorem torusProductPeetreAtBandwidth_antitone {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {b c : Fin (d + 1) → ℝ} (hbc : ∀ i, b i ≤ c i) (G : X d → ℝ≥0∞) (x : X d) :
    torusProductPeetreAtBandwidth c a G x ≤ torusProductPeetreAtBandwidth b a G x :=
  iSup_mono (fun y => mul_le_mul' le_rfl (Finset.prod_le_prod
    (fun i _ => torusBandwidthPeetreWeight_antitone ha (hbc i) _ (y i))))

/-- Doubling each bandwidth changes the norm by at most (2^{ad}). -/
theorem torusProductPeetreAtBandwidth_le_of_le_double {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {b c : Fin (d + 1) → ℝ} (hc : ∀ i, c i ≤ 2 * b i) (G : X d → ℝ≥0∞) (x : X d) :
    torusProductPeetreAtBandwidth b a G x ≤
      ((2 : ℝ≥0∞) ^ a) ^ (d + 1) * torusProductPeetreAtBandwidth c a G x := by
  unfold torusProductPeetreAtBandwidth
  rw [ENNReal.mul_iSup]
  apply iSup_mono
  intro y
  refine (mul_le_mul' le_rfl (Finset.prod_le_prod
    (fun i _ => torusBandwidthPeetreWeight_le_of_le_double ha (hc i) _ (y i)))).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Each bandwidth above one has a dyadic lower envelope within a factor
of two, chosen independently in every variable. -/
theorem exists_dyadicBandwidthEnvelope {d : ℕ} (b : Fin d → ℝ) :
    ∃ k : Fin d → ℕ, (∀ i, (2 : ℝ) ^ k i ≤ max 1 (b i)) ∧ (∀ i, max 1 (b i) < (2 : ℝ) ^ (k i + 1)) := by
  have h (u : ℝ) (hu : 1 ≤ u) : ∃ k : ℕ, (2 : ℝ) ^ k ≤ u ∧ u < 2 ^ (k + 1) := by
    have hex : ∃ n : ℕ, u < (2 : ℝ) ^ n :=
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
        (Filter.eventually_gt_atTop u)).exists
    let n := Nat.find hex
    have hn : u < (2 : ℝ) ^ n := Nat.find_spec hex
    have hn₀ : n ≠ 0 := by
      intro hzero
      rw [hzero, pow_zero] at hn
      exact hn.not_ge hu
    refine ⟨n - 1, ?_, ?_⟩
    · exact le_of_not_gt (Nat.find_min hex (by omega : n - 1 < Nat.find hex))
    · rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn₀)]
  choose k hk using fun i => h (max 1 (b i)) (le_max_left _ _)
  exact ⟨k, fun i => (hk i).1, fun i => (hk i).2⟩

/-- If the function is independent of every low-bandwidth coordinate,
raising those bandwidths to one leaves the supremum unchanged. -/
theorem torusProductPeetreAtBandwidth_max_one_eq {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (b : Fin (d + 1) → ℝ) (G : X d → ℝ≥0∞)
    (hG : ∀ t u : X d, (∀ i, 1 ≤ b i → t i = u i) → G t = G u) (x : X d) :
    torusProductPeetreAtBandwidth (fun i => max 1 (b i)) a G x =
      torusProductPeetreAtBandwidth b a G x := by
  apply le_antisymm (torusProductPeetreAtBandwidth_antitone ha (fun i => le_max_right _ _) G x)
  unfold torusProductPeetreAtBandwidth
  apply iSup_le
  intro y
  let x₀ (i : Fin (d + 1)) := torusCoordinateLift (fun _ => x i)
  let z (i : Fin (d + 1)) := if 1 ≤ b i then y i else x₀ i
  apply le_iSup_of_le z
  have hval : G (fun i => Torus.quotientProj (y i) 0) = G (fun i => Torus.quotientProj (z i) 0) := by
    apply hG
    intro i hi
    simp [z, hi]
  rw [hval]
  apply mul_le_mul' le_rfl
  apply Finset.prod_le_prod
  intro i _
  change torusBandwidthPeetreWeight (b i) a (x₀ i) (y i) ≤
    torusBandwidthPeetreWeight (max 1 (b i)) a (x₀ i) (z i)
  by_cases hi : 1 ≤ b i
  · rw [max_eq_right hi, show z i = y i from ite_eq_left hi]
  · have he : z i = x₀ i := ite_eq_right hi
    rw [he, max_eq_left (le_of_not_ge hi)]
    change torusBandwidthPeetreWeight (b i) a (x₀ i) (y i) ≤ torusBandwidthPeetreWeight 1 a (x₀ i) (x₀ i)
    rw [show torusBandwidthPeetreWeight 1 a (x₀ i) (x₀ i) = 1 by
      simp only [torusBandwidthPeetreWeight, sub_self, eNorm_zero, mul_zero, add_zero, ENNReal.one_rpow]
      norm_num]
    exact torusBandwidthPeetreWeight_le_one (b i) ha _ _

/-- Rectangular polynomial frequencies in a coordinate of bandwidth below
one are zero. Hence the real-bandwidth Peetre supremum is unchanged by
enlarging those bandwidths to one. -/
theorem torusPolynomialPeetreAtBandwidth_max_one_eq {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (b : Fin (d + 1) → ℝ) (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i) (x : X d) :
    torusProductPeetreAtBandwidth (fun i => max 1 (b i)) a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x =
      torusProductPeetreAtBandwidth b a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x := by
  apply torusProductPeetreAtBandwidth_max_one_eq ha
  intro t u htu
  congr 1
  unfold torusFinitePolynomial
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : 1 ≤ b i
  · rw [htu i hi]
  · have hlt : |(n i : ℝ)| < 1 := (hS n hn i).trans_lt (lt_of_not_ge hi)
    have hcast : |(n i : ℝ)| = ((n i).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hcast] at hlt
    have hnat : (n i).natAbs < 1 := by exact_mod_cast hlt
    have hn₀ : n i = 0 := Int.natAbs_eq_zero.mp (by omega)
    simp [hn₀]

end SparseGridCertificate
