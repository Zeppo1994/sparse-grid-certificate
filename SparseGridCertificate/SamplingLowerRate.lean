import SparseGridCertificate.SamplingLowerBoundGeneral

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private def guaranteedShellSize (d N : ℕ) : ℕ := (N / d + 1) ^ d * 2 ^ N

private theorem guaranteedShellSize_le (d N : ℕ) :
    guaranteedShellSize d N ≤ 2 ^ ((d + 1) * N) := by
  have h : N / d + 1 ≤ 2 ^ N := (Nat.succ_le_succ (Nat.div_le_self _ _)).trans Nat.lt_two_pow_self
  unfold guaranteedShellSize
  calc
    _ ≤ (2 ^ N) ^ d * 2 ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [← pow_succ, ← pow_mul, Nat.mul_comm]

/-- There is a shell with enough frequencies for the sampling kernel and
with an inverse bandwidth bounded below by the logarithmic sampling rate. -/
theorem exists_sampling_shell (d M : ℕ) (hM : 0 < M) :
    ∃ N : ℕ, 2 * M ≤ (fourierShell (d + 1) N).card ∧
      (Real.log M / ((d + 1 : ℝ) ^ 2 * Real.log 2)) ^ d / (4 * M) ≤ ((2 : ℝ) ^ N)⁻¹ := by
  let P (k : ℕ) := 2 * M ≤ guaranteedShellSize d k
  have hex : ∃ k, P k := by
    refine ⟨2 * M, (Nat.lt_two_pow_self (n := 2 * M)).le.trans ?_⟩
    unfold guaranteedShellSize
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
  let N := Nat.find hex
  have hN : P N := Nat.find_spec hex
  have hNpos : 0 < N := by
    by_contra! h
    have he : N = 0 := by omega
    simp [he, P, guaranteedShellSize] at hN
    omega
  have hpre : guaranteedShellSize d (N - 1) < 2 * M :=
    Nat.lt_of_not_ge (Nat.find_min hex (by omega : N - 1 < N))
  refine ⟨N, hN.trans (fourierShell_card_ge_box d N), ?_⟩
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hb : (M : ℝ) ≤ (2 : ℝ) ^ ((d + 1) * N) := by
    exact_mod_cast (show M ≤ 2 * M by omega).trans (hN.trans (guaranteedShellSize_le d N))
  have hlog := Real.log_le_log hMreal hb
  rw [Real.log_pow] at hlog
  push_cast at hlog
  let a := Real.log M / ((d + 1 : ℝ) ^ 2 * Real.log 2)
  let k := (N - 1) / d + 1
  have hk : a ^ d ≤ (k : ℝ) ^ d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hd]
    · have hNd : N ≤ (d + 1) * k := by
        have he := Nat.mod_add_div (N - 1) d
        have hr := Nat.mod_lt (N - 1) hd
        have ht : N ≤ d * k := by
          unfold k
          rw [Nat.mul_add, Nat.mul_one]
          omega
        exact ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have hr : (N : ℝ) ≤ (d + 1) * k := by exact_mod_cast hNd
      have hd' : (0 : ℝ) ≤ (d + 1 : ℝ) * Real.log 2 := by positivity
      apply pow_le_pow_left₀ (div_nonneg hlogM (by positivity)) _
      apply (div_le_iff₀ (by positivity)).mpr
      refine hlog.trans ?_
      calc
        _ = ((d + 1 : ℝ) * Real.log 2) * N := by ring
        _ ≤ ((d + 1 : ℝ) * Real.log 2) * ((d + 1) * k) := mul_le_mul_of_nonneg_left hr hd'
        _ = _ := by ring
  have hsmall : (k : ℝ) ^ d * (2 : ℝ) ^ (N - 1) < 2 * M := by
    exact_mod_cast hpre
  have hNadd : N = N - 1 + 1 := by omega
  have hpow : (2 : ℝ) ^ N = 2 ^ (N - 1) * 2 := by
    conv_lhs => rw [hNadd, pow_succ]
  change a ^ d / (4 * M) ≤ _
  rw [div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
  rw [hpow, ← mul_assoc]
  linarith

/-- The order `(log M)^(d*r) / M^r` lower bound on the error of each
linear reconstruction from at most `M` point samples, in dimension `d+1`. -/
theorem linear_sampling_error_lower_rate {d : ℕ} (p r : ℝ) (hp : 1 ≤ p) (hr : 0 ≤ r)
    (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ)) (M : ℕ) (hM : 0 < M)
    (nodes : Finset (UnitAddTorus (Fin (d + 1)))) (hnodes : nodes.card ≤ M)
    (A : C(UnitAddTorus (Fin (d + 1)), ℂ) →ₗ[ℂ] (UnitAddTorus (Fin (d + 1)) → ℂ))
    (huses : ∀ f g : C(UnitAddTorus (Fin (d + 1)), ℂ), (∀ x ∈ nodes, f x = g x) → A f = A g) :
    ∃ f : C(UnitAddTorus (Fin (d + 1)), ℂ), mixedSobolevNorm p r f = 1 ∧
      ENNReal.ofReal ((12 * Real.sqrt m)⁻¹) *
        ENNReal.ofReal (((Real.log M / ((d + 1 : ℝ) ^ 2 * Real.log 2)) ^ d / (4 * M)) ^ r) <
      eLpNorm ((f : UnitAddTorus (Fin (d + 1)) → ℂ) - A f) (ENNReal.ofReal p) volume := by
  obtain ⟨N, hcard, hdecay⟩ := exists_sampling_shell d M hM
  obtain ⟨f, hf, he⟩ := linear_sampling_error_lower (N := N) p r hp m hm hpm nodes
    (by omega) ((Nat.mul_le_mul_left 2 hnodes).trans hcard) A huses
  refine ⟨f, hf, lt_of_le_of_lt ?_ he⟩
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  have hnonneg : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hh := Real.rpow_le_rpow (by positivity) hdecay hr
  convert hh using 1
  rw [← Real.rpow_neg_one, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  ring_nf

end SparseGridCertificate
