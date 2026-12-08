import SparseGridCertificate.WhitneyBlocks
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace SparseGridCertificate

private theorem sum_geometric_levels_le {d : ℕ} (s : Finset (Fin d → ℕ))
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    (∑ k ∈ s, q ^ (∑ i, k i)) ≤ ((1 - q)⁻¹) ^ d := by
  let bound := s.sup (fun k => Finset.univ.sup k)
  let box := Fintype.piFinset (fun _ : Fin d => Finset.range (bound + 1))
  have hs : s ⊆ box := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.le_sup (Finset.mem_univ i)).trans (Finset.le_sup hk)))
  have hsum : (∑ j ∈ Finset.range (bound + 1), q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hq₁]
    exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun j _ => pow_nonneg hq j)
  calc
    _ ≤ ∑ k ∈ box, q ^ (∑ i, k i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => pow_nonneg hq _)
    _ = ∑ k ∈ box, ∏ i, q ^ k i := by
      exact Finset.sum_congr rfl fun k _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ = (∑ j ∈ Finset.range (bound + 1), q ^ j) ^ d := by
      rw [show (∑ k ∈ box, ∏ i, q ^ k i) =
          ∏ _i : Fin d, ∑ j ∈ Finset.range (bound + 1), q ^ j from
        Finset.sum_prod_piFinset _ (fun _ : Fin d => (q ^ ·))]
      simp
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => pow_nonneg hq j) hsum _

/-- The uniform weight bound in Lemma 16 and its higher-dimensional
extension. It applies to every finite subset of the sampling levels paired
with a fixed Haar level on the near side of the partition. -/
theorem nearPair_weight_sum_le {d N : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (u : Fin d → ℕ) (s : Finset (Fin d → ℕ))
    (horder : ∀ v ∈ s, ∀ i, u i ≤ v i) (hnear : ∀ v ∈ s, ¬ IsFarPair N u v) :
    (∑ v ∈ s, (2 : ℝ) ^ (-2 * r * ((∑ i, v i) - N : ℕ))) ≤
      ((1 - (2 : ℝ) ^ (-(r / ((d : ℝ) * (d + 1)))))⁻¹) ^ d := by
  let diff (v : Fin d → ℕ) (i : Fin d) := v i - u i
  let factor : ℝ := r / ((d : ℝ) * (d + 1))
  let q : ℝ := (2 : ℝ) ^ (-factor)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdenom : (0 : ℝ) < (d : ℝ) * (d + 1) := by positivity
  have hf : 0 < factor := div_pos hr hdenom
  have hq : 0 ≤ q := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq₁ : q < 1 := by
    dsimp [q]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hf)
  have hinj : (s : Set (Fin d → ℕ)).InjOn diff := by
    intro v hv w hw he
    funext i
    have hvi := horder v hv i
    have hwi := horder w hw i
    have hei : v i - u i = w i - u i := congrFun he i
    omega
  calc
    _ ≤ ∑ v ∈ s, q ^ (∑ i, diff v i) := by
      apply Finset.sum_le_sum
      intro v hv
      let level := (∑ i, v i) - N
      have hgap := nearPair_gap_of_not_far hd (horder v hv) (hnear v hv)
      change (∑ i, diff v i) < 2 * d * (d + 1) * level at hgap
      have hgapR : ((∑ i, diff v i : ℕ) : ℝ) ≤
          2 * (d : ℝ) * (d + 1) * (level : ℝ) := by exact_mod_cast hgap.le
      have hs : ((∑ i, diff v i : ℕ) : ℝ) / ((d : ℝ) * (d + 1)) ≤ 2 * (level : ℝ) := by
        apply (div_le_iff₀ hdenom).mpr
        convert hgapR using 1 <;> ring
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      change -2 * r * (level : ℝ) ≤ -factor * ((∑ i, diff v i : ℕ) : ℝ)
      have hm : factor * ((∑ i, diff v i : ℕ) : ℝ) ≤ r * (2 * (level : ℝ)) := by
        calc
          _ = r * (((∑ i, diff v i : ℕ) : ℝ) / ((d : ℝ) * (d + 1))) := by
            dsimp [factor]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hs hr.le
      linarith
    _ = ∑ k ∈ s.image diff, q ^ (∑ i, k i) := by rw [Finset.sum_image hinj]
    _ ≤ _ := sum_geometric_levels_le _ hq hq₁

end SparseGridCertificate
