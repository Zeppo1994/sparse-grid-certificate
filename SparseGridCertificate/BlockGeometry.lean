import SparseGridCertificate.WhitneyTiles
import Mathlib.Data.Fintype.BigOperators

namespace SparseGridCertificate

/-- The upper endpoint of the sampling-level interval in the assigned tile. -/
def samplingLevelEnd (d m n : ℕ) : ℕ :=
  (n / tileLength d m n + 1) * tileLength d m n - 1

private theorem samplingLevelEnd_le (d m n : ℕ) :
    samplingLevelEnd d m n ≤ n + (tileLength d m n - 1) := by
  let G := tileLength d m n
  have hd := Nat.div_add_mod n G
  rw [Nat.mul_comm G] at hd
  change (n / G + 1) * G - 1 ≤ n + (G - 1)
  simp only [Nat.add_mul, Nat.one_mul]
  have hG : 0 < G := pow_pos (by decide) _
  omega

/-- The near-pair gap bound in Lemma 20(a). The inequality `hnear` is the
paper's strict pivot cutoff with the possibly negative cutoff moved to the
other side of the inequality. Any maximizing pivot suffices for this estimate. -/
theorem nearPair_gap {d N : ℕ} (u v : Fin d → ℕ) (pivot : Fin d)
    (huv : ∀ i, u i ≤ v i)
    (hpivot : ∀ i, tileLength d (u i) (v i) ≤ tileLength d (u pivot) (v pivot))
    (hnear : N < u pivot + ∑ i ∈ Finset.univ.erase pivot, samplingLevelEnd d (u i) (v i)) :
    (∑ i, (v i - u i)) < 2 * d * (d + 1) * ((∑ i, v i) - N) := by
  let D := tileLength d (u pivot) (v pivot)
  let rest : Finset (Fin d) := Finset.univ.erase pivot
  have hd : 0 < d := pivot.isLt.bot_lt
  have hrestCard : rest.card = d - 1 := by simp [rest]
  have hp := (whitney_tile_bounds d _ _ (huv pivot)).1
  change d * (D - 1) ≤ v pivot - u pivot at hp
  have hend :
      (∑ i ∈ rest, samplingLevelEnd d (u i) (v i)) ≤
        (∑ i ∈ rest, v i) + (d - 1) * (D - 1) := by
    calc
      _ ≤ ∑ i ∈ rest, (v i + (D - 1)) :=
        Finset.sum_le_sum (fun i _ => (samplingLevelEnd_le d (u i) (v i)).trans
          (Nat.add_le_add_left (Nat.sub_le_sub_right (hpivot i) 1) _))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, hrestCard, Nat.nsmul_eq_mul]
  have hsum : (∑ i ∈ rest, v i) + v pivot = ∑ i, v i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hmul : d * (D - 1) = (d - 1) * (D - 1) + (D - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hell : D ≤ (∑ i, v i) - N := by
    have hG : 0 < D := pow_pos (by decide) _
    change N < u pivot + ∑ i ∈ rest, samplingLevelEnd d (u i) (v i) at hnear
    rw [hmul] at hp
    have hu := huv pivot
    omega
  have hgap (i : Fin d) : v i - u i < 2 * (d + 1) * ((∑ i, v i) - N) :=
    ((whitney_tile_bounds d _ _ (huv i)).2.1).trans_le
      (Nat.mul_le_mul_left _ ((hpivot i).trans hell))
  calc
    _ < ∑ _i : Fin d, 2 * (d + 1) * ((∑ i, v i) - N) :=
      Finset.sum_lt_sum (fun i _ => (hgap i).le) ⟨pivot, Finset.mem_univ _, hgap pivot⟩
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]; ring

/-- The counting argument in Lemma 20(b). On a fixed sampling shell the
nonpivot coordinates determine the pivot coordinate, so their interval
lengths bound the number of levels in the shell. -/
theorem shell_card_le_product {d level : ℕ} (pivot : Fin d)
    (lo length : {i : Fin d // i ≠ pivot} → ℕ) (shell : Finset (Fin d → ℕ))
    (hsum : ∀ v ∈ shell, (∑ i, v i) = level)
    (htile : ∀ v ∈ shell, ∀ i : {i : Fin d // i ≠ pivot},
      lo i ≤ v i ∧ v i < lo i + length i) :
    shell.card ≤ ∏ i, length i := by
  let boxes := Fintype.piFinset
    (fun i : {i : Fin d // i ≠ pivot} => Finset.Ico (lo i) (lo i + length i))
  have hc : boxes.card = ∏ i, length i := by
    simp [boxes, Fintype.card_piFinset, Nat.card_Ico]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun v (i : {i : Fin d // i ≠ pivot}) => v i.val)
  · intro v hv
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_Ico.mpr (htile v hv i))
  · intro v hv w hw heq
    have hrest : (∑ i ∈ Finset.univ.erase pivot, v i) = ∑ i ∈ Finset.univ.erase pivot, w i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrFun heq ⟨i, (Finset.mem_erase.mp hi).1⟩
    have hvsum := (Finset.sum_erase_add Finset.univ v (Finset.mem_univ pivot)).trans (hsum v hv)
    have hwsum := (Finset.sum_erase_add Finset.univ w (Finset.mem_univ pivot)).trans (hsum w hw)
    funext i
    by_cases hi : i = pivot
    · subst i
      omega
    · exact congrFun heq ⟨i, hi⟩

end SparseGridCertificate
