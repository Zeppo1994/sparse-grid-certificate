import SparseGridCertificate.MixedSobolev
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

namespace SparseGridCertificate

private theorem frequencyBand_succ_eq (j : ℕ) :
    frequencyBand (j + 1) =
      Finset.Icc (1 - 2 ^ (j + 1) : ℤ) (-(2 ^ j : ℤ)) ∪
        Finset.Icc (2 ^ j : ℤ) (2 ^ (j + 1) - 1) := by
  ext n
  rw [mem_frequencyBand, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
  rw [pow_succ (2 : ℕ), Nat.mul_div_cancel _ (by decide : 0 < 2), pow_succ (2 : ℤ)]
  have heq : ((2 : ℕ) ^ j : ℤ) = (2 : ℤ) ^ j := by simp
  omega

/-- Each sharp one-coordinate band contributes exactly `2^j` frequencies. -/
theorem frequencyBand_card (j : ℕ) : (frequencyBand j).card = 2 ^ j := by
  cases j with
  | zero =>
    have hz : frequencyBand 0 = {0} := by
      ext n
      simp only [mem_frequencyBand, pow_zero, show (1 : ℕ) / 2 = 0 by decide, zero_le, true_and,
        Finset.mem_singleton]
      omega
    simp [hz]
  | succ j =>
    rw [frequencyBand_succ_eq]
    have hp : (0 : ℤ) < 2 ^ j := pow_pos (by decide) _
    have hd : Disjoint (Finset.Icc (1 - 2 ^ (j + 1) : ℤ) (-(2 ^ j : ℤ)))
        (Finset.Icc (2 ^ j : ℤ) (2 ^ (j + 1) - 1)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_Icc]
      intro n hn hm
      omega
    rw [Finset.card_union_of_disjoint hd, Int.card_Icc, Int.card_Icc, pow_succ (2 : ℤ),
      pow_succ (2 : ℕ)]
    have heq : ((2 : ℕ) ^ j : ℤ) = (2 : ℤ) ^ j := by simp
    omega

theorem frequencyBand_disjoint {j k : ℕ} (h : j ≠ k) :
    Disjoint (frequencyBand j) (frequencyBand k) := by
  have hlt : ∀ {i m : ℕ}, i < m → Disjoint (frequencyBand i) (frequencyBand m) := by
    intro i m him
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt him))
    rw [Finset.disjoint_left]
    intro n hni hnm
    have hu := (mem_frequencyBand i n).mp hni
    have hl := (mem_frequencyBand (m + 1) n).mp hnm
    rw [pow_succ (2 : ℕ), Nat.mul_div_cancel _ (by decide : 0 < 2)] at hl
    have hm : (2 : ℕ) ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ him)
    omega
  rcases lt_or_gt_of_ne h with h | h
  · exact hlt h
  · exact (hlt h).symm

theorem frequencyBox_disjoint {d : ℕ} {j k : Fin d → ℕ} (h : j ≠ k) :
    Disjoint (frequencyBox j) (frequencyBox k) := by
  rw [Finset.disjoint_left]
  intro n hj hk
  apply h
  funext i
  by_contra hji
  exact Finset.disjoint_left.mp (frequencyBand_disjoint hji)
    (Fintype.mem_piFinset.mp hj i) (Fintype.mem_piFinset.mp hk i)

theorem frequencyBox_card {d : ℕ} (k : Fin d → ℕ) :
    (frequencyBox k).card = 2 ^ (∑ i, k i) := by
  simp [frequencyBox, Fintype.card_piFinset, frequencyBand_card, Finset.prod_pow_eq_pow_sum]

/-- The sharp Fourier shell at a fixed total dyadic level. -/
def fourierShell (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.Nat.antidiagonalTuple d N).biUnion frequencyBox

theorem fourierShell_card (d N : ℕ) :
    (fourierShell d N).card = (Finset.Nat.antidiagonalTuple d N).card * 2 ^ N := by
  unfold fourierShell
  rw [Finset.card_biUnion (fun _ _ _ _ h => frequencyBox_disjoint h)]
  calc
    _ = ∑ _k ∈ Finset.Nat.antidiagonalTuple d N, 2 ^ N := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [frequencyBox_card, Finset.Nat.mem_antidiagonalTuple.mp hk]
    _ = _ := by simp

/-- The box of initial choices for the last `d` components embeds into
the shell in `d+1` dimensions by using the first component as the remainder. -/
theorem fourierShell_card_ge_box (d N : ℕ) :
    (N / d + 1) ^ d * 2 ^ N ≤ (fourierShell (d + 1) N).card := by
  let X := Fin d → Fin (N / d + 1)
  have he (v : X) : (∑ i, (v i).val) ≤ N := by
    calc
      _ ≤ ∑ _i : Fin d, N / d := Finset.sum_le_sum (fun i _ =>
        Nat.le_of_lt_succ (v i).isLt)
      _ = d * (N / d) := by simp
      _ ≤ N := Nat.mul_div_le N d
  let e (v : X) : Finset.Nat.antidiagonalTuple (d + 1) N :=
    ⟨Fin.cons (N - ∑ i, (v i).val) (fun i => (v i).val),
      Finset.Nat.mem_antidiagonalTuple.mpr (by rw [Fin.sum_cons, Nat.sub_add_cancel (he v)])⟩
  have hi : Function.Injective e := by
    intro v w h
    funext i
    exact Fin.ext (congrFun (congrArg Subtype.val h) i.succ)
  have hc := Fintype.card_le_of_injective e hi
  rw [fourierShell_card]
  apply Nat.mul_le_mul_right
  simpa [X] using hc

/-- The dyadic band containing an integer frequency. -/
def frequencyLevel (n : ℤ) : ℕ :=
  if n.natAbs = 0 then 0 else Nat.log 2 n.natAbs + 1

theorem mem_frequencyBand_frequencyLevel (n : ℤ) : n ∈ frequencyBand (frequencyLevel n) := by
  rw [mem_frequencyBand, frequencyLevel]
  split_ifs with h
  · simp [h]
  · have hl := Nat.pow_log_le_self 2 h
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n.natAbs
    rw [pow_succ (2 : ℕ), Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ⟨hl, hu⟩

theorem frequencyLevel_eq_of_mem_frequencyBand {n : ℤ} {j : ℕ} (h : n ∈ frequencyBand j) :
    frequencyLevel n = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (frequencyBand_disjoint hn) (mem_frequencyBand_frequencyLevel n) h

/-- All frequencies split uniquely into the sharp tensor bands. -/
def frequencyBoxEquiv (d : ℕ) : (Σ k : Fin d → ℕ, frequencyBox k) ≃ (Fin d → ℤ) where
  toFun n := n.2
  invFun n := ⟨fun i => frequencyLevel (n i), ⟨n,
    Fintype.mem_piFinset.mpr (fun i => mem_frequencyBand_frequencyLevel (n i))⟩⟩
  left_inv := by
    rintro ⟨k, n, hn⟩
    have he : (fun i => frequencyLevel (n i)) = k := by
      funext i
      exact frequencyLevel_eq_of_mem_frequencyBand (Fintype.mem_piFinset.mp hn i)
    cases he
    rfl
  right_inv _ := rfl

end SparseGridCertificate
