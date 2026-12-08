import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace SparseGridCertificate

/-- The selected exponent of a Whitney tile for separation parameter `d + 1`.
The cutoff `n` suffices because every higher power of two exceeds `n`. -/
def whitneyScale (d m n : ℕ) : ℕ :=
  Nat.findGreatest (fun j => m / 2 ^ j + (d + 1) ≤ n / 2 ^ j) n

def tileLength (d m n : ℕ) : ℕ := 2 ^ whitneyScale d m n

theorem index_le_two_pow (j : ℕ) : j ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
    rw [pow_succ]
    omega

private theorem separation_of_nonunit {d m n : ℕ} (h : tileLength d m n ≠ 1) :
    m / tileLength d m n + (d + 1) ≤ n / tileLength d m n := by
  have hn : whitneyScale d m n ≠ 0 := by
    intro hz
    exact h (by simp [tileLength, hz])
  exact Nat.findGreatest_of_ne_zero
    (P := fun j => m / 2 ^ j + (d + 1) ≤ n / 2 ^ j) rfl hn

private theorem coarser_separation_fails (d m n : ℕ) :
    n / (tileLength d m n * 2) < m / (tileLength d m n * 2) + (d + 1) := by
  let j := whitneyScale d m n
  have h : ¬ m / 2 ^ (j + 1) + (d + 1) ≤ n / 2 ^ (j + 1) := by
    by_cases hj : j + 1 ≤ n
    · exact Nat.findGreatest_is_greatest
        (P := fun k => m / 2 ^ k + (d + 1) ≤ n / 2 ^ k) (Nat.lt_succ_self j) hj
    · have hp : n < (2 : ℕ) ^ (j + 1) :=
        lt_of_lt_of_le (Nat.lt_of_not_ge hj) (index_le_two_pow (j + 1))
      rw [Nat.div_eq_of_lt hp]
      exact Nat.not_succ_le_zero _
  simpa only [pow_succ, not_le, j, tileLength] using h

/-- Both level indices are expressed as a multiple of the tile length plus a
remainder. The coarser-scale failure bounds the difference of the quotients. -/
theorem whitney_index_gap (d m n : ℕ) :
    n / tileLength d m n ≤ m / tileLength d m n + (2 * d + 1) := by
  let G := tileLength d m n
  let a := m / G
  let b := n / G
  have hc : b / 2 < a / 2 + (d + 1) := by
    simpa only [a, b, Nat.div_div_eq_div_mul] using coarser_separation_fails d m n
  change b ≤ a + (2 * d + 1)
  omega

/-- Lemma 18(b), including the dyadic interval endpoint inequality. -/
theorem whitney_tile_bounds (d m n : ℕ) (hmn : m ≤ n) :
    d * (tileLength d m n - 1) ≤ n - m ∧
    n - m < 2 * (d + 1) * tileLength d m n ∧
    (m / tileLength d m n + 1) * tileLength d m n - 1 ≤
      (n / tileLength d m n) * tileLength d m n := by
  let G := tileLength d m n
  let a := m / G
  let b := n / G
  change d * (G - 1) ≤ n - m ∧ n - m < 2 * (d + 1) * G ∧
    (a + 1) * G - 1 ≤ b * G
  have hG : 0 < G := pow_pos (by decide) _
  have hm := Nat.div_add_mod m G
  have hn := Nat.div_add_mod n G
  rw [Nat.mul_comm G] at hm hn
  change a * G + m % G = m at hm
  change b * G + n % G = n at hn
  have hmrem := Nat.mod_lt m hG
  have hnrem := Nat.mod_lt n hG
  have hindex : b ≤ a + (2 * d + 1) := whitney_index_gap d m n
  have hupper : (b + 1) * G ≤ (a + 2 * (d + 1)) * G :=
    Nat.mul_le_mul_right G (by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hupper
  have hgap : n - m < 2 * (d + 1) * G := by omega
  by_cases hu : G = 1
  · have ha : a = m := by simp [a, hu]
    have hb : b = n := by simp [b, hu]
    simpa [hu, ha, hb, hmn] using hgap
  · have hsep : a + (d + 1) ≤ b := separation_of_nonunit hu
    have hlower := Nat.mul_le_mul_right G hsep
    have hweighted := Nat.mul_le_mul_left d (Nat.sub_le G 1)
    have hend : (a + 1) * G ≤ b * G := Nat.mul_le_mul_right G (by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hlower
    exact ⟨by omega, hgap, le_trans (Nat.sub_le _ _) hend⟩

/-- Lemma 9(b), the two-dimensional Whitney tile bounds. -/
theorem whitney_tile_bounds_two (m n : ℕ) (hmn : m ≤ n) :
    2 * (tileLength 2 m n - 1) ≤ n - m ∧
    n - m ≤ 6 * tileLength 2 m n - 1 ∧
    (m / tileLength 2 m n + 1) * tileLength 2 m n - 1 ≤
      (n / tileLength 2 m n) * tileLength 2 m n := by
  obtain ⟨hl, hh, he⟩ := whitney_tile_bounds 2 m n hmn
  exact ⟨hl, by omega, he⟩

private theorem quotient_eq_at_coarser_scale {j k x y : ℕ} (hjk : j ≤ k)
    (hxy : x / 2 ^ j = y / 2 ^ j) : x / 2 ^ k = y / 2 ^ k := by
  have hk : j + (k - j) = k := by omega
  calc
    x / 2 ^ k = (x / 2 ^ j) / 2 ^ (k - j) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, hk]
    _ = (y / 2 ^ j) / 2 ^ (k - j) := by rw [hxy]
    _ = y / 2 ^ k := by rw [Nat.div_div_eq_div_mul, ← pow_add, hk]

/-- Every pair with the tile's quotient indices selects the same scale. -/
theorem whitneyScale_eq_of_indices {d m n x y : ℕ}
    (hx : x / tileLength d m n = m / tileLength d m n)
    (hy : y / tileLength d m n = n / tileLength d m n) :
    whitneyScale d x y = whitneyScale d m n := by
  let j := whitneyScale d m n
  change x / 2 ^ j = m / 2 ^ j at hx
  change y / 2 ^ j = n / 2 ^ j at hy
  by_cases hj : j = 0
  · have hx' : x = m := by simpa [hj] using hx
    have hy' : y = n := by simpa [hj] using hy
    simp [hx', hy']
  · have hsep : m / 2 ^ j + (d + 1) ≤ n / 2 ^ j :=
      Nat.findGreatest_of_ne_zero
        (P := fun k => m / 2 ^ k + (d + 1) ≤ n / 2 ^ k) rfl hj
    have hsep' : x / 2 ^ j + (d + 1) ≤ y / 2 ^ j := by
      rwa [hx, hy]
    have hjy : (2 : ℕ) ^ j ≤ y := by
      by_contra!
      rw [Nat.div_eq_of_lt this] at hsep'
      exact Nat.not_succ_le_zero _ hsep'
    refine (Nat.findGreatest_eq_iff (P := fun k => x / 2 ^ k + (d + 1) ≤ y / 2 ^ k)).2
      ⟨le_trans (index_le_two_pow j) hjy, fun _ => hsep', ?_⟩
    intro k hjk _ hk
    have hk' : m / 2 ^ k + (d + 1) ≤ n / 2 ^ k := by
      simpa only [quotient_eq_at_coarser_scale hjk.le hx,
        quotient_eq_at_coarser_scale hjk.le hy] using hk
    have hkn : k ≤ n := by
      by_contra!
      have hnp : n < (2 : ℕ) ^ k := lt_of_lt_of_le this (index_le_two_pow k)
      rw [Nat.div_eq_of_lt hnp] at hk'
      exact Nat.not_succ_le_zero _ hk'
    exact Nat.findGreatest_is_greatest
      (P := fun k => m / 2 ^ k + (d + 1) ≤ n / 2 ^ k) hjk hkn hk'

/-- The scale and two quotient indices specifying the dyadic intervals of a tile. -/
structure WhitneyTile where
  scale : ℕ
  leftIndex : ℕ
  rightIndex : ℕ
  deriving DecidableEq

def WhitneyTile.Contains (tile : WhitneyTile) (m n : ℕ) : Prop :=
  m / 2 ^ tile.scale = tile.leftIndex ∧ n / 2 ^ tile.scale = tile.rightIndex

def tileOf (d m n : ℕ) : WhitneyTile :=
  ⟨whitneyScale d m n, m / tileLength d m n, n / tileLength d m n⟩

/-- Lemmas 9(a) and 17(a), expressed as unique membership in the tiles assigned
to ordered pairs. -/
theorem whitney_tile_partition (d m n : ℕ) (hmn : m ≤ n) :
    ∃! tile : WhitneyTile,
      (∃ x y : ℕ, x ≤ y ∧ tile = tileOf d x y) ∧ tile.Contains m n := by
  refine ⟨tileOf d m n, ⟨⟨m, n, hmn, rfl⟩, rfl, rfl⟩, ?_⟩
  rintro tile ⟨⟨x, y, _, rfl⟩, hx, hy⟩
  have hs := whitneyScale_eq_of_indices (d := d) hx hy
  change tileOf d x y = tileOf d m n
  simp only [tileOf, tileLength] at *
  rw [hs, hx, hy]

/-- Each tile assigned to an ordered pair contains only ordered pairs. -/
theorem ordered_of_tile_contains {d x y m n : ℕ} (hxy : x ≤ y)
    (h : (tileOf d x y).Contains m n) : m ≤ n := by
  let G := tileLength d x y
  obtain ⟨hm, hn⟩ := h
  change m / G = x / G at hm
  change n / G = y / G at hn
  by_cases hu : G = 1
  · have hm' : m = x := by simpa [hu] using hm
    have hn' : n = y := by simpa [hu] using hn
    simpa [hm', hn'] using hxy
  · have hG : 0 < G := pow_pos (by decide) _
    have hs : x / G + (d + 1) ≤ y / G := separation_of_nonunit hu
    have hq : m / G + 1 ≤ n / G := by omega
    have he := Nat.mul_le_mul_right G hq
    have hmd := Nat.div_add_mod m G
    have hnd := Nat.div_add_mod n G
    have hmr := Nat.mod_lt m hG
    rw [Nat.mul_comm G] at hmd hnd
    simp only [Nat.add_mul, Nat.one_mul] at he
    omega

/-- Lemma 18(c). At a fixed scale, either index has at most `2*d+2` partners. -/
theorem whitney_tile_partner_count (d j index : ℕ) :
    {b : ℕ | ∃ x y : ℕ, x ≤ y ∧ tileOf d x y = ⟨j, index, b⟩}.ncard ≤
        2 * d + 2 ∧
    {a : ℕ | ∃ x y : ℕ, x ≤ y ∧ tileOf d x y = ⟨j, a, index⟩}.ncard ≤
        2 * d + 2 := by
  have leftBounds {a b : ℕ} (h : ∃ x y : ℕ, x ≤ y ∧ tileOf d x y = ⟨j, a, b⟩) :
      a ≤ b ∧ b ≤ a + (2 * d + 1) := by
    obtain ⟨x, y, hxy, ht⟩ := h
    have ha := congrArg WhitneyTile.leftIndex ht
    have hb := congrArg WhitneyTile.rightIndex ht
    change x / tileLength d x y = a at ha
    change y / tileLength d x y = b at hb
    have hdiv : x / tileLength d x y ≤ y / tileLength d x y := Nat.div_le_div_right hxy
    exact ⟨by simpa only [ha, hb] using hdiv,
      by simpa only [ha, hb] using whitney_index_gap d x y⟩
  have hleft :
      {b : ℕ | ∃ x y : ℕ, x ≤ y ∧ tileOf d x y = ⟨j, index, b⟩} ⊆
        (Finset.Icc index (index + (2 * d + 1)) : Set ℕ) := by
    intro b hb
    exact Finset.mem_Icc.mpr (leftBounds hb)
  have hright :
      {a : ℕ | ∃ x y : ℕ, x ≤ y ∧ tileOf d x y = ⟨j, a, index⟩} ⊆
        (Finset.Icc (index - (2 * d + 1)) index : Set ℕ) := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := leftBounds ha
    exact Finset.mem_Icc.mpr ⟨by omega, h₁⟩
  have hl := Set.ncard_le_ncard hleft (Finset.Icc index (index + (2 * d + 1))).finite_toSet
  have hr := Set.ncard_le_ncard hright (Finset.Icc (index - (2 * d + 1)) index).finite_toSet
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hl hr
  constructor <;> omega

/-- Lemma 9(c), the six-partner bound. -/
theorem whitney_tile_partner_count_two (j index : ℕ) :
    {b : ℕ | ∃ x y : ℕ, x ≤ y ∧ tileOf 2 x y = ⟨j, index, b⟩}.ncard ≤ 6 ∧
    {a : ℕ | ∃ x y : ℕ, x ≤ y ∧ tileOf 2 x y = ⟨j, a, index⟩}.ncard ≤ 6 :=
  whitney_tile_partner_count 2 j index

end SparseGridCertificate
