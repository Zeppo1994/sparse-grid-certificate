import SparseGridCertificate.HaarAnalysisZeroAllDimensions
import SparseGridCertificate.TrigSquareTails

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar Classical Topology

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- Sharp Fourier blocks with disjoint prescribed supports and finite square
seminorm define an Lp function with precisely the given block coefficients. -/
theorem exists_Lp_of_sharpFourierBlocks {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (B : (Fin (d + 1) → ℕ) → H d (ENNReal.ofReal p))
    (hB : ∀ k n, n ∉ frequencyBox k → mFourierCoeff (B k) n = 0)
    (hfinite : eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖B k x‖ₑ)) (ENNReal.ofReal p) volume < ∞) :
    ∃ g : H d (ENNReal.ofReal p), ∀ k n, n ∈ frequencyBox k →
      mFourierCoeff g n = mFourierCoeff (B k) n := by
  let P := ENNReal.ofReal p
  let K := Fin (d + 1) → ℕ
  let U (k : K) := fourierBlock k (B k)
  let A (s : Finset K) := ∑ k ∈ s, B k
  let J (N : ℕ) := tensorSparseLevels (d + 1) N
  let G (N : ℕ) := A (J N)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hU (k : K) : B k =ᵐ[volume] U k := by
    have h : fourierBlockLp P k (B k) = B k := by
      apply Torus.eq_of_mFourierCoeff_eq
      intro n
      by_cases hn : n ∈ frequencyBox k
      · simp only [mFourierCoeff_fourierBlockLp, ite_eq_left hn]
      · simp only [mFourierCoeff_fourierBlockLp, ite_eq_right hn, hB k n hn]
    rw [← h]
    exact fourierBlockLp_ae P k (B k)
  have hUnorm : trigSquareNorm p 0 U < ∞ := by
    rw [trigSquareNorm_eq_vectorLp p 0 hp0 U (fun k => (continuous_fourierBlock k (B k)).measurable)]
    have he (k : K) : Rd.mixedWeight 0 k = 1 := by simp [trig_mixedWeight_eq_ofReal]
    simp only [he, one_mul]
    have hEq : (fun x => ENNReal.lqNorm 2 (fun k => ‖U k x‖ₑ)) =ᵐ[volume]
        fun x => ENNReal.lqNorm 2 (fun k => ‖B k x‖ₑ) := by
      filter_upwards [ae_all_iff.2 hU] with x hx
      simp only [hx]
      rfl
    rw [eLpNorm_congr_ae hEq]
    exact hfinite
  have hcoeff (s : Finset K) (k : K) (n : Fin (d + 1) → ℤ) (hn : n ∈ frequencyBox k) :
      mFourierCoeff (A s) n = if k ∈ s then mFourierCoeff (B k) n else 0 := by
    let L := Torus.coeffCLM P n
    change L (A s) = _
    rw [show A s = ∑ k ∈ s, B k from rfl, map_sum]
    have hz (j : K) (hjk : j ≠ k) : L (B j) = 0 :=
      hB j n (fun hj => (Finset.disjoint_left.mp (frequencyBox_disjoint hjk)) hj hn)
    by_cases hk : k ∈ s
    · rw [ite_eq_left hk, Finset.sum_eq_single_of_mem k hk (fun j _ hj => hz j hj)]
      rfl
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero (fun j hj => hz j (fun h => hk (h ▸ hj)))
  have hblock (s : Finset K) (k : K) : fourierBlock k (A s) = if k ∈ s then U k else 0 := by
    by_cases hk : k ∈ s
    · rw [ite_eq_left hk]
      funext x
      unfold fourierBlock U
      exact Finset.sum_congr rfl fun n hn => by rw [hcoeff s k n hn, ite_eq_left hk]
    · rw [ite_eq_right hk]
      funext x
      unfold fourierBlock
      exact Finset.sum_eq_zero fun n hn => by rw [hcoeff s k n hn, ite_eq_right hk, zero_mul]
  have htrunc (s : Finset K) (N : ℕ) (hs : ∀ k ∈ s, N ≤ ∑ i, k i) :
      mixedSobolevNorm p 0 (A s) ≤ trigTailSquareNorm p 0 N U := by
    rw [← trigSquareNorm_fourierBlock]
    simp_rw [hblock]
    unfold trigSquareNorm trigTailSquareNorm
    apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp0.le)
    apply lintegral_mono
    intro x
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply tsum_le_tsum
    intro k
    by_cases hk : k ∈ s
    · simp [hk, hs k hk]
    · simp [hk]
  obtain ⟨_, C, _, hC, hEq⟩ := exists_mixedSobolevNorm_zero_equivalence (d := d) hp
  have htail := trigTailSquareNorm_tendsto_zero p 0 hp0 U (fun k => continuous_fourierBlock k (B k)) hUnorm
  have hscaled : Tendsto (fun N => C * trigTailSquareNorm p 0 N U) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul hC).tendsto 0).comp htail
  have hmono : Monotone J := fun _ _ hab k hk => (mem_tensorSparseLevels_iff_sum_le k).2
    (((mem_tensorSparseLevels_iff_sum_le k).1 hk).trans hab)
  have hd (m n : ℕ) (hmn : m ≤ n) : edist (G n) (G m) ≤ C * trigTailSquareNorm p 0 m U := by
    have hsum : G n - G m = A (J n \ J m) :=
      sub_eq_of_eq_add (Finset.sum_sdiff (hmono hmn) (f := B)).symm
    rw [eDist_eq_eNorm_sub, hsum]
    refine ((hEq _).2.trans (mul_le_mul_right (htrunc _ m ?_) C))
    intro k hk
    exact (lt_of_not_ge (mt (mem_tensorSparseLevels_iff_sum_le k).2 (Finset.mem_sdiff.mp hk).2)).le
  have hc : CauchySeq G := by
    apply EMetric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hscaled.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with h | h
    · rw [edist_comm]
      exact (hd m n h).trans_lt (hN m hm)
    · exact (hd n m h).trans_lt (hN n hn)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, fun k n hn => ?_⟩
  let L := Torus.coeffCLM P n
  have ht := L.continuous.tendsto g |>.comp hg
  have hconst : (fun N => L (G N)) =ᶠ[atTop] fun _ => mFourierCoeff (B k) n := by
    refine eventually_atTop.2 ⟨∑ i, k i, fun N hN => ?_⟩
    exact (hcoeff (J N) k n hn).trans (ite_eq_left ((mem_tensorSparseLevels_iff_sum_le k).2 hN))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hconst.symm)

end SparseGridCertificate
