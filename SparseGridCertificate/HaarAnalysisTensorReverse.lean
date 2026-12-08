import SparseGridCertificate.HaarAnalysisAxisCompatibility
import SparseGridCertificate.HaarAnalysisTensorAdjoint
import SparseGridCertificate.HaarAnalysisTensorReconstruct

open MeasureTheory Filter
open scoped ENNReal TorusHaar InnerProductSpace Topology
namespace SparseGridCertificate
noncomputable section

/-- The all-axis L2 Haar square is bounded at any exponent q, whenever the
input lies in Lq; if it does not, the extended-real statement remains valid. -/
theorem eLpNorm_torusTensorHaarSquare_common_le {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (m : ℕ) (hm : 0 < m) (hqm : q ≤ (2 * m : ℕ))
    (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => (∑' u : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection (by norm_num) (List.finRange (d + 1)) u g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q volume ≤
      (1 + (torusAxisVectorSquareConstant q m) ^ (d + 1)) * eLpNorm g q volume := by
  let μ := (volume : Measure (UnitAddTorus (Fin (d + 1))))
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  by_cases hg : MemLp (fun x => g x) q μ
  · let gq : Lp ℂ q μ := hg.toLp _
    have hfg : ⇑g =ᵐ[μ] ⇑gq := hg.coeFn_toLp.symm
    have hsquare : (fun x => (∑' u : Fin (d + 1) → ℕ,
        ‖torusTensorHaarProjection (p := 2) (by norm_num) (List.finRange (d + 1)) u g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[μ]
        fun x => (∑' u : Fin (d + 1) → ℕ,
          ‖torusTensorHaarProjection hq (List.finRange (d + 1)) u gq x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
      filter_upwards [ae_all_iff.2 fun u : Fin (d + 1) → ℕ =>
        torusTensorHaarProjection_ae_eq_of_ae_eq (by norm_num) hq (List.finRange (d + 1)) u hfg] with x hx
      simp only [hx]
    rw [eLpNorm_congr_ae hsquare]
    calc
      _ ≤ (torusAxisVectorSquareConstant q m) ^ (d + 1) * ‖gq‖ₑ :=
        eLpNorm_torusTensorHaarSquare_tsum_le hq1 hq m hm hqm gq
      _ = (torusAxisVectorSquareConstant q m) ^ (d + 1) * eLpNorm g q μ := by
        rw [Lp.eNorm_def, eLpNorm_congr_ae hfg]
      _ ≤ _ := by gcongr; exact le_add_left le_rfl
  · have htop : eLpNorm g q μ = ∞ :=
      top_unique (not_lt.mp ((memLp_iff_eLpNorm_of_ne_zero hq0).not.mp hg))
    rw [htop, ENNReal.mul_top]
    · exact le_top
    · simp

/-- Duality gives the reverse all-dimensional tensor Haar square estimate
for L2 classes at arbitrary conjugate exponents. -/
theorem eLpNorm_le_torusTensorHaarSquare_common {d : ℕ} {r q : ℝ≥0∞}
    [r.HolderConjugate q] [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (m : ℕ) (hm : 0 < m) (hqm : q ≤ (2 * m : ℕ))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm f r volume ≤ (1 + (torusAxisVectorSquareConstant q m) ^ (d + 1)) *
      eLpNorm (fun x => (∑' u : Fin (d + 1) → ℕ,
        ‖torusTensorHaarProjection (by norm_num) (List.finRange (d + 1)) u f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) r volume := by
  let B : (Fin (d + 1) → ℕ) →
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
    fun u => torusTensorHaarProjection (by norm_num) (List.finRange (d + 1)) u
  have hWL (i : Fin (d + 1) → ℕ) : ({i} : Finset (Fin (d + 1) → ℕ)).card ≤ 1 := by simp
  have hWL' (s : Finset (Fin (d + 1) → ℕ)) (k : Fin (d + 1) → ℕ) :
      (s.filter (fun i => k ∈ ({i} : Finset (Fin (d + 1) → ℕ)))).card ≤ 1 := by
    have hs : s.filter (fun i => k ∈ ({i} : Finset (Fin (d + 1) → ℕ))) ⊆ {k} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      exact hi.2.symm
    exact (Finset.card_le_card hs).trans (by simp)
  have hW (i : Fin (d + 1) → ℕ)
      (u v : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
      ⟪B i u, v⟫_ℂ = ∑ k ∈ ({i} : Finset (Fin (d + 1) → ℕ)), ⟪B i u, B k v⟫_ℂ := by
    simp only [Finset.sum_singleton, B]
    rw [inner_torusTensorHaarProjection_selfAdjoint]
    symm
    rw [inner_torusTensorHaarProjection_selfAdjoint]
    have he := torusTensorHaarProjection_idempotent (p := 2) (by norm_num) (List.finRange (d + 1)) i
    have H := congrArg (fun T => T v) he
    exact congrArg (fun z => ⟪u, z⟫_ℂ) H
  have hC (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
      eLpNorm (fun x => (∑' u : Fin (d + 1) → ℕ, ‖B u g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q volume ≤
        (1 + (torusAxisVectorSquareConstant q m) ^ (d + 1)) * eLpNorm g q volume :=
    eLpNorm_torusTensorHaarSquare_common_le hq1 hq m hm hqm g
  have ht := tendsto_sum_torusTensorHaarProjection (p := 2) (by norm_num) f
  have h := TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow (p := r) (q := q)
    B (fun i => {i}) (L := 1) hWL hWL' hW hC (f := f) (torusHaarLevelRectangle d) ht
  simpa only [Nat.cast_one, one_mul, B] using h

/-- The all-axis square seminorm is subadditive on a common L2/Lp representative. -/
theorem eLpNorm_torusTensorHaarSquare_split {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f g : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    {g₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))} (hg : g =ᵐ[volume] g₂) :
    eLpNorm (fun z => (∑' u : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection (p := 2) (by norm_num) (List.finRange (d + 1)) u g₂ z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
    eLpNorm (fun z => (∑' u : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume +
    eLpNorm (fun z => (∑' u : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (g - f) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  have hadd : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ u : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u g z‖ₑ ≤
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u f z‖ₑ +
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (g - f) z‖ₑ := by
    filter_upwards [ae_all_iff.2 fun u : Fin (d + 1) → ℕ =>
      Lp.coeFn_add (torusTensorHaarProjection hp (List.finRange (d + 1)) u f)
        (torusTensorHaarProjection hp (List.finRange (d + 1)) u (g - f))] with z hz u
    have hb : torusTensorHaarProjection hp (List.finRange (d + 1)) u g =
        torusTensorHaarProjection hp (List.finRange (d + 1)) u f +
          torusTensorHaarProjection hp (List.finRange (d + 1)) u (g - f) := by
      rw [← map_add]
      simp
    rw [hb, hz u]
    exact eNorm_add_le _ _
  have hg₂ := ae_all_iff.2 fun u : Fin (d + 1) → ℕ =>
    torusTensorHaarProjection_ae_eq_of_ae_eq hp (by norm_num) (List.finRange (d + 1)) u hg
  refine (eLpNorm_mono_eNorm_ae ((AEMeasurable.tsum fun u : Fin (d + 1) → ℕ =>
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable ?_).trans
      (eLpNorm_add_le Fact.out)
  filter_upwards [hadd, hg₂] with z hz hz₂
  simp only [Pi.add_apply, eNorm_eq_self]
  have key := ENNReal.Lp_add_le_tsum
    (fun u : Fin (d + 1) → ℕ => ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u f z‖ₑ)
    (fun u : Fin (d + 1) → ℕ => ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u (g - f) z‖ₑ) one_le_two
  simp only [ENNReal.rpow_two, one_div] at key
  refine le_trans ?_ key
  gcongr with u
  rw [← hz₂ u]
  exact hz u

/-- Reverse all-axis tensor Haar square inequality for every Lp input,
obtained from L2 duality and density. -/
theorem eLpNorm_le_torusTensorHaarSquare {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) (hq : q ≠ ∞)
    (mp mq : ℕ) (hmp : 0 < mp) (hmq : 0 < mq)
    (hpm : p ≤ (2 * mp : ℕ)) (hqm : q ≤ (2 * mq : ℕ))
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm f p volume ≤ (1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)) *
      eLpNorm (fun z => (∑' u : Fin (d + 1) → ℕ,
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  letI : Fact (1 ≤ q) := ⟨le_of_lt hq1⟩
  let μ := (volume : Measure (UnitAddTorus (Fin (d + 1))))
  let C : ℝ≥0∞ := 1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)
  let C' : ℝ≥0∞ := (torusAxisVectorSquareConstant p mp) ^ (d + 1)
  have hup (u : Lp ℂ p μ) :
      eLpNorm (fun z => (∑' i : Fin (d + 1) → ℕ,
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) i u z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤ C' * ‖u‖ₑ :=
    eLpNorm_torusTensorHaarSquare_tsum_le hp1 hp mp hmp hpm u
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let K : ℝ≥0∞ := C * C' + 1
  have hK : K ≠ ∞ := by
    simp [K, C, C', ENNReal.mul_eq_top, torusAxisVectorSquareConstant_ne_top _ hmp,
      torusAxisVectorSquareConstant_ne_top _ hmq]
  obtain ⟨g, hg₂, hfg⟩ := EMetric.mem_closure_iff.1 (Lp.dense_setOf_memLp hp 2 f)
    (ε / K) (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') hK)
  let g₂ : Lp ℂ 2 μ := hg₂.toLp g
  have hg : g =ᵐ[μ] g₂ := hg₂.coeFn_toLp.symm
  have hfg' : ‖f - g‖ₑ ≤ ε / K := ((eDist_eq_eNorm_sub f g).symm.trans_lt hfg).le
  have hgf : ‖g - f‖ₑ ≤ ε / K := by rwa [← eNorm_neg, neg_sub]
  have hS₁ := eLpNorm_torusTensorHaarSquare_split hp f g hg
  have hS₂ : eLpNorm (fun z => (∑' i : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) i (g - f) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤
      C' * (ε / K) := (hup (g - f)).trans (mul_le_mul_right hgf _)
  change eLpNorm f p μ ≤ C * eLpNorm (fun z => (∑' i : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) i f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ + ε
  rw [← Lp.eNorm_def]
  calc
    ‖f‖ₑ = ‖g + (f - g)‖ₑ := by rw [add_sub_cancel]
    _ ≤ eLpNorm g₂ p μ + ε / K := by
      refine (eNorm_add_le _ _).trans (add_le_add (le_of_eq ?_) hfg')
      rw [Lp.eNorm_def, eLpNorm_congr_ae hg]
    _ ≤ C * (eLpNorm (fun z => (∑' i : Fin (d + 1) → ℕ,
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) i f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ + C' * (ε / K)) + ε / K := by
      gcongr
      exact (eLpNorm_le_torusTensorHaarSquare_common hq1 hq mq hmq hqm g₂).trans
        (mul_le_mul_right (hS₁.trans (add_le_add le_rfl hS₂)) _)
    _ = C * eLpNorm (fun z => (∑' i : Fin (d + 1) → ℕ,
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) i f z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ + K * (ε / K) := by ring
    _ ≤ _ := by gcongr; exact ENNReal.mul_div_le

end
end SparseGridCertificate
