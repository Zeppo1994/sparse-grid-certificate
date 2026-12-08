import SparseGridCertificate.HaarAnalysisZeroL2Blocks
import SparseGridCertificate.FourierTensorSquare
import SparseGridCertificate.TrigZeroUpper
import SparseGridCertificate.HaarAnalysisTensorReverse

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar InnerProductSpace Topology
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

/-- Sharp Fourier blocks depend only on the common almost-everywhere input
representative, even when the Lp exponents differ. -/
theorem fourierBlockLp_ae_eq_of_ae_eq {d : ℕ} {p q : ℝ≥0∞}
    (k : Fin d → ℕ) (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))))
    (g : Lp ℂ q (volume : Measure (UnitAddTorus (Fin d)))) (hfg : f =ᵐ[volume] g) :
    fourierBlockLp p k f =ᵐ[volume] fourierBlockLp q k g := by
  have he : fourierBlock k f = fourierBlock k g := by
    funext x
    unfold fourierBlock
    apply Finset.sum_congr rfl
    intro n hn
    rw [Torus.mFourierCoeff_congr_ae hfg]
  have h := fourierBlockLp_ae p k f
  rw [he] at h
  exact h.trans (fourierBlockLp_ae q k g).symm

/-- The sharp L² block expansion converges along rectangular level sets. -/
theorem tendsto_sum_torusSharpBlockCLM {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    Tendsto (fun N => ∑ j ∈ torusHaarLevelRectangle d N, torusSharpBlockCLM j f) atTop (𝓝 f) := by
  have hs : Tendsto (torusHaarLevelRectangle d) atTop atTop := by
    refine tendsto_atTop.2 fun t => eventually_atTop.2 ⟨t.sup (fun u => Finset.univ.sup u), ?_⟩
    intro N hN u hu
    apply (mem_torusHaarLevelRectangle d N u).2
    intro i
    exact (Finset.le_sup (f := u) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun u => Finset.univ.sup u) hu).trans hN)
  exact (hasSum_torusSharpBlockCLM f).comp hs

/-- An upper sharp Fourier square bound at q extends to L² classes measured
in q, with a harmless added one in the constant. -/
theorem sharpFourierSquare_common_upper {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq : q ≠ ∞) (C : ℝ≥0∞)
    (hupper : ∀ g : Lp ℂ q (volume : Measure (UnitAddTorus (Fin (d + 1)))),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ => ‖fourierBlockLp q k g x‖ₑ)) q volume ≤ C * ‖g‖ₑ)
    (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => (∑' k : Fin (d + 1) → ℕ, ‖torusSharpBlockCLM k g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q volume ≤
      (1 + C) * eLpNorm g q volume := by
  let μ : Measure (UnitAddTorus (Fin (d + 1))) := volume
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  by_cases hg : MemLp (fun x => g x) q μ
  · let gq : Lp ℂ q μ := hg.toLp _
    have hfg : ⇑g =ᵐ[μ] ⇑gq := hg.coeFn_toLp.symm
    have hsquare : (fun x => (∑' k : Fin (d + 1) → ℕ, ‖torusSharpBlockCLM k g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[μ]
        fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ => ‖fourierBlockLp q k gq x‖ₑ) := by
      filter_upwards [ae_all_iff.2 (fun k : Fin (d + 1) → ℕ =>
        (torusSharpBlockCLM_ae_eq_fourierBlock k g).trans
          ((fourierBlockLp_ae 2 k g).symm.trans (fourierBlockLp_ae_eq_of_ae_eq k g gq hfg)))] with x hx
      rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div, hx]
    rw [eLpNorm_congr_ae hsquare]
    calc
      _ ≤ C * ‖gq‖ₑ := hupper gq
      _ = C * eLpNorm g q μ := by rw [Lp.eNorm_def, eLpNorm_congr_ae hfg]
      _ ≤ _ := by gcongr; exact le_add_left le_rfl
  · have htop : eLpNorm g q μ = ∞ :=
      top_unique (not_lt.mp ((memLp_iff_eLpNorm_of_ne_zero hq0).not.mp hg))
    rw [htop, ENNReal.mul_top]
    · exact le_top
    · simp

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 600000

/-- Duality gives the reverse sharp Fourier square bound on common L²
representatives, using the sharp square upper bound at the conjugate exponent. -/
theorem eLpNorm_le_sharpFourierSquare_common {d : ℕ} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (C : ℝ≥0∞)
    (hupper : ∀ g : Lp ℂ q (volume : Measure (UnitAddTorus (Fin (d + 1)))),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ => ‖fourierBlockLp q k g x‖ₑ)) q volume ≤ C * ‖g‖ₑ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm f p volume ≤ (1 + C) *
      eLpNorm (fun x => (∑' k : Fin (d + 1) → ℕ, ‖torusSharpBlockCLM k f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  let B : (Fin (d + 1) → ℕ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1)))) := torusSharpBlockCLM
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
    rw [inner_torusSharpBlockCLM_selfAdjoint]
    symm
    rw [inner_torusSharpBlockCLM_selfAdjoint, torusSharpBlockCLM_idempotent]
  have hC (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
      eLpNorm (fun x => (∑' k : Fin (d + 1) → ℕ, ‖B k g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q volume ≤
        (1 + C) * eLpNorm g q volume := sharpFourierSquare_common_upper hq1 hq C hupper g
  have ht := tendsto_sum_torusSharpBlockCLM f
  have h := TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow (p := p) (q := q)
    B (fun i => {i}) (L := 1) hWL hWL' hW hC (f := f) (torusHaarLevelRectangle d) ht
  simpa only [Nat.cast_one, one_mul, B] using h

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus Filter
open scoped ENNReal TorusHaar InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 600000

/-- The sharp Fourier square seminorm is subadditive on a common L²/Lp
representative. -/
theorem eLpNorm_sharpFourierSquare_split {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)]
    (f g : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    {g₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))} (hg : g =ᵐ[volume] g₂) :
    eLpNorm (fun z => ENNReal.lqNorm 2 (fun u : Fin (d + 1) → ℕ => ‖torusSharpBlockCLM u g₂ z‖ₑ)) p volume ≤
    eLpNorm (fun z => ENNReal.lqNorm 2 (fun u : Fin (d + 1) → ℕ => ‖fourierBlockLp p u f z‖ₑ)) p volume +
    eLpNorm (fun z => ENNReal.lqNorm 2 (fun u : Fin (d + 1) → ℕ => ‖fourierBlockLp p u (g - f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) z‖ₑ)) p volume := by
  have hadd : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ u : Fin (d + 1) → ℕ,
      ‖fourierBlockLp p u g z‖ₑ ≤ ‖fourierBlockLp p u f z‖ₑ + ‖fourierBlockLp p u (g - f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) z‖ₑ := by
    filter_upwards [ae_all_iff.2 (fun u : Fin (d + 1) → ℕ =>
      Lp.coeFn_add (fourierBlockLp p u f) (fourierBlockLp p u (g - f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))))] with z hz u
    have hb : fourierBlockLp p u g = fourierBlockLp p u f + fourierBlockLp p u (g - f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) := by
      simp only [← fourierBlockCLM_apply]
      rw [← map_add]
      congr 1
      abel
    rw [hb, hz u, Pi.add_apply]
    exact eNorm_add_le _ _
  have he : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ u : Fin (d + 1) → ℕ,
      torusSharpBlockCLM u g₂ z = fourierBlockLp p u g z := by
    apply ae_all_iff.2
    intro u
    exact (torusSharpBlockCLM_ae_eq_fourierBlock u g₂).trans
      ((fourierBlockLp_ae 2 u g₂).symm.trans (fourierBlockLp_ae_eq_of_ae_eq u g₂ g hg.symm))
  have hm := aemeasurable_lqNorm_comp (fun u : Fin (d + 1) → ℕ =>
    (Lp.aestronglyMeasurable (torusSharpBlockCLM u g₂)).eNorm) 2
  refine (eLpNorm_mono_eNorm_ae (p := p) (g := fun z =>
    ENNReal.lqNorm 2 (fun u : Fin (d + 1) → ℕ => ‖fourierBlockLp p u f z‖ₑ) +
    ENNReal.lqNorm 2 (fun u : Fin (d + 1) → ℕ => ‖fourierBlockLp p u (g - f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) z‖ₑ))
    hm.aestronglyMeasurable ?_).trans (eLpNorm_add_le Fact.out)
  filter_upwards [hadd, he] with z hz he
  simp only [eNorm_eq_self]
  refine (ENNReal.lqNorm_mono (q := 2) (b := fun u : Fin (d + 1) → ℕ =>
    ‖fourierBlockLp p u f z‖ₑ + ‖fourierBlockLp p u (g - f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) z‖ₑ) (fun u => ?_)).trans ?_
  · rw [he u]
    exact hz u
  · exact ENNReal.lqNorm_add_le (q := 2) (by norm_num)
      (fun u : Fin (d + 1) → ℕ => ‖fourierBlockLp p u f z‖ₑ)
      (fun u : Fin (d + 1) → ℕ => ‖fourierBlockLp p u (g - f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) z‖ₑ)

/-- The full tensor sharp Fourier square controls the Lp norm, obtained by
orthogonal L² duality followed by Lp density. -/
theorem eLpNorm_le_sharpFourierSquare {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) (hq : q ≠ ∞)
    (Cp Cq : ℝ≥0∞) (hCp : Cp ≠ ∞) (hCq : Cq ≠ ∞)
    (hpUpper : ∀ f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ => ‖fourierBlockLp p k f x‖ₑ)) p volume ≤ Cp * ‖f‖ₑ)
    (hqUpper : ∀ f : Lp ℂ q (volume : Measure (UnitAddTorus (Fin (d + 1)))),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ => ‖fourierBlockLp q k f x‖ₑ)) q volume ≤ Cq * ‖f‖ₑ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm f p volume ≤ (1 + Cq) *
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ => ‖fourierBlockLp p k f x‖ₑ)) p volume := by
  letI : Fact (1 ≤ q) := ⟨le_of_lt hq1⟩
  let μ : Measure (UnitAddTorus (Fin (d + 1))) := volume
  let C := 1 + Cq
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let K : ℝ≥0∞ := C * Cp + 1
  have hK : K ≠ ∞ := by simp [K, C, ENNReal.mul_eq_top, hCp, hCq]
  obtain ⟨g, hg₂, hfg⟩ := EMetric.mem_closure_iff.1 (Lp.dense_setOf_memLp hp 2 f)
    (ε / K) (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') hK)
  let g₂ : Lp ℂ 2 μ := hg₂.toLp g
  have hg : g =ᵐ[μ] g₂ := hg₂.coeFn_toLp.symm
  have hfg' : ‖f - g‖ₑ ≤ ε / K := ((eDist_eq_eNorm_sub f g).symm.trans_lt hfg).le
  have hgf : ‖g - f‖ₑ ≤ ε / K := by rwa [← eNorm_neg, neg_sub]
  have hS₁ := eLpNorm_sharpFourierSquare_split f g hg
  have hS₂ : eLpNorm (fun z => ENNReal.lqNorm 2 (fun i : Fin (d + 1) → ℕ =>
      ‖fourierBlockLp p i (g - f : Lp ℂ p μ) z‖ₑ)) p μ ≤ Cp * (ε / K) :=
    (hpUpper (g - f)).trans (mul_le_mul_right hgf _)
  have hcommon := eLpNorm_le_sharpFourierSquare_common (p := p) hq1 hq Cq hqUpper g₂
  have he (z : UnitAddTorus (Fin (d + 1))) : ENNReal.lqNorm 2 (fun i : Fin (d + 1) → ℕ =>
      ‖torusSharpBlockCLM i g₂ z‖ₑ) = (∑' i : Fin (d + 1) → ℕ, ‖torusSharpBlockCLM i g₂ z‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
    simp [one_div]
  rw [← funext he] at hcommon
  change eLpNorm f p μ ≤ C * eLpNorm (fun z => ENNReal.lqNorm 2
    (fun i : Fin (d + 1) → ℕ => ‖fourierBlockLp p i f z‖ₑ)) p μ + ε
  rw [← Lp.eNorm_def]
  calc
    ‖f‖ₑ = ‖g + (f - g)‖ₑ := by rw [add_sub_cancel]
    _ ≤ eLpNorm g₂ p μ + ε / K := by
      refine (eNorm_add_le _ _).trans (add_le_add (le_of_eq ?_) hfg')
      rw [Lp.eNorm_def, eLpNorm_congr_ae hg]
    _ ≤ C * (eLpNorm (fun z => ENNReal.lqNorm 2
        (fun i : Fin (d + 1) → ℕ => ‖fourierBlockLp p i f z‖ₑ)) p μ + Cp * (ε / K)) + ε / K := by
      gcongr
      exact hcommon.trans (mul_le_mul_right (hS₁.trans (add_le_add le_rfl hS₂)) _)
    _ = C * eLpNorm (fun z => ENNReal.lqNorm 2
        (fun i : Fin (d + 1) → ℕ => ‖fourierBlockLp p i f z‖ₑ)) p μ + K * (ε / K) := by ring
    _ ≤ _ := by gcongr; exact ENNReal.mul_div_le

end
end SparseGridCertificate
