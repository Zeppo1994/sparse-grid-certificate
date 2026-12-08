import SparseGridCertificate.HaarAnalysisSquare
import SparseGridCertificate.HaarAnalysisL2
import TauCeti.MeasureTheory.Function.Lp.Exponent
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal InnerProductSpace unitInterval Topology

namespace SparseGridCertificate
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The upper Haar square estimate applies to an L² function measured in
another exponent, even if its Lq norm is infinite. -/
theorem eLpNorm_haarSquare_common_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq : q ≠ ∞) (g : Lp 𝕜 2 (volume : Measure I)) :
    eLpNorm (fun x => (∑' j, ‖(haarBlock (p := 2) j g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q volume ≤
      (1 + 3 * ENNReal.ofReal (2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1))) *
        eLpNorm g q volume := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  by_cases hg : MemLp (fun x => g x) q (volume : Measure I)
  · let gq : Lp 𝕜 q (volume : Measure I) := hg.toLp _
    have hfg : ⇑g =ᵐ[volume] ⇑gq := hg.coeFn_toLp.symm
    have hsquare : (fun x => (∑' j, ‖(haarBlock (p := 2) j g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
        fun x => (∑' j, ‖(haarBlock (p := q) j gq) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
      filter_upwards [ae_all_iff.2 fun j => haarBlock_ae_eq_of_ae_eq j hfg] with x hx
      simp only [hx]
    rw [eLpNorm_congr_ae hsquare]
    have hC : 0 ≤ 2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1) := by
      have hr : 1 < q.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq).2 hq1
      have := le_max_left q.toReal (q.toReal / (q.toReal - 1))
      linarith
    calc
      _ ≤ 3 * ENNReal.ofReal (2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1) * ‖gq‖) :=
        eLpNorm_haarSquare_tsum_le hq1 hq gq
      _ = (3 * ENNReal.ofReal (2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1))) *
          eLpNorm g q volume := by
        rw [ENNReal.ofReal_mul hC, ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hfg]
        ring
      _ ≤ _ := by gcongr; exact le_add_left le_rfl
  · have htop : eLpNorm g q volume = ∞ :=
      top_unique (not_lt.mp ((memLp_iff_eLpNorm_of_ne_zero hq0).not.mp hg))
    rw [htop, ENNReal.mul_top]
    · exact le_top
    · simp

/-- The reverse 1D Haar square estimate on L² functions, with its Lp and Lq
exponents Hölder conjugate and 1 < q < ∞. -/
theorem eLpNorm_le_haarSquare_common {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hq1 : 1 < q) (hq : q ≠ ∞) (f : Lp 𝕜 2 (volume : Measure I)) :
    eLpNorm f p volume ≤
      (1 + 3 * ENNReal.ofReal (2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1))) *
        eLpNorm (fun x => (∑' j, ‖(haarBlock (p := 2) j f) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  let : Fact (1 ≤ q) := ⟨le_of_lt hq1⟩
  have hWL (i : ℕ) : ({i} : Finset ℕ).card ≤ 1 := by simp
  have hWL' (s : Finset ℕ) (k : ℕ) : (s.filter (fun i => k ∈ ({i} : Finset ℕ))).card ≤ 1 := by
    have hs : s.filter (fun i => k ∈ ({i} : Finset ℕ)) ⊆ {k} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      exact hi.2.symm
    exact (Finset.card_le_card hs).trans (by simp)
  have hW (i : ℕ) (u v : Lp 𝕜 2 (volume : Measure I)) :
      ⟪haarBlock i u, v⟫_𝕜 = ∑ k ∈ ({i} : Finset ℕ), ⟪haarBlock i u, haarBlock k v⟫_𝕜 := by
    simp only [Finset.sum_singleton]
    rw [inner_haarBlock_left_eq_right i u v]
    symm
    simpa [haarBlock_apply_haarBlock] using
      inner_haarBlock_left_eq_right i u (haarBlock i v)
  have h := TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow (p := p) (q := q)
    (fun j => haarBlock (𝕜 := 𝕜) (p := 2) j) (fun j => {j}) (L := 1) hWL hWL' hW
    (fun g => eLpNorm_haarSquare_common_le hq1 hq g) (f := f)
    (fun N => Finset.range (N + 1)) (tendsto_sum_haarBlock (by norm_num) f)
  simpa using h

/-- The reverse 1D Haar square estimate for Lp functions with p ≥ 2,
using the finite-measure embedding Lp ⊆ L². -/
theorem eLpNorm_le_haarSquare_of_two_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q] (hp2 : 2 ≤ p) (hq1 : 1 < q) (hq : q ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure I)) :
    eLpNorm f p volume ≤
      (1 + 3 * ENNReal.ofReal (2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1))) *
        eLpNorm (fun x => (∑' j, ‖(haarBlock (p := p) j f) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  let f₂ := Lp.ofExponentLEL 𝕜 𝕜 hp2 f
  have hfg : ⇑f₂ =ᵐ[volume] ⇑f := Filter.Eventually.of_forall fun _ => rfl
  have hsquare : (fun x => (∑' j, ‖(haarBlock (p := 2) j f₂) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =ᵐ[volume]
      fun x => (∑' j, ‖(haarBlock (p := p) j f) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    filter_upwards [ae_all_iff.2 fun j => haarBlock_ae_eq_of_ae_eq j hfg] with x hx
    simp only [hx]
  have h := eLpNorm_le_haarSquare_common (p := p) (q := q) hq1 hq f₂
  rwa [eLpNorm_congr_ae hfg, eLpNorm_congr_ae hsquare] at h

/-- The finite dyadic average of an Lp function, represented in L² by the
same finite Haar coefficient sum. -/
def dyadicAverageAsL2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (N : ℕ) (f : Lp 𝕜 p (volume : Measure I)) : Lp 𝕜 2 (volume : Measure I) :=
  ∑ j ∈ Finset.range (2 ^ N), (TauCeti.unitInterval.haarBasis 𝕜 p hp).coord j f •
    TauCeti.unitInterval.haarBasis 𝕜 2 (by norm_num) j

/-- The L² finite Haar sum is the same dyadic average almost everywhere. -/
theorem dyadicAverageAsL2_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (N : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    dyadicAverageAsL2 hp N f =ᵐ[volume] dyadicAverage N f := by
  let c : ℕ → 𝕜 := fun j => (TauCeti.unitInterval.haarBasis 𝕜 p hp).coord j f
  have hproj := (SchauderBasis.proj_apply (TauCeti.unitInterval.haarBasis 𝕜 p hp) (2 ^ N) f).symm
  rw [TauCeti.unitInterval.haarBasis_proj] at hproj
  have hb (j : ℕ) : TauCeti.unitInterval.haarBasis 𝕜 2 (by norm_num) j =ᵐ[volume]
      TauCeti.unitInterval.haarBasis 𝕜 p hp j :=
    (TauCeti.unitInterval.coeFn_haarBasis (𝕜 := 𝕜) (p := 2) (by norm_num) j).trans
      (TauCeti.unitInterval.coeFn_haarBasis (𝕜 := 𝕜) (p := p) hp j).symm
  have heq : (∑ j ∈ Finset.range (2 ^ N), c j •
      TauCeti.unitInterval.haarBasis 𝕜 2 (by norm_num) j : Lp 𝕜 2 (volume : Measure I)) =ᵐ[volume]
      (∑ j ∈ Finset.range (2 ^ N), c j •
        TauCeti.unitInterval.haarBasis 𝕜 p hp j : Lp 𝕜 p (volume : Measure I)) := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range (2 ^ N))
        (fun j => c j • TauCeti.unitInterval.haarBasis 𝕜 2 (by norm_num) j),
      Lp.coeFn_finsetSum (Finset.range (2 ^ N))
        (fun j => c j • TauCeti.unitInterval.haarBasis 𝕜 p hp j),
      ae_all_iff.2 fun j => (Lp.coeFn_smul (c j) (TauCeti.unitInterval.haarBasis 𝕜 2 (by norm_num) j)).trans
        ((hb j).const_smul (c j) |>.trans (Lp.coeFn_smul (c j) (TauCeti.unitInterval.haarBasis 𝕜 p hp j)).symm)]
      with x h1 h2 h3
    rw [h1, h2]
    simpa only [Finset.sum_apply] using Finset.sum_congr rfl (fun j _ => h3 j)
  change (∑ j ∈ Finset.range (2 ^ N), c j •
    TauCeti.unitInterval.haarBasis 𝕜 2 (by norm_num) j : Lp 𝕜 2 (volume : Measure I)) =ᵐ[volume] _
  change _ =ᵐ[volume] TauCeti.unitInterval.dyadicProj 𝕜 p (2 ^ N) f
  rw [← hproj]
  exact heq

/-- The square function of a dyadic projection is dominated by that of the
original Lp function. -/
theorem eLpNorm_haarSquare_average_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (N : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    eLpNorm (fun x => (∑' j, ‖(haarBlock (p := 2) j (dyadicAverageAsL2 hp N f)) x‖ₑ ^ 2) ^
      (2⁻¹ : ℝ)) p volume ≤
    eLpNorm (fun x => (∑' j, ‖(haarBlock (p := p) j f) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  have hb (j : ℕ) : ∀ᵐ x ∂(volume : Measure I),
      ‖(haarBlock (p := 2) j (dyadicAverageAsL2 hp N f)) x‖ₑ ≤
        ‖(haarBlock (p := p) j f) x‖ₑ := by
    have he := haarBlock_ae_eq_of_ae_eq j (dyadicAverageAsL2_ae_eq hp N f)
    rw [haarBlock_apply_dyadicAverage] at he
    by_cases hj : j ≤ N
    · simpa [hj] using he.mono (fun _ hx => le_of_eq (congrArg (fun z : 𝕜 => ‖z‖ₑ) hx))
    · simp only [hj, ↓reduceIte] at he
      filter_upwards [he, Lp.coeFn_zero 𝕜 p (volume : Measure I)] with x hx hz
      rw [hx, hz]
      simp
  apply eLpNorm_mono_eNorm_ae
    ((AEMeasurable.tsum fun j => (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  filter_upwards [ae_all_iff.2 hb] with x hx
  simp only [eNorm_eq_self]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply tsum_le_tsum
  intro j
  change ‖(haarBlock (p := 2) j (dyadicAverageAsL2 hp N f)) x‖ₑ ^ 2 ≤
    ‖(haarBlock (p := p) j f) x‖ₑ ^ 2
  gcongr
  exact hx j

/-- The reverse one-dimensional Haar square inequality for every Lp function
when p and q are Hölder conjugate and 1 < q < ∞. -/
theorem eLpNorm_le_haarSquare {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : p ≠ ∞) (hq1 : 1 < q) (hq : q ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure I)) :
    eLpNorm f p volume ≤
      (1 + 3 * ENNReal.ofReal (2 * (max q.toReal (q.toReal / (q.toReal - 1)) - 1))) *
        eLpNorm (fun x => (∑' j, ‖(haarBlock (p := p) j f) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  have hlim : Filter.Tendsto (fun N => eLpNorm (dyadicAverage N f) p volume) Filter.atTop
      (𝓝 (eLpNorm f p volume)) := by
    simpa only [← Lp.eNorm_def] using (tendsto_dyadicAverage hp f).eNorm
  apply le_of_tendsto' hlim
  intro N
  have h := eLpNorm_le_haarSquare_common (p := p) (q := q) hq1 hq (dyadicAverageAsL2 hp N f)
  rw [eLpNorm_congr_ae (dyadicAverageAsL2_ae_eq hp N f)] at h
  apply h.trans
  gcongr
  exact eLpNorm_haarSquare_average_le hp N f

end
end SparseGridCertificate
