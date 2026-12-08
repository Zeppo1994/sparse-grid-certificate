import SparseGridCertificate.SamplingUniform
import SparseGridCertificate.TensorHaarTables
import SparseGridCertificate.TensorHaarBox

open MeasureTheory Filter
open scoped ENNReal TorusHaar
open Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

/-- Supremum of the finitely many norms in a dyadic table. -/
noncomputable def dyadicTableNormSup {d : ℕ} {v : Fin d → ℕ} (a : DyadicTable v) : ℝ :=
  ((Finset.univ : Finset (DyadicIndex v)).image (fun k => ‖a k‖)).max'
    (Finset.image_nonempty.mpr ⟨default, Finset.mem_univ _⟩)

theorem dyadicTableNormSup_nonneg {d : ℕ} {v : Fin d → ℕ} (a : DyadicTable v) :
    0 ≤ dyadicTableNormSup a := by
  classical
  let S := (Finset.univ : Finset (DyadicIndex v)).image (fun k => ‖a k‖)
  have hS : S.Nonempty := Finset.image_nonempty.mpr ⟨default, Finset.mem_univ _⟩
  change 0 ≤ S.max' hS
  have hg := Finset.isGreatest_max' S hS
  obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hg.1
  rw [← heq]
  exact norm_nonneg _

/-- The averaging level used by one endpoint of a table Haar coefficient. -/
def tensorHaarTableEndpoint {d : ℕ} (u : Fin d → ℕ)
    (mask : Fin d → Bool) : Fin d → ℕ := fun i =>
  if mask i then u i - 1 else u i

/-- The actual finite-table representative of a tensor Haar coefficient,
written as its signed sum of dyadic cell means. -/
noncomputable def tensorHaarTableComponent {d : ℕ} (u v : Fin d → ℕ)
    (a : DyadicTable v) (x : X d) : ℂ :=
  ∑ mask : Fin d → Bool,
    if ∀ i, mask i = true → 0 < u i then
      stencilSign mask * tensorCellAverage (tensorHaarTableEndpoint u mask)
        (dyadicTableFunction a) x
    else 0

/-- Every dyadic cell mean of a table is bounded by the largest table value. -/
theorem averageDyadicTable_norm_le_sup {d : ℕ} {v j : Fin d → ℕ}
    (hj : ∀ i, j i ≤ v i) (a : DyadicTable v) (x : X d) :
    ‖averageDyadicTable j a x‖ ≤ dyadicTableNormSup a := by
  classical
  let cells := (Finset.univ : Finset (DyadicIndex v)).filter fun k =>
    ∀ i, dyadicCellIndex (j i) (tensorDyadicNode v k i) = dyadicCellIndex (j i) (x i)
  let M := dyadicTableNormSup a
  have hM (k : DyadicIndex v) : ‖a k‖ ≤ M := by
    have hk : ‖a k‖ ∈ (Finset.univ : Finset (DyadicIndex v)).image (fun j => ‖a j‖) :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hG := Finset.isGreatest_max'
      ((Finset.univ : Finset (DyadicIndex v)).image (fun j => ‖a j‖))
      (Finset.image_nonempty.mpr ⟨default, Finset.mem_univ _⟩)
    exact hG.2 hk
  have hnonempty : cells.Nonempty := by
    let kx : DyadicIndex v := fun i => dyadicCellIndex (v i) (x i)
    refine ⟨kx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro i
    apply Fin.ext
    change dyadicCellNumber (j i) (dyadicNode (v i) (kx i)) =
      dyadicCellNumber (j i) (x i)
    rw [dyadicCellNumber_node_coarsen (hj i) (kx i),
      dyadicCellNumber_coarsen (hj i) (x i)]
    change (dyadicCellNumber (v i) (x i)) / 2 ^ (v i - j i) =
      dyadicCellNumber (v i) (x i) / 2 ^ (v i - j i)
    rfl
  have hcard : 0 < cells.card := Finset.card_pos.mpr hnonempty
  have hsum : ‖∑ k ∈ cells, a k‖ ≤ (cells.card : ℝ) * M := by
    calc
      _ ≤ ∑ k ∈ cells, ‖a k‖ := norm_sum_le cells (fun k => a k)
      _ ≤ ∑ _k ∈ cells, M := Finset.sum_le_sum fun k hk => hM k
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  unfold averageDyadicTable
  dsimp [cells, M] at *
  have hpos : (0 : ℝ) < (↑cells.card : ℝ) := by exact_mod_cast hcard
  have hcoef : ‖(↑cells.card : ℂ)⁻¹‖ = (↑cells.card : ℝ)⁻¹ := by
    simp [norm_inv]
  rw [norm_mul, hcoef]
  calc
    (↑cells.card : ℝ)⁻¹ * ‖∑ k ∈ cells, a k‖ ≤
        (↑cells.card : ℝ)⁻¹ * ((↑cells.card : ℝ) * dyadicTableNormSup a) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = dyadicTableNormSup a := by
      field_simp

/-- One table Haar coefficient costs at most `2^d` times the largest table
entry. This is the finite stencil estimate for the actual cell-mean
representative. -/
theorem norm_tensorHaarTableComponent_le {d : ℕ} {u v : Fin d → ℕ}
    (huv : ∀ i, u i ≤ v i) (a : DyadicTable v) (x : X d) :
    ‖tensorHaarTableComponent u v a x‖ ≤
      (2 : ℝ) ^ d * dyadicTableNormSup a := by
  classical
  unfold tensorHaarTableComponent
  calc
    _ ≤ ∑ mask : Fin d → Bool,
        ‖if ∀ i, mask i = true → 0 < u i then
          stencilSign mask * tensorCellAverage (tensorHaarTableEndpoint u mask)
            (dyadicTableFunction a) x else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _mask : Fin d → Bool, dyadicTableNormSup a := by
      apply Finset.sum_le_sum
      intro mask _
      split_ifs with h
      · rw [norm_mul]
        have hsign : ‖stencilSign mask‖ = 1 := by simp [stencilSign]
        rw [hsign, one_mul]
        rw [tensorCellAverage_stepTable (tensorHaarTableEndpoint u mask) v (by
          intro i
          unfold tensorHaarTableEndpoint
          split_ifs
          · exact (Nat.sub_le _ _).trans (huv i)
          · exact huv i) a]
        apply averageDyadicTable_norm_le_sup
        intro i
        unfold tensorHaarTableEndpoint
        split_ifs
        · exact (Nat.sub_le _ _).trans (huv i)
        · exact huv i
      · simpa only [norm_zero] using dyadicTableNormSup_nonneg a
    _ = (2 : ℝ) ^ d * dyadicTableNormSup a := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem weighted_samplingPiece_norm_le {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (f : X d → ℂ) (v : Fin d → ℕ) :
    Rd.mixedWeight r v *
        eLpNorm (coordinateSamplingPieceList (List.finRange d) v f)
          (ENNReal.ofReal p) volume ≤
      trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f) := by
  let V (k : Fin d → ℕ) := coordinateSamplingPieceList (List.finRange d) k f
  let G (k : Fin d → ℕ) (x : X d) := Rd.mixedWeight r k * ‖V k x‖ₑ
  have hV (k : Fin d → ℕ) : Measurable (V k) := measurable_coordinateSamplingPieceList k f
  have hG (k : Fin d → ℕ) : Measurable (G k) := (hV k).eNorm.const_mul _
  rw [trigSquareNorm_eq_vectorLp p r hp V hV]
  have hh := eLpNorm_mono_eNorm (μ := (volume : Measure (X d)))
    (p := ENNReal.ofReal p) (f := G v)
    (g := fun x => ENNReal.lqNorm 2 (fun k => G k x)) (hG v).aestronglyMeasurable
    (fun x => by simpa only [eNorm_eq_self] using
      ENNReal.le_lqNorm (by norm_num) (fun k => G k x) v)
  change eLpNorm (fun x => Rd.mixedWeight r v * ‖V v x‖ₑ) _ _ ≤ _ at hh
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp),
    eLpNorm_eNorm (V v) (hV v).aestronglyMeasurable] at hh
  exact hh

/-- Explicit geometric pointwise majorant for every sampling piece. Its
ratio is `2^(p⁻¹-r)`, so polynomially many Haar levels per piece remain
absolutely summable. -/
theorem samplingPiece_norm_le_geometric {d : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : p⁻¹ < r) (f : X d → ℂ)
    (hf : trigSquareNorm p r
      (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (v : Fin d → ℕ) (x : X d) :
    ‖coordinateSamplingPieceList (List.finRange d) v f x‖ ≤
      (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, v i : ℕ)) *
        (trigSquareNorm p r
          (fun k => coordinateSamplingPieceList (List.finRange d) k f)).toReal := by
  let A := trigSquareNorm p r
    (fun k => coordinateSamplingPieceList (List.finRange d) k f)
  let q := (2 : ℝ≥0∞) ^ (p⁻¹ - r)
  let m := ∑ i, v i
  let U := coordinateSamplingPieceList (List.finRange d) v f
  have hq : q < 1 := by
    dsimp [q]
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hr)
  have hV := dyadicTableFunction_enorm_le_eLpNorm p hp
    (tensorSamplingPieceTable v f) x
  rw [← tensorSamplingPieceList_eq_dyadicTableFunction] at hV
  have hW := weighted_samplingPiece_norm_le p r hp f v
  have hw : q ^ m * Rd.mixedWeight r v = (2 : ℝ≥0∞) ^ (p⁻¹ * m) := by
    unfold q
    rw [trig_mixedWeight_eq_ofReal,
      ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_add]
    · congr 1
      unfold m
      ring
    · norm_num
    · norm_num
  have he : ‖U x‖ₑ ≤ q ^ m * A := by
    refine hV.trans ?_
    change (2 : ℝ≥0∞) ^ (p⁻¹ * m) * _ ≤ q ^ m * A
    rw [← hw, mul_assoc]
    exact mul_le_mul_right hW _
  have hB : q ^ m * A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (hq.trans ENNReal.one_lt_top).ne) hf
  have hreal := ENNReal.toReal_mono hB he
  have hnorm : ‖U x‖ₑ.toReal = ‖U x‖ := by
    simpa using (toReal_eNorm' (U x))
  have hqreal : q.toReal = (2 : ℝ) ^ (p⁻¹ - r) := by
    change (ENNReal.ofReal (2 : ℝ) ^ (p⁻¹ - r)).toReal = _
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal]
    norm_num
  rw [hnorm, ENNReal.toReal_mul, ENNReal.toReal_pow, hqreal] at hreal
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) _ m] at hreal
  simpa [U, m, A] using hreal

/-- A tensor level pair consists of a sampling level `v` and a Haar level
`u` coordinatewise below it. -/
abbrev TensorHaarPair (d : ℕ) :=
  Σ v : Fin d → ℕ, ∀ i, Fin (v i + 1)

/-- The table representative of the `u`-Haar coefficient of the `v`
sampling piece. -/
noncomputable def tensorSamplingHaarTableComponent {d : ℕ}
    (pair : TensorHaarPair d) (f : X d → ℂ) (x : X d) : ℂ :=
  tensorHaarTableComponent (fun i => (pair.2 i).val) pair.1
    (tensorSamplingPieceTable pair.1 f) x

theorem dyadicSamplingPieceTableNormSup_le_geometric {d : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : p⁻¹ < r) (f : X d → ℂ)
    (hf : trigSquareNorm p r
      (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (v : Fin d → ℕ) :
    dyadicTableNormSup (tensorSamplingPieceTable v f) ≤
      (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, v i : ℕ)) *
        (trigSquareNorm p r
          (fun k => coordinateSamplingPieceList (List.finRange d) k f)).toReal := by
  classical
  let R := (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, v i : ℕ)) *
    (trigSquareNorm p r
      (fun k => coordinateSamplingPieceList (List.finRange d) k f)).toReal
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
  have hpoint := samplingPiece_norm_le_geometric hp hr f hf v (tensorDyadicNode v k)
  simpa [R, tensorSamplingPieceTable] using hpoint

/-- Every actual step-table Haar pair coefficient has one uniform geometric
majorant, independent of the evaluation point. -/
theorem tensorSamplingHaarTableComponent_uniform_bound {d : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : p⁻¹ < r) (f : X d → ℂ)
    (hf : trigSquareNorm p r
      (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (pair : TensorHaarPair d) (x : X d) :
    ‖tensorSamplingHaarTableComponent pair f x‖ ≤
      (2 : ℝ) ^ d *
        ((2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ)) *
          (trigSquareNorm p r
            (fun k => coordinateSamplingPieceList (List.finRange d) k f)).toReal) := by
  change ‖tensorHaarTableComponent (fun i => (pair.2 i).val) pair.1
      (tensorSamplingPieceTable pair.1 f) x‖ ≤ _
  calc
    _ ≤ (2 : ℝ) ^ d * dyadicTableNormSup (tensorSamplingPieceTable pair.1 f) :=
      norm_tensorHaarTableComponent_le
        (fun i => Nat.le_of_lt_succ (pair.2 i).isLt)
        (tensorSamplingPieceTable pair.1 f) x
    _ ≤ (2 : ℝ) ^ d *
        ((2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ)) *
          (trigSquareNorm p r
            (fun k => coordinateSamplingPieceList (List.finRange d) k f)).toReal) := by
      gcongr
      exact dyadicSamplingPieceTableNormSup_le_geometric hp hr f hf pair.1

private theorem summable_nat_succ_mul_pow {q : ℝ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) := by
  have h₁ : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have h₀ : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_norm_lt_one hq
  have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) =
      (fun n : ℕ => (n : ℝ) * q ^ n + q ^ n) := by
    funext n
    push_cast
    ring
  rw [heq]
  exact h₁.add h₀

private def piFinNatEquiv (d : ℕ) : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  right_inv p := by
    rcases p with ⟨n, v⟩
    apply Prod.ext
    · rfl
    · funext i
      rfl

private theorem summable_piNat_product (z : ℕ → ℝ) (hz : Summable z)
    (hn : ∀ n, 0 ≤ z n) : ∀ d : ℕ,
      Summable (fun v : Fin d → ℕ => ∏ i, z (v i)) := by
  intro d
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e := piFinNatEquiv d
    have hprod (v : Fin (d + 1) → ℕ) :
        (∏ i, z (v i)) = z (v 0) * ∏ i : Fin d, z (v i.succ) := by
      simpa using Fin.prod_univ_succAbove (fun i => z (v i)) 0
    have hcomp : (fun v : Fin (d + 1) → ℕ => ∏ i, z (v i)) =
        (fun p : ℕ × (Fin d → ℕ) => z p.1 * ∏ i, z (p.2 i)) ∘ e := by
      funext v
      rw [hprod]
      rfl
    rw [hcomp]
    apply (Equiv.summable_iff e).2
    apply (summable_prod_of_nonneg (α := ℕ) (β := (Fin d → ℕ)) (f :=
      fun p => z p.1 * ∏ i, z (p.2 i)) (fun p => mul_nonneg (hn _) (Finset.prod_nonneg fun i _ => hn _))).2
    constructor
    · intro n
      exact ih.mul_left (z n)
    · simpa only [tsum_mul_left] using hz.mul_right (∑' v : Fin d → ℕ, ∏ i, z (v i))

/-- The envelope indexed by all actual `(v,u)` pairs is summable.  The
number of Haar levels below `v` contributes the polynomial factor
`∏ᵢ (vᵢ+1)`, which is absorbed by the geometric decay. -/
theorem summable_tensorHaarPair_geometric {d : ℕ} {p r : ℝ}
    (hr : p⁻¹ < r) :
    Summable (fun pair : TensorHaarPair d =>
      (2 : ℝ) ^ d * (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ))) := by
  let q : ℝ := (2 : ℝ) ^ (p⁻¹ - r)
  have hqpos : 0 < q := by
    dsimp [q]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hqpos]
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hr)
  let z (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * q ^ n
  have hz : Summable z := by
    exact summable_nat_succ_mul_pow hq
  have hzn (n : ℕ) : 0 ≤ z n := by
    dsimp [z]
    positivity
  have hpi := summable_piNat_product z hz hzn d
  let E (pair : TensorHaarPair d) : ℝ :=
    (2 : ℝ) ^ d * (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ))
  have hnonneg (pair : TensorHaarPair d) : 0 ≤ E pair := by
    dsimp [E]
    positivity
  have hout : Summable (fun v : Fin d → ℕ =>
      (2 : ℝ) ^ d * ∏ i, z (v i)) := by
    exact hpi.mul_left ((2 : ℝ) ^ d)
  apply (summable_sigma_of_nonneg hnonneg).2
  constructor
  · intro v
    exact Summable.of_finite
  · apply hout.congr
    intro v
    have hcard : (Fintype.card (∀ i : Fin d, Fin (v i + 1)) : ℝ) =
        ∏ i, ((v i + 1 : ℕ) : ℝ) := by simp
    have hpow : (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, v i : ℕ)) = q ^ (∑ i, v i) := by
      dsimp [q]
      rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) _ _]
    have hprodq : (∏ i : Fin d, q ^ v i) = q ^ (∑ i, v i) := by
      simpa using (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin d)) v q)
    simp only [E, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    change (2 : ℝ) ^ d * ∏ i, z (v i) =
      (Fintype.card (∀ i : Fin d, Fin (v i + 1)) : ℝ) *
        ((2 : ℝ) ^ d * (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, v i : ℕ)))
    rw [hcard]
    rw [hpow, ← hprodq]
    dsimp [z]
    rw [Finset.prod_mul_distrib]
    ring

/-- The norms of the actual table representatives of all sampling/Haar
pairs form an absolutely summable family. -/
theorem summable_norm_tensorSamplingHaarTableComponent {d : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : p⁻¹ < r) (f : X d → ℂ)
    (hf : trigSquareNorm p r
      (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞) :
    ∀ x : X d, Summable (fun pair : TensorHaarPair d =>
      ‖tensorSamplingHaarTableComponent pair f x‖) := by
  let A := (trigSquareNorm p r
    (fun k => coordinateSamplingPieceList (List.finRange d) k f)).toReal
  let M (pair : TensorHaarPair d) :=
    (2 : ℝ) ^ d * (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ)) * A
  have hM : Summable M := by
    have h := (summable_tensorHaarPair_geometric (d := d) hr).mul_right A
    simpa [M, mul_assoc] using h
  intro x
  apply Summable.of_nonneg_of_le (fun pair => norm_nonneg _)
    (fun pair => ?_) hM
  have hpw := tensorSamplingHaarTableComponent_uniform_bound hp hr f hf pair x
  calc
    _ ≤ (2 : ℝ) ^ d *
        ((2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ)) * A) := by simpa [A] using hpw
    _ = M pair := by simp [M, mul_assoc]

/-- The full actual table-representative Haar-pair expansion converges
absolutely and uniformly, with the explicit geometric majorant above. -/
theorem tendstoUniformly_tensorSamplingHaarTableExpansion {d : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : p⁻¹ < r) (f : X d → ℂ)
    (hf : trigSquareNorm p r
      (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞) :
    TendstoUniformly
      (fun s : Finset (TensorHaarPair d) => fun x =>
        ∑ pair ∈ s, tensorSamplingHaarTableComponent pair f x)
      (fun x => ∑' pair, tensorSamplingHaarTableComponent pair f x)
      (atTop : Filter (Finset (TensorHaarPair d))) := by
  let A := (trigSquareNorm p r
    (fun k => coordinateSamplingPieceList (List.finRange d) k f)).toReal
  let M (pair : TensorHaarPair d) :=
    (2 : ℝ) ^ d * (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ)) * A
  have hM : Summable M := by
    have h := (summable_tensorHaarPair_geometric (d := d) hr).mul_right A
    simpa [M, mul_assoc] using h
  have hbound (pair : TensorHaarPair d) (x : X d) :
      ‖tensorSamplingHaarTableComponent pair f x‖ ≤ M pair := by
    have h := tensorSamplingHaarTableComponent_uniform_bound hp hr f hf pair x
    calc
      _ ≤ (2 : ℝ) ^ d *
          ((2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ)) * A) := by simpa [A] using h
      _ = M pair := by simp [M, mul_assoc]
  exact tendstoUniformly_tsum hM hbound

/-- Every chosen subfamily of the actual table-representative Haar pairs is
also absolutely and uniformly summable. -/
theorem tendstoUniformly_selectedTensorSamplingHaarTableExpansion
    {d : ℕ} {p r : ℝ} (hp : 0 < p) (hr : p⁻¹ < r) (f : X d → ℂ)
    (hf : trigSquareNorm p r
      (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (S : Set (TensorHaarPair d)) :
    TendstoUniformly
      (fun s : Finset (TensorHaarPair d) => fun x =>
        ∑ pair ∈ s, if pair ∈ S then tensorSamplingHaarTableComponent pair f x else 0)
      (fun x => ∑' pair, if pair ∈ S then tensorSamplingHaarTableComponent pair f x else 0)
      (atTop : Filter (Finset (TensorHaarPair d))) := by
  let A := (trigSquareNorm p r
    (fun k => coordinateSamplingPieceList (List.finRange d) k f)).toReal
  let M (pair : TensorHaarPair d) :=
    (2 : ℝ) ^ d * (2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ)) * A
  have hM : Summable M := by
    have h := (summable_tensorHaarPair_geometric (d := d) hr).mul_right A
    simpa [M, mul_assoc] using h
  have hbase (pair : TensorHaarPair d) (x : X d) :
      ‖tensorSamplingHaarTableComponent pair f x‖ ≤ M pair := by
    have h := tensorSamplingHaarTableComponent_uniform_bound hp hr f hf pair x
    calc
      _ ≤ (2 : ℝ) ^ d *
          ((2 : ℝ) ^ ((p⁻¹ - r) * (∑ i, pair.1 i : ℕ)) * A) := by simpa [A] using h
      _ = M pair := by simp [M, mul_assoc]
  have hbound (pair : TensorHaarPair d) (x : X d) :
      ‖(if pair ∈ S then tensorSamplingHaarTableComponent pair f x else 0)‖ ≤ M pair := by
    by_cases h : pair ∈ S
    · simpa [h] using hbase pair x
    · simp only [h, ite_false, norm_zero]
      dsimp [M, A]
      positivity
  exact tendstoUniformly_tsum hM hbound

end SparseGridCertificate
