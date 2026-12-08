import SparseGridCertificate.DigitalCorrection
import SparseGridCertificate.BlockCounting
import SparseGridCertificate.BlockResolution
import SparseGridCertificate.OverResolution

namespace SparseGridCertificate

open Polynomial

/-- Compositions of `j` into `k+1` nonnegative parts are determined by the
first `k` parts. -/
theorem finScaleTuple_count_le (k j : ℕ) :
    ((Finset.univ : Finset (Fin (k + 1) → Fin (j + 1))).filter
      (fun (v : Fin (k + 1) → Fin (j + 1)) => (∑ i, (v i).val) = j)).card ≤
        (j + 1) ^ k := by
  classical
  let source := {v : (Fin (k + 1) → Fin (j + 1)) // (∑ i, (v i).val) = j}
  let firstCoordinates : (Fin (k + 1) → Fin (j + 1)) → (Fin k → Fin (j + 1)) :=
    fun v i => v i.castSucc
  have hinj : Function.Injective (fun v : source => firstCoordinates v.1) := by
    intro v w h
    apply Subtype.ext
    funext i
    by_cases hi : i.val < k
    · let i' : Fin k := ⟨i.val, hi⟩
      have hidx : i = i'.castSucc := by apply Fin.ext; rfl
      rw [hidx]
      have hp := congrFun h i'
      exact Fin.ext (congrArg Fin.val hp)
    · have hidx : i = Fin.last k := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [hidx]
      have hsum : (∑ r : Fin (k + 1), (v.1 r).val) =
          ∑ r : Fin (k + 1), (w.1 r).val := v.2.trans w.2.symm
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum
      have hpre : (∑ r : Fin k, (v.1 r.castSucc).val) =
          ∑ r : Fin k, (w.1 r.castSucc).val := by
        apply Finset.sum_congr rfl
        intro r _
        exact congrArg Fin.val (congrFun h r)
      rw [hpre] at hsum
      exact Fin.ext (by omega)
  have hcard : Fintype.card source ≤ Fintype.card (Fin k → Fin (j + 1)) :=
    Fintype.card_le_of_injective (fun v : source => firstCoordinates v.1) hinj
  have hsource : ((Finset.univ : Finset (Fin (k + 1) → Fin (j + 1))).filter
      (fun (v : Fin (k + 1) → Fin (j + 1)) => (∑ i, (v i).val) = j)).card =
        Fintype.card source := by
    rw [Fintype.card_subtype]
  rw [hsource]
  simpa using hcard

theorem otherScaleTuple_count_le {d : ℕ} (hd : 2 ≤ d) (pivot : Fin d) (j : ℕ) :
    (Finset.univ.filter (fun s : OtherCoordinate pivot → Fin (j + 1) =>
      (∑ i, (s i).val) = j)).card ≤ (j + 1) ^ (d - 2) := by
  classical
  let α := OtherCoordinate pivot
  have hcard : Fintype.card α = d - 1 := by
    have hsingle : ({x : Fin d | x = pivot} : Finset (Fin d)) = {pivot} := by
      ext x
      simp
    unfold α OtherCoordinate
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype, hsingle, Finset.card_singleton]
  have hcast : Fintype.card α = (d - 2) + 1 := by omega
  let e : α ≃ Fin ((d - 2) + 1) := (Fintype.equivFin α).trans (finCongr hcast)
  let source := {s : α → Fin (j + 1) // (∑ i, (s i).val) = j}
  let target := {s : Fin ((d - 2) + 1) → Fin (j + 1) //
    (∑ i, (s i).val) = j}
  have hinj : Function.Injective (fun s : source =>
      (⟨fun i => s.1 (e.symm i), by
        have hsum : (∑ i : α, (s.1 i).val) =
            ∑ i : Fin ((d - 2) + 1), (s.1 (e.symm i)).val := by
          simpa using Equiv.sum_comp e (fun i => (s.1 (e.symm i)).val)
        rw [← hsum]
        exact s.2⟩ : target)) := by
    intro s t h
    apply Subtype.ext
    funext i
    have hfun := congrArg Subtype.val h
    have hi := congrFun hfun (e i)
    simpa using hi
  have hsource : (Finset.univ.filter (fun s : α → Fin (j + 1) =>
      (∑ i, (s i).val) = j)).card = Fintype.card source := by
    rw [Fintype.card_subtype]
  have hcard_le : Fintype.card source ≤ Fintype.card target :=
    Fintype.card_le_of_injective (fun s : source =>
      (⟨fun i => s.1 (e.symm i), by
        have hsum : (∑ i : α, (s.1 i).val) =
            ∑ i : Fin ((d - 2) + 1), (s.1 (e.symm i)).val := by
          simpa using Equiv.sum_comp e (fun i => (s.1 (e.symm i)).val)
        rw [← hsum]
        exact s.2⟩ : target)) hinj
  rw [hsource]
  have htarget := finScaleTuple_count_le (d - 2) j
  have htarget_card : Fintype.card target ≤ (j + 1) ^ (d - 2) := by
    simpa [target, Fintype.card_subtype] using htarget
  exact hcard_le.trans htarget_card

/-- Product of the per-coordinate interval counts in the block count is
bounded by the ambient level count to dimension `d−1`, with the expected
factor `2^(−scaleTotal)`. -/
theorem otherScaleIntervalProduct_le {d : ℕ} (_hd : 2 ≤ d) (pivot : Fin d)
    (N : ℕ) (scales : OtherCoordinate pivot → ℕ) :
    (∏ i, ((((N + 1) / 2 ^ scales i : ℕ) : ℝ))) ≤
      (N + 1 : ℝ) ^ (d - 1) / 2 ^ (∑ i, scales i) := by
  classical
  have hcard : Fintype.card (OtherCoordinate pivot) = d - 1 := by
    have hsingle : ({x : Fin d | x = pivot} : Finset (Fin d)) = {pivot} := by
      ext x
      simp
    unfold OtherCoordinate
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype, hsingle, Finset.card_singleton]
  have hdiv (i : OtherCoordinate pivot) :
      (((N + 1) / 2 ^ scales i : ℕ) : ℝ) ≤
        (N + 1 : ℝ) / 2 ^ scales i := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ scales i)).2
    have hnat := Nat.div_mul_le_self (N + 1) (2 ^ scales i)
    exact_mod_cast hnat
  calc
    _ ≤ ∏ i : OtherCoordinate pivot, ((N + 1 : ℝ) / 2 ^ scales i) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        exact hdiv i
    _ = (N + 1 : ℝ) ^ (d - 1) / 2 ^ (∑ i, scales i) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard,
        Finset.prod_pow_eq_pow_sum]

/-- Real-valued fixed-scale block count, exposing its dimension-only constant
and the decay `2^(−scaleTotal)`. -/
theorem blocksAtScales_card_le_real {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (pivot : Fin d) (scales : OtherCoordinate pivot → ℕ) :
    ((blocksAtScales N pivot scales).card : ℝ) ≤
      (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
        (N + 1 : ℝ) ^ (d - 1) / 2 ^ (∑ i, scales i) := by
  classical
  have hcard : Fintype.card (OtherCoordinate pivot) = d - 1 := by
    have hsingle : ({x : Fin d | x = pivot} : Finset (Fin d)) = {pivot} := by
      ext x
      simp
    unfold OtherCoordinate
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype, hsingle, Finset.card_singleton]
  have hnat := blocksAtScales_card_le N pivot scales
  have heq :
      (∏ i : OtherCoordinate pivot,
        ((N + 1) / 2 ^ scales i * (2 * d + 2))) * (d + 2) =
      (∏ i : OtherCoordinate pivot, ((N + 1) / 2 ^ scales i)) *
        (2 * d + 2) ^ (d - 1) * (d + 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
  have hnat' : ((blocksAtScales N pivot scales).card : ℝ) ≤
      (∏ i : OtherCoordinate pivot,
        ((((N + 1) / 2 ^ scales i : ℕ) : ℝ) * (2 * d + 2 : ℝ))) * (d + 2 : ℝ) := by
    exact_mod_cast hnat
  have heq' :
      (∏ i : OtherCoordinate pivot,
        ((((N + 1) / 2 ^ scales i : ℕ) : ℝ) * (2 * d + 2 : ℝ))) * (d + 2 : ℝ) =
      (∏ i : OtherCoordinate pivot, (((N + 1) / 2 ^ scales i : ℕ) : ℝ)) *
        (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) := by
    exact_mod_cast heq
  have hprod := otherScaleIntervalProduct_le hd pivot N scales
  let C : ℝ := (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ (∏ i : OtherCoordinate pivot,
          ((((N + 1) / 2 ^ scales i : ℕ) : ℝ) * (2 * d + 2 : ℝ))) * (d + 2 : ℝ) := hnat'
    _ = (∏ i : OtherCoordinate pivot, (((N + 1) / 2 ^ scales i : ℕ) : ℝ)) *
          (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) := heq'
    _ = (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
          (∏ i : OtherCoordinate pivot, (((N + 1) / 2 ^ scales i : ℕ) : ℝ)) := by ring
    _ = C * (∏ i : OtherCoordinate pivot, (((N + 1) / 2 ^ scales i : ℕ) : ℝ)) := by
      dsimp [C]
    _ ≤ C * ((N + 1 : ℝ) ^ (d - 1) / 2 ^ (∑ i, scales i)) :=
      mul_le_mul_of_nonneg_left hprod hC
    _ = (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
          ((N + 1 : ℝ) ^ (d - 1) / 2 ^ (∑ i, scales i)) :=
      by dsimp [C]
    _ = (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
          (N + 1 : ℝ) ^ (d - 1) / 2 ^ (∑ i, scales i) := by
      rw [← mul_div_assoc]

/-- The sum of the nonpivot tile scales of a valid Whitney block is at most
its level budget. -/
theorem WhitneyBlock.scaleTotal_le_level {d N : ℕ} {block : WhitneyBlock d}
    (hv : block.Valid N) : block.scaleTotal ≤ N := by
  have htile (i : OtherCoordinate block.pivot) :
      (block.tiles i).scale ≤ (block.tiles i).rightEnd := by
    let tile := block.tiles i
    have hpow (j : ℕ) : j + 1 ≤ 2 ^ j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ]; omega
    have hmul : 2 ^ tile.scale ≤ (tile.rightIndex + 1) * 2 ^ tile.scale :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hpow' : tile.scale + 1 ≤ 2 ^ tile.scale := hpow _
    change tile.scale ≤ (tile.rightIndex + 1) * 2 ^ tile.scale - 1
    omega
  unfold WhitneyBlock.scaleTotal
  calc
    (∑ i, (block.tiles i).scale) ≤ ∑ i, (block.tiles i).rightEnd :=
      Finset.sum_le_sum fun i _ => htile i
    _ ≤ N := hv.2.1

/-- A finite scale label for a Whitney block: pivot, total scale, and the
nonpivot scale vector. -/
def DigitalScaleLabel (d N : ℕ) :=
  Σ pivot : Fin d, Σ j : Fin (N + 1),
    {s : OtherCoordinate pivot → Fin (j.val + 1) // ∑ i, (s i).val = j.val}

noncomputable def digitalScaleLabel {d N : ℕ} (block : WhitneyBlock d)
    (hv : block.Valid N) : DigitalScaleLabel d N := by
  classical
  refine ⟨block.pivot, ⟨⟨block.scaleTotal, ?_⟩, ?_⟩⟩
  · exact Nat.lt_succ_of_le (block.scaleTotal_le_level hv)
  · refine ⟨fun i => ⟨(block.tiles i).scale, ?_⟩, ?_⟩
    · have hsingle := Finset.single_le_sum
        (f := fun j => (block.tiles j).scale) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      exact Nat.lt_succ_of_le hsingle
    · rfl

/-- A crude per-block site bound retaining the exact parent and Faure sample
counts. The scale decay is introduced later by the block count. -/
theorem faureBlockCorrectionSites_card_le {d a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d) :
    (faureBlockCorrectionSites a ha hd N block).card ≤
      2 ^ d * 2 ^ ((∑ i, block.shape N i) +
        a * faurePolynomialDegree d a (block.refinement N)) := by
  classical
  letI : Fintype (FaureField a) := Fintype.ofFinite (FaureField a)
  let m := faurePolynomialDegree d a (block.refinement N)
  unfold faureBlockCorrectionSites
  calc
    _ ≤ ∑ parent : DyadicIndex (block.shape N),
          ∑ p : Polynomial.degreeLT (FaureField a) m,
            (stencilSites N block (faurePivotRound N block (block.refinement N)
              (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
                (faureFieldEncoding ha) p (block.shape N) parent i))).card := by
      exact Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _parent : DyadicIndex (block.shape N),
          ∑ _p : Polynomial.degreeLT (FaureField a) m, 2 ^ d :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => stencilSites_card_le _ _ _
    _ = 2 ^ d * 2 ^ ((∑ i, block.shape N i) + a * m) := by
      have hparent : Fintype.card (DyadicIndex (block.shape N)) =
          2 ^ (∑ i, block.shape N i) := by
        simp [DyadicIndex, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
      have hpoly : Fintype.card (Polynomial.degreeLT (FaureField a) m) =
          2 ^ (a * m) := faurePolynomialPointCount ha
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hparent, hpoly]
      push_cast
      rw [← pow_add]
      ring

/-- After applying the ceiling degree budget, a block's site count is its
`2^N` scale times a scale-dependent over-resolution weight and a
dimension-only Faure overhead. -/
theorem faureBlockCorrectionSites_card_le_budget {d a N : ℕ}
    (ha : 0 < a) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (hv : block.Valid N) :
    (faureBlockCorrectionSites a (Nat.ne_of_gt ha) hd N block).card ≤
      2 ^ (d + (d + 1) * (a - 1)) *
        2 ^ (N + overResolutionFor d block.scaleTotal) := by
  have hsites := faureBlockCorrectionSites_card_le (N := N) (Nat.ne_of_gt ha) hd block
  have hdegree := faurePolynomialDegree_budget (d := d) (a := a)
    (n := block.refinement N) ha
  have hshape := block.shape_total_le hv
  have hshape' : (∑ i, block.shape N i) ≤ block.exactnessLevel N :=
    hshape.trans (Nat.le_add_right _ _)
  have href : (∑ i, block.shape N i) + block.refinement N =
      block.exactnessLevel N := by
    unfold WhitneyBlock.refinement
    exact Nat.add_sub_of_le hshape'
  have hexp : (∑ i, block.shape N i) +
      a * faurePolynomialDegree d a (block.refinement N) ≤
      (d + 1) * (a - 1) + (N + overResolutionFor d block.scaleTotal) := by
    have htmp := Nat.add_le_add_left hdegree.2 (∑ i, block.shape N i)
    have hexact : block.exactnessLevel N = N + overResolutionFor d block.scaleTotal := by
      simp [WhitneyBlock.exactnessLevel, overResolutionDigits_eq]
    omega
  calc
    _ ≤ 2 ^ d * 2 ^ ((∑ i, block.shape N i) +
          a * faurePolynomialDegree d a (block.refinement N)) := hsites
    _ = 2 ^ (d + ((∑ i, block.shape N i) +
          a * faurePolynomialDegree d a (block.refinement N))) := by rw [← pow_add]
    _ ≤ 2 ^ (d + (d + 1) * (a - 1) +
          (N + overResolutionFor d block.scaleTotal)) := by
      apply Nat.pow_le_pow_right (by omega)
      omega
    _ = 2 ^ (d + (d + 1) * (a - 1)) *
          2 ^ (N + overResolutionFor d block.scaleTotal) := by rw [pow_add]

/-- At fixed total level `j`, bounded level vectors are counted by deleting
their final coordinate, which is determined by the sum. -/
theorem tensorSparseLevels_total_card_le {d N j : ℕ} (hd : 1 ≤ d)
    (hj : j ≤ N) :
    ((tensorSparseLevels d N).filter (fun levels => ∑ i, levels i = j)).card ≤
      (j + 1) ^ (d - 1) := by
  classical
  let tupleLevel : (Fin d → Fin (N + 1)) → (Fin d → ℕ) :=
    fun v i => (v i).val
  let tuples := (Finset.univ : Finset (Fin d → Fin (N + 1))).filter
    (fun v => ∑ i, (v i).val = j)
  let source := {v : (Fin d → Fin (N + 1)) // (∑ i, (v i).val) = j}
  let target := {v : (Fin ((d - 1) + 1) → Fin (j + 1)) //
    (∑ i, (v i).val) = j}
  let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr (Nat.sub_add_cancel hd)
  have hlevels :
      (tensorSparseLevels d N).filter (fun levels => ∑ i, levels i = j) =
        tuples.image tupleLevel := by
    ext levels
    constructor
    · intro hmem
      have hfilter := Finset.mem_filter.mp hmem
      obtain ⟨v, _, hval⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hfilter.1).1
      refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ?_, hval⟩
      rw [← hval] at hfilter
      exact ⟨Finset.mem_univ _, hfilter.2⟩
    · intro hmem
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hmem
      have hsum : ∑ i, (v i).val = j := (Finset.mem_filter.mp hv).2
      have htuple : tupleLevel v ∈ tensorSparseLevels d N := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, ?_⟩
        simp [tupleLevel, hsum, hj]
      exact Finset.mem_filter.mpr ⟨htuple, by simpa [tupleLevel] using hsum⟩
  have hinjLevel : Function.Injective tupleLevel := by
    intro x y h
    funext i
    exact Fin.ext (congrFun h i)
  have hsourceCard : tuples.card = Fintype.card source := by
    rw [Fintype.card_subtype]
  have htupleCard : tuples.card = Fintype.card source := by
    simpa [tuples] using hsourceCard
  have hinj : Function.Injective (fun levels : source =>
      (⟨fun i : Fin ((d - 1) + 1) => by
        have hle : (levels.1 (e i)).val ≤ j := by
          calc
            (levels.1 (e i)).val ≤ ∑ r : Fin d, (levels.1 r).val := Finset.single_le_sum
              (f := fun r => (levels.1 r).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            _ = j := levels.2
        exact ⟨(levels.1 (e i)).val, Nat.lt_succ_of_le hle⟩,
        by
        have hsum : (∑ r : Fin d, (levels.1 r).val) =
            ∑ i : Fin ((d - 1) + 1), (levels.1 (e i)).val := by
          simpa using (Equiv.sum_comp e (fun r : Fin d => (levels.1 r).val)).symm
        rw [← hsum]
        exact levels.2⟩ : target)) := by
    intro x y h
    apply Subtype.ext
    funext i
    have hfun := congrArg Subtype.val h
    have hi := congrFun hfun (e.symm i)
    apply Fin.ext
    simpa using congrArg Fin.val hi
  have hcard : Fintype.card target ≤ (j + 1) ^ (d - 1) := by
    rw [Fintype.card_subtype]
    exact finScaleTuple_count_le (d - 1) j
  rw [hlevels, Finset.card_image_of_injective _ hinjLevel, htupleCard]
  calc
    Fintype.card source ≤ Fintype.card target := Fintype.card_le_of_injective _ hinj
    _ ≤ (j + 1) ^ (d - 1) := hcard

private theorem sum_two_pow_range_le (n : ℕ) :
    (∑ j ∈ Finset.range n, 2 ^ j) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

/-- The sparse-grid node count gains one power of `N+1` by grouping level
vectors by their total level and using the determined final coordinate. -/
theorem tensorSparseGridNodes_card_le_sharp {d N : ℕ} (hd : 1 ≤ d) :
    (tensorSparseGridNodes d N).card ≤
      2 * (N + 1) ^ (d - 1) * 2 ^ N := by
  classical
  have hgrid (levels : Fin d → ℕ) (hlevels : levels ∈ tensorSparseLevels d N) :
      (tensorDyadicGridNodes levels).card = 2 ^ (∑ i, levels i) := by
    rw [tensorDyadicGridNodes_card, Finset.prod_pow_eq_pow_sum]
  have hcover := Finset.card_biUnion_le
    (s := tensorSparseLevels d N) (t := tensorDyadicGridNodes)
  calc
    (tensorSparseGridNodes d N).card ≤
        ∑ levels ∈ tensorSparseLevels d N, (tensorDyadicGridNodes levels).card := by
      simpa [tensorSparseGridNodes] using hcover
    _ = ∑ levels ∈ tensorSparseLevels d N, 2 ^ (∑ i, levels i) := by
      apply Finset.sum_congr rfl
      intro levels hlevels
      rw [hgrid levels hlevels]
    _ = ∑ j ∈ Finset.range (N + 1),
          ∑ levels ∈ (tensorSparseLevels d N).filter (fun levels => ∑ i, levels i = j),
            2 ^ j := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to' (s := tensorSparseLevels d N)
        (t := Finset.range (N + 1)) (g := fun levels => ∑ i, levels i)
        (by
          intro levels hlevels
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Finset.mem_filter.mp hlevels).2))]
    _ ≤ ∑ j ∈ Finset.range (N + 1), (j + 1) ^ (d - 1) * 2 ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcount := tensorSparseLevels_total_card_le hd
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact Nat.mul_le_mul_right (2 ^ j) hcount
    _ ≤ (N + 1) ^ (d - 1) * (∑ j ∈ Finset.range (N + 1), 2 ^ j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_right (2 ^ j)
        (pow_le_pow_left' (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) _)
    _ ≤ (N + 1) ^ (d - 1) * 2 ^ (N + 1) :=
      Nat.mul_le_mul_left _ (sum_two_pow_range_le (N + 1))
    _ = 2 * (N + 1) ^ (d - 1) * 2 ^ N := by
      rw [pow_succ]
      ring

end SparseGridCertificate
