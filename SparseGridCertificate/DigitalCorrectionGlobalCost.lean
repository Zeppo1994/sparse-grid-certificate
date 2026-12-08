import SparseGridCertificate.DigitalCorrectionCost

namespace SparseGridCertificate

/-- Raw finite label for a pivot, a total scale, and its nonpivot scale
vector. -/
abbrev DigitalScaleTupleLabel (d N : ℕ) :=
  Σ pivot : Fin d, Σ j : Fin (N + 1), OtherCoordinate pivot → Fin (j.val + 1)

/-- Scale tuples whose coordinates sum to their total scale. -/
noncomputable def validDigitalScaleTupleLabels (d N : ℕ) :
    Finset (DigitalScaleTupleLabel d N) := by
  classical
  letI : Fintype (DigitalScaleTupleLabel d N) := inferInstance
  exact (Finset.univ : Finset (DigitalScaleTupleLabel d N)).filter
    (fun label => (∑ i, (label.2.2 i).val) = label.2.1.val)

noncomputable def digitalScaleTupleLabel {d N : ℕ} (block : WhitneyBlock d)
    (hv : block.Valid N) : DigitalScaleTupleLabel d N := by
  classical
  letI : Fintype (DigitalScaleTupleLabel d N) := inferInstance
  refine ⟨block.pivot, ⟨⟨block.scaleTotal, ?_⟩, fun i => ⟨(block.tiles i).scale, ?_⟩⟩⟩
  · exact Nat.lt_succ_of_le (block.scaleTotal_le_level hv)
  · exact Nat.lt_succ_of_le (Finset.single_le_sum
      (f := fun j => (block.tiles j).scale) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _))

noncomputable def zeroDigitalScaleTupleLabel {d N : ℕ} (hd : 0 < d) :
    DigitalScaleTupleLabel d N := by
  classical
  refine ⟨⟨0, hd⟩, ⟨⟨0, by omega⟩, fun _ => 0⟩⟩

noncomputable def digitalScaleTupleLabelTotal {d N : ℕ} (hd : 0 < d)
    (block : WhitneyBlock d) : DigitalScaleTupleLabel d N := by
  classical
  by_cases hv : block.Valid N
  · exact digitalScaleTupleLabel block hv
  · exact zeroDigitalScaleTupleLabel hd

noncomputable def faureGlobalCostSeries (d : ℕ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) ^ (d - 2) *
    ((2 : ℝ) ^ overResolutionFor d j / 2 ^ j)

theorem digitalScaleTupleLabelTotal_of_valid {d N : ℕ} (hd : 0 < d)
    (block : WhitneyBlock d) (hv : block.Valid N) :
    digitalScaleTupleLabelTotal hd block = digitalScaleTupleLabel block hv := by
  simp [digitalScaleTupleLabelTotal, hv]

/-- At fixed pivot and total scale, the scale labels are bounded by the
composition count for the nonpivot coordinates. -/
theorem validDigitalScaleTupleLabels_pivotTotal_card_le {d N : ℕ}
    (hd : 2 ≤ d) (pivot : Fin d) (j : ℕ) (hj : j ≤ N) :
    ((validDigitalScaleTupleLabels d N).filter
      (fun label => label.1 = pivot ∧ label.2.1.val = j)).card ≤
        (j + 1) ^ (d - 2) := by
  classical
  let jFin : Fin (N + 1) := ⟨j, by omega⟩
  let fiber := {label : DigitalScaleTupleLabel d N //
    label ∈ validDigitalScaleTupleLabels d N ∧
      label.1 = pivot ∧ label.2.1.val = j}
  let source := {s : OtherCoordinate pivot → Fin (j + 1) //
    (∑ i, (s i).val) = j}
  letI : Fintype fiber := Fintype.ofFinite _
  letI : Fintype source := Fintype.ofFinite _
  have hequiv : fiber ≃ source := {
    toFun := fun (x : fiber) => by
      rcases x with ⟨⟨p, ⟨lev, s⟩⟩, hm, hp, hj'⟩
      change p = pivot at hp
      change lev.val = j at hj'
      subst p
      have hlev : lev = jFin := Fin.ext hj'
      subst lev
      exact ⟨s, by simpa using (Finset.mem_filter.mp hm).2⟩
    invFun := fun (s : source) => ⟨⟨pivot, ⟨jFin, s.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl, rfl⟩
    left_inv := fun (x : fiber) => by
      rcases x with ⟨⟨p, ⟨lev, s⟩⟩, hm, hp, hj'⟩
      change p = pivot at hp
      change lev.val = j at hj'
      subst p
      have hlev : lev = jFin := Fin.ext hj'
      subst lev
      rfl
    right_inv := fun (s : source) => by rfl
  }
  have hfiber :
      ((validDigitalScaleTupleLabels d N).filter
        (fun label => label.1 = pivot ∧ label.2.1.val = j)).card = Fintype.card fiber := by
    have hfilter :
        (validDigitalScaleTupleLabels d N).filter
            (fun label => label.1 = pivot ∧ label.2.1.val = j) =
          (Finset.univ : Finset (DigitalScaleTupleLabel d N)).filter
            (fun label => label ∈ validDigitalScaleTupleLabels d N ∧
              label.1 = pivot ∧ label.2.1.val = j) := by
      ext label
      simp
    rw [hfilter]
    rw [Fintype.card_subtype]
  have hsource : Fintype.card source ≤ (j + 1) ^ (d - 2) := by
    rw [Fintype.card_subtype]
    exact otherScaleTuple_count_le hd pivot j
  rw [hfiber, Fintype.card_congr hequiv]
  exact hsource

private def digitalScaleTuplePair {d N : ℕ}
    (label : DigitalScaleTupleLabel d N) : Fin d × ℕ :=
  (label.1, label.2.1.val)

/-- Weighted scale labels sum to at most `d` copies of the convergent cost
series. -/
theorem validDigitalScaleTupleLabels_cost_sum_le {d N : ℕ} (hd : 2 ≤ d) :
    (∑ label ∈ validDigitalScaleTupleLabels d N,
      ((2 : ℝ) ^ overResolutionFor d label.2.1.val / 2 ^ label.2.1.val)) ≤
        d * faureGlobalCostSeries d := by
  classical
  let labels := validDigitalScaleTupleLabels d N
  let pairs := (Finset.univ : Finset (Fin d)) ×ˢ Finset.range (N + 1)
  have hmaps : ∀ label ∈ labels, digitalScaleTuplePair label ∈ pairs := by
    intro label hlabel
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_lt_succ label.2.1.isLt))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun label : DigitalScaleTupleLabel d N =>
      (2 : ℝ) ^ overResolutionFor d label.2.1.val / 2 ^ label.2.1.val)]
  have hterm (pair : Fin d × ℕ) (hp : pair ∈ pairs) :
      (∑ label ∈ labels with digitalScaleTuplePair label = pair,
        (2 : ℝ) ^ overResolutionFor d label.2.1.val / 2 ^ label.2.1.val) ≤
        ((pair.2 + 1 : ℝ) ^ (d - 2) *
          ((2 : ℝ) ^ overResolutionFor d pair.2 / 2 ^ pair.2)) := by
    have hcount := validDigitalScaleTupleLabels_pivotTotal_card_le hd pair.1 pair.2
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).2))
    have hfilter :
        (labels.filter (fun label => digitalScaleTuplePair label = pair)) =
          labels.filter (fun label => label.1 = pair.1 ∧ label.2.1.val = pair.2) := by
      cases pair with
      | mk p j =>
        ext label
        simp [digitalScaleTuplePair]
    have hcards :
        (labels.filter (fun label => digitalScaleTuplePair label = pair)).card ≤
          (pair.2 + 1) ^ (d - 2) := by
      rw [hfilter]
      exact hcount
    have hsum :
        (∑ label ∈ labels with digitalScaleTuplePair label = pair,
          (2 : ℝ) ^ overResolutionFor d label.2.1.val / 2 ^ label.2.1.val) =
        (labels.filter (fun label => digitalScaleTuplePair label = pair)).card *
          ((2 : ℝ) ^ overResolutionFor d pair.2 / 2 ^ pair.2) := by
      calc
        _ = ∑ label ∈ labels.filter (fun label => digitalScaleTuplePair label = pair),
              (2 : ℝ) ^ overResolutionFor d pair.2 / 2 ^ pair.2 := by
          apply Finset.sum_congr rfl
          intro label hmem
          have heq : digitalScaleTuplePair label = pair := (Finset.mem_filter.mp hmem).2
          have hj : label.2.1.val = pair.2 := by exact congrArg Prod.snd heq
          simp [hj]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcards) (by positivity)
  calc
    _ ≤ ∑ pair ∈ pairs,
          ((pair.2 + 1 : ℝ) ^ (d - 2) *
            ((2 : ℝ) ^ overResolutionFor d pair.2 / 2 ^ pair.2)) := by
      apply Finset.sum_le_sum
      intro pair hp
      exact hterm pair hp
    _ = d * (∑ j ∈ Finset.range (N + 1),
          ((j : ℝ) + 1) ^ (d - 2) *
            ((2 : ℝ) ^ overResolutionFor d j / 2 ^ j)) := by
      rw [Finset.sum_product]
      simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
    _ ≤ d * faureGlobalCostSeries d := by
      unfold faureGlobalCostSeries
      have hs := summable_overResolutionFor_cost d hd
      have hsum := hs.sum_le_tsum (Finset.range (N + 1)) (fun j hj => by positivity)
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- A fixed scale-label fiber among actual Whitney blocks is contained in the
corresponding `blocksAtScales` family. -/
theorem digitalScaleBlockFiber_card_le {d N : ℕ} (hd : 1 ≤ d)
    (label : DigitalScaleTupleLabel d N)
    (hlabel : label ∈ validDigitalScaleTupleLabels d N) :
    ((whitneyBlocks d N).attach.filter
      (fun block => digitalScaleTupleLabelTotal hd block.1 = label)).card ≤
      (blocksAtScales N label.1 (fun i => (label.2.2 i).val)).card := by
  classical
  let fiber := (whitneyBlocks d N).attach.filter
    (fun block => digitalScaleTupleLabelTotal (N := N) hd block.1 = label)
  have hsubset : fiber.image (fun block => block.1) ⊆
      blocksAtScales N label.1 (fun i => (label.2.2 i).val) := by
    intro block hblock
    obtain ⟨attachedBlock, hm, rfl⟩ := Finset.mem_image.mp hblock
    obtain ⟨_, heq⟩ := Finset.mem_filter.mp hm
    have hv := mem_whitneyBlocks.mp attachedBlock.2
    have heq' : digitalScaleTupleLabel attachedBlock.1 hv = label := by
      simpa [digitalScaleTupleLabelTotal, hv] using heq
    cases heq'
    apply mem_blocksAtScales.mpr
    refine ⟨hv, fun i => ?_⟩
    rfl
  have hcardImage : (fiber.image (fun block => block.1)).card = fiber.card :=
    Finset.card_image_of_injective fiber Subtype.val_injective
  rw [← hcardImage]
  exact Finset.card_le_card hsubset

/-- Sum of the over-resolution weights over all blocks is controlled by the
dimension-only digital overhead and the convergent cost series. -/
theorem faureWhitneyBlockWeightSum_le {d N : ℕ} (hd : 2 ≤ d) :
    (∑ block ∈ whitneyBlocks d N,
      (2 : ℝ) ^ overResolutionFor d block.scaleTotal) ≤
      d * (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
        (N + 1 : ℝ) ^ (d - 1) * faureGlobalCostSeries d := by
  classical
  letI : Fintype (DigitalScaleTupleLabel d N) := inferInstance
  let labels := validDigitalScaleTupleLabels d N
  let attached := (whitneyBlocks d N).attach
  let labelOf (block : {b : WhitneyBlock d // b ∈ whitneyBlocks d N}) :=
    digitalScaleTupleLabelTotal (N := N) (by omega) block.1
  have hlabelOf (block : {b : WhitneyBlock d // b ∈ whitneyBlocks d N}) :
      labelOf block ∈ labels := by
    have hv := mem_whitneyBlocks.mp block.2
    change digitalScaleTupleLabelTotal (N := N) (by omega) block.1 ∈ labels
    rw [digitalScaleTupleLabelTotal_of_valid (N := N) (by omega) block.1 hv]
    simp [labels, validDigitalScaleTupleLabels, digitalScaleTupleLabel]
    rfl
  have hsum :
      (∑ block ∈ whitneyBlocks d N,
        (2 : ℝ) ^ overResolutionFor d block.scaleTotal) =
      ∑ label ∈ labels,
        ((attached.filter (fun block => labelOf block = label)).card : ℝ) *
          (2 : ℝ) ^ overResolutionFor d label.2.1.val := by
    rw [← Finset.sum_attach]
    have hmaps : ∀ block ∈ attached, labelOf block ∈ labels := by
      intro block hblock
      exact hlabelOf block
    calc
      (∑ block ∈ attached, (2 : ℝ) ^ overResolutionFor d block.1.scaleTotal) =
          ∑ block ∈ attached,
            (2 : ℝ) ^ overResolutionFor d (labelOf block).2.1.val := by
        apply Finset.sum_congr rfl
        intro block hblock
        have hv := mem_whitneyBlocks.mp block.2
        dsimp only [labelOf]
        rw [digitalScaleTupleLabelTotal_of_valid (N := N) (by omega) block.1 hv]
        simp only [digitalScaleTupleLabel]
      _ = ∑ label ∈ labels,
            ∑ block ∈ attached with labelOf block = label,
              (2 : ℝ) ^ overResolutionFor d label.2.1.val := by
        symm
        exact Finset.sum_fiberwise_of_maps_to' hmaps
          (fun label => (2 : ℝ) ^ overResolutionFor d label.2.1.val)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro label hmem
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hlabelBound (label : DigitalScaleTupleLabel d N) (hm : label ∈ labels) :
      ((attached.filter (fun block => labelOf block = label)).card : ℝ) ≤
        (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
          (N + 1 : ℝ) ^ (d - 1) / 2 ^ label.2.1.val := by
    have hsubset := digitalScaleBlockFiber_card_le (by omega) label hm
    have hcard : ((attached.filter (fun block => labelOf block = label)).card : ℝ) ≤
        ((blocksAtScales N label.1 (fun i => (label.2.2 i).val)).card : ℝ) := by
      exact_mod_cast hsubset
    have hfixed := blocksAtScales_card_le_real hd N label.1
      (fun i => (label.2.2 i).val)
    have hsumScale : (∑ i, (label.2.2 i).val) = label.2.1.val :=
      (Finset.mem_filter.mp hm).2
    simpa [hsumScale] using hcard.trans hfixed
  have hsumUpper :
      (∑ label ∈ labels,
        ((attached.filter (fun block => labelOf block = label)).card : ℝ) *
          (2 : ℝ) ^ overResolutionFor d label.2.1.val) ≤
      (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
        (N + 1 : ℝ) ^ (d - 1) *
          (∑ label ∈ labels,
            ((2 : ℝ) ^ overResolutionFor d label.2.1.val / 2 ^ label.2.1.val) : ℝ) := by
    let C : ℝ := (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) * (N + 1 : ℝ) ^ (d - 1)
    calc
      _ ≤ ∑ label ∈ labels, C *
            ((2 : ℝ) ^ overResolutionFor d label.2.1.val / 2 ^ label.2.1.val) := by
        apply Finset.sum_le_sum
        intro label hmem
        have hcount := hlabelBound label hmem
        have hweight : 0 ≤ (2 : ℝ) ^ overResolutionFor d label.2.1.val :=
          pow_nonneg (by norm_num) _
        have hmul :
            ((attached.filter (fun block => labelOf block = label)).card : ℝ) *
                (2 : ℝ) ^ overResolutionFor d label.2.1.val ≤
              (((2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
                (N + 1 : ℝ) ^ (d - 1)) / 2 ^ label.2.1.val) *
                (2 : ℝ) ^ overResolutionFor d label.2.1.val :=
          mul_le_mul_of_nonneg_right hcount hweight
        have hfactor :
            ((2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
              (N + 1 : ℝ) ^ (d - 1) / 2 ^ label.2.1.val) *
              (2 : ℝ) ^ overResolutionFor d label.2.1.val =
            C * ((2 : ℝ) ^ overResolutionFor d label.2.1.val / 2 ^ label.2.1.val) := by
          dsimp [C]
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < 2 ^ label.2.1.val)]
        calc
          _ ≤ ((2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
              (N + 1 : ℝ) ^ (d - 1) / 2 ^ label.2.1.val) *
              (2 : ℝ) ^ overResolutionFor d label.2.1.val := hmul
          _ = C * ((2 : ℝ) ^ overResolutionFor d label.2.1.val /
                2 ^ label.2.1.val) := hfactor
      _ = C * (∑ label ∈ labels,
            (2 : ℝ) ^ overResolutionFor d label.2.1.val / 2 ^ label.2.1.val) := by
        rw [← Finset.mul_sum]
      _ = _ := by dsimp [C]
  calc
    _ ≤ _ := hsumUpper
    _ ≤ (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
        (N + 1 : ℝ) ^ (d - 1) *
          (d * faureGlobalCostSeries d) := by
      apply mul_le_mul_of_nonneg_left (validDigitalScaleTupleLabels_cost_sum_le hd)
      positivity
    _ = _ := by ring

/-- Global Faure correction stencil count: summing the exact per-block
polynomial budget against the Whitney block count yields the dimension-only
overhead and its convergent scale series. -/
theorem faureCorrectionSites_card_le {d a N : ℕ} (ha : 0 < a)
    (hd : d ≤ 2 ^ a) (hDim : 2 ≤ d) :
    ((faureCorrectionSites a (Nat.ne_of_gt ha) hd N).card : ℝ) ≤
      ((2 : ℝ) ^ (d + (d + 1) * (a - 1)) * (2 : ℝ) ^ N) *
        ((d : ℝ) * (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
          (N + 1 : ℝ) ^ (d - 1) * faureGlobalCostSeries d) := by
  classical
  have hcover : (faureCorrectionSites a (Nat.ne_of_gt ha) hd N).card ≤
      ∑ block ∈ whitneyBlocks d N,
        (faureBlockCorrectionSites a (Nat.ne_of_gt ha) hd N block).card := by
    simpa [faureCorrectionSites] using Finset.card_biUnion_le
  have hrealcover : ((faureCorrectionSites a (Nat.ne_of_gt ha) hd N).card : ℝ) ≤
      ∑ block ∈ whitneyBlocks d N,
        ((faureBlockCorrectionSites a (Nat.ne_of_gt ha) hd N block).card : ℝ) := by
    exact_mod_cast hcover
  have hsum :
      (∑ block ∈ whitneyBlocks d N,
        ((faureBlockCorrectionSites a (Nat.ne_of_gt ha) hd N block).card : ℝ)) ≤
      (2 : ℝ) ^ (d + (d + 1) * (a - 1)) * (2 : ℝ) ^ N *
        ∑ block ∈ whitneyBlocks d N,
          (2 : ℝ) ^ overResolutionFor d block.scaleTotal := by
    calc
      _ ≤ ∑ block ∈ whitneyBlocks d N,
            ((2 : ℝ) ^ (d + (d + 1) * (a - 1)) * (2 : ℝ) ^ N *
              (2 : ℝ) ^ overResolutionFor d block.scaleTotal) := by
        apply Finset.sum_le_sum
        intro block hblock
        have hv := mem_whitneyBlocks.mp hblock
        have h := faureBlockCorrectionSites_card_le_budget ha hd block hv
        exact_mod_cast (by simpa [pow_add, mul_assoc] using h)
      _ = _ := by
        rw [Finset.mul_sum]
  have hweight := faureWhitneyBlockWeightSum_le (N := N) hDim
  calc
    _ ≤ _ := hrealcover.trans hsum
    _ ≤ ((2 : ℝ) ^ (d + (d + 1) * (a - 1)) * (2 : ℝ) ^ N) *
        ((d : ℝ) * (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
          (N + 1 : ℝ) ^ (d - 1) * faureGlobalCostSeries d) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)

/-- The corrected node set consists of sparse-grid sites and all correction
stencil sites, so its cardinality is bounded by the sum of those two counts. -/
theorem faureCorrectedGridSites_card_le {d a N : ℕ} (ha : 0 < a)
    (hd : d ≤ 2 ^ a) (hDim : 2 ≤ d) :
    ((faureCorrectedGridSites a (Nat.ne_of_gt ha) hd N).card : ℝ) ≤
      2 * (N + 1) ^ (d - 1) * 2 ^ N +
      ((2 : ℝ) ^ (d + (d + 1) * (a - 1)) * (2 : ℝ) ^ N) *
        ((d : ℝ) * (2 * d + 2 : ℝ) ^ (d - 1) * (d + 2 : ℝ) *
          (N + 1 : ℝ) ^ (d - 1) * faureGlobalCostSeries d) := by
  classical
  have hunion : (faureCorrectedGridSites a (Nat.ne_of_gt ha) hd N).card ≤
      (tensorSparseGridNodes d N).card +
        (faureCorrectionSites a (Nat.ne_of_gt ha) hd N).card := by
    simpa [faureCorrectedGridSites] using
      (Finset.card_union_le (s := tensorSparseGridNodes d N)
        (t := faureCorrectionSites a (Nat.ne_of_gt ha) hd N))
  have hsparse := tensorSparseGridNodes_card_le_sharp (N := N) (by omega : 1 ≤ d)
  have hcorrection := faureCorrectionSites_card_le (N := N) ha hd hDim
  have hunionReal : ((faureCorrectedGridSites a (Nat.ne_of_gt ha) hd N).card : ℝ) ≤
      ((tensorSparseGridNodes d N).card : ℝ) +
        ((faureCorrectionSites a (Nat.ne_of_gt ha) hd N).card : ℝ) := by
    exact_mod_cast hunion
  calc
    _ ≤ _ := hunionReal
    _ ≤ _ := add_le_add (by exact_mod_cast hsparse) hcorrection

end SparseGridCertificate
