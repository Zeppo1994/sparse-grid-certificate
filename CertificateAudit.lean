import SparseGridCertificate
import Lean.Util.CollectAxioms

open Lean Elab Command MeasureTheory SparseGridCertificate

example (m n : ℕ) (h : m ≤ n) :
    2 * (tileLength 2 m n - 1) ≤ n - m ∧
    n - m ≤ 6 * tileLength 2 m n - 1 ∧
    (m / tileLength 2 m n + 1) * tileLength 2 m n - 1 ≤
      (n / tileLength 2 m n) * tileLength 2 m n :=
  whitney_tile_bounds_two m n h

example (d m n : ℕ) (h : m ≤ n) :
    ∃! tile : WhitneyTile,
      (∃ x y : ℕ, x ≤ y ∧ tile = tileOf d x y) ∧ tile.Contains m n :=
  whitney_tile_partition d m n h

-- The worked planar block example in Section 3.3.
example :
    pivotCutoffs 2 9 1 = {10, 12, 14} ∧
    (Finset.range 10).filter (fun u => pivotCutoff 2 9 1 u = 10) = Finset.range 6 ∧
    (Finset.range 10).filter (fun u => pivotCutoff 2 9 1 u = 12) = {6, 7} ∧
    (Finset.range 10).filter (fun u => pivotCutoff 2 9 1 u = 14) = {8, 9} := by
  decide

example {d N : ℕ} {u v : Fin d → ℕ} (h : ∀ i, u i ≤ v i)
    (hfar : IsFarPair N u v) : (∑ i, u i) ≤ N :=
  hfar.haar_sum_le h

example {a c b : ℕ} (left : Fin a → Bool) (right : Fin b → Bool) :
    Nat.card {word : Fin (a + c + b) → Bool // hammersleyCell word = (left, right)} = 2 ^ c :=
  hammersley_cell_card left right

example (r : ℝ) (hr : 1 / 2 < r) :
    Summable (fun j : ℕ => (2 : ℝ) ^ (-r * (overResolution j : ℝ) + (j : ℝ) / 2)) :=
  summable_overResolution_error r hr

example (N : ℕ) :
    ((correctedNodes2 N).card : ℝ) ≤
      (1 + 192 * planarCostSeries) * (N + 1) * (2 : ℝ) ^ N :=
  correctedNodes2_card_le N

example (N : ℕ) (f g : UnitAddTorus (Fin 2) → ℂ)
    (h : ∀ x ∈ correctedNodes2 N, f x = g x) :
    blendedSparseGrid2 N f = blendedSparseGrid2 N g :=
  blendedSparseGrid2_eq_of_eqOn_nodes N f g h

open scoped ENNReal TorusHaar Topology

example {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C correctedSparseGrid2 :=
  planarHaarRecovery hp hr hr₁

example {r : ℝ} (hr : 1 / 2 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt 2 r C blendedSparseGrid2 :=
  planarBlendedHilbertRecovery hr

example {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    PlanarOptimalSamplingRate p r := planarHaarOptimalSamplingRate hp hr hr₁

example {r : ℝ} (hr : 1 / 2 < r) : PlanarOptimalSamplingRate 2 r :=
  planarHilbertOptimalSamplingRate hr

example {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    TensorOptimalSamplingRate d p r := tensorHaarOptimalSamplingRate hd hp hr hr₁

example {d N : ℕ} (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (hx : x ∈ tensorSparseGridNodes d N) : trigSparseGrid N f x = f x :=
  trigSparseGrid_apply_tensorSparseGridNode f x hx

example {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C blendedSparseGrid2 :=
  planarBlendedRecovery hp hr

example {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    PlanarOptimalSamplingRate p r := planarBlendedOptimalSamplingRate hp hr

example {d : ℕ} {p r s : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (hs : 0 < s) (hsr : s < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ TrigResidualBoundAt (d := d + 1) p r s C trigSparseGrid :=
  tensorTrigResidual hp hr hs hsr

example {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a)
    {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C (faureSharedHaar ha.ne' hda) :=
  faureSharedHaarRecovery hd ha hda hp hr hr₁

example {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a)
    {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C (faureSharedBlended ha.ne' hda) :=
  faureSharedBlendedRecovery hd ha hda hp hr

example {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    TensorOptimalSamplingRate d p r := faureSharedOptimalSamplingRate hd hp hr

example {d : ℕ} {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p)
    (hr : max p⁻¹ (1 / 2) < r) (f : UnitAddTorus (Fin d) → ℂ) (hf : InMixedSobolev p r f) :
    ∃! g : C(UnitAddTorus (Fin d), ℂ), (⇑g) =ᵐ[volume] f :=
  existsUnique_continuousRepresentative_of_inMixedSobolev hp hr f hf

example {d N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) :
    torusHyperbolicHaarProjection hp N (tensorSparseInterpolantLp N f) = tensorSparseInterpolantLp N f :=
  torusHyperbolicHaarProjection_fixes_sparseInterpolant hp N f

example {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ) (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      ‖f - torusHyperbolicHaarProjection hp N f‖ₑ ≤ C * ‖f‖ₑ :=
  exists_torusHyperbolicHaarProjection_tail_Lp hp1 hp

example {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Fin (d + 1) → ℝ)
      (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ),
      (∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i) →
      ∀ x : UnitAddTorus (Fin (d + 1)),
        torusProductPeetreAtBandwidth b σ⁻¹ (fun z => ‖torusFinitePolynomial S c z‖ₑ) x ^ σ ≤
          C * torusStrongMax (fun z => ‖torusFinitePolynomial S c z‖ₑ ^ σ) x :=
  torusPolynomial_productPeetreAtBandwidth_endpoint (inv_nonneg.mpr hσ.le) hσ
    (by rw [inv_mul_cancel₀ hσ.ne'])

example :
    manuscriptSparseGridRules 1 = hammersleySparseGridRules := by
  simp [manuscriptSparseGridRules]

example {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) :
    let R := manuscriptSparseGridRules d
    (∃ C : ℕ, 0 < C ∧ ∀ N,
      (R.sites N).card ≤ C * (N + 1) ^ d * 2 ^ N ∧
        ∀ x ∈ R.sites N, ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k) ∧
    (r < 1 → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C R.haarApply) ∧
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C R.blendedApply) ∧
    TensorOptimalSamplingRate d p r :=
  manuscriptSparseGridRecovery hd hp hr

example {d : ℕ} {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ)
      (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      mixedSobolevNorm p r f ≠ ∞ →
        ‖f - torusHyperbolicHaarProjection ENNReal.ofReal_ne_top N f‖ₑ ≤
          C * recoveryDecay r N * mixedSobolevNorm p r f :=
  exists_torusHyperbolicHaarProjection_mixedSobolev_bound hp hr hr₁

example {n a b : ℕ} (m : Fin 2 → ℕ) (T : DyadicTable (![m 0 + a, m 1 + b]))
    (x : UnitAddTorus (Fin 2)) (hn : n < a + b) :
    let g := dyadicTableFunction T
    ‖hammersleyDyadicCellAverage m n g x - tensorCellAverage m g x‖ ≤
      2 * (2 : ℝ) ^ (a + b - n) * dyadicCellPowerMean m g 1 x := by
  simpa using (hammersleyDyadicCellAverage_stepTable (n := n) m T x).2 hn (σ := 1) le_rfl

example {d : ℕ} {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : p⁻¹ < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : UnitAddTorus (Fin d) → ℂ), InMixedSobolev p r f →
      ∃! g : C(UnitAddTorus (Fin d), ℂ), (⇑g) =ᵐ[volume] f ∧ ‖g‖ₑ ≤ C * mixedSobolevNorm p r f :=
  exists_continuousEmbedding hp hr

example {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧ ∀ f : Lp ℂ (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin (d + 1)))),
      mixedSobolevNorm p 0 f ≤ C * ‖f‖ₑ ∧ ‖f‖ₑ ≤ D * mixedSobolevNorm p 0 f :=
  exists_mixedSobolevNorm_zero_equivalence hp

example {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    mixedSobolevNorm p r f < ∞ ↔ ∃! g : Lp ℂ (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin (d + 1)))), IsMixedFractionalDerivative r f g :=
  mixedSobolevNorm_finite_iff_existsUnique_mixedFractionalDerivative hp r f

example {d : ℕ} {p r : ℝ} (hp : 0 < p) (hr : p⁻¹ < r) (f : C(UnitAddTorus (Fin d), ℂ))
    (hf : trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (N : ℕ) (x : UnitAddTorus (Fin d)) :
    f x - tensorSparseInterpolant d N f x =
      ∑' v : {v : Fin d → ℕ // N < ∑ i, v i},
        ∑ u ∈ tensorHaarLevelsBelow v.val,
          tensorHaarTableComponent u v.val (tensorSamplingPieceTable v.val f) x :=
  tensorSparseResidual_eq_tensorHaarPairTail hp hr f hf N x

example {d : ℕ} {p r : ℝ} (hp : 0 < p) (hr : p⁻¹ < r) (f : C(UnitAddTorus (Fin d), ℂ))
    (hf : trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (N : ℕ) (x : UnitAddTorus (Fin d)) :
    f x - tensorSparseInterpolant d N f x =
      ∑' w : TensorHaarTailPair d N, tensorSamplingHaarTableComponent w.toPair f x :=
  tensorSparseResidual_eq_dependentHaarPairTail hp hr f hf N x

example {d : ℕ} {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (f : C(UnitAddTorus (Fin (d + 1)), ℂ)) (hf : InMixedSobolev p r f)
    (N : ℕ) (x : UnitAddTorus (Fin (d + 1))) :
    f x - trigSparseGrid N f x =
      ∑' v : {v : Fin (d + 1) → ℕ // N < ∑ i, v i},
        trigTensorDifference v.val f x :=
  trigSparseGrid_residual_eq_tsum hp hr f hf N x

example {d : ℕ} {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (f : C(UnitAddTorus (Fin (d + 1)), ℂ)) (hf : InMixedSobolev p r f) (N : ℕ) :
    Filter.Tendsto (fun J : Finset {v : Fin (d + 1) → ℕ // N < ∑ i, v i} =>
      mixedSobolevNorm p r ((⇑f - trigSparseGrid N f) -
        fun x => ∑ v ∈ J, trigTensorDifference v.val f x)) Filter.atTop (𝓝 0) :=
  tendsto_trigSparseGrid_tail_mixedSobolevNorm hp hr f hf N

example (N : ℕ) :
    ((diagonalCorrectedNodes2 N).card : ℝ) ≤
      (1 + 192 * (Nat.log 2 (N + 1) + 1)) * (N + 1 : ℝ) * (2 : ℝ) ^ N :=
  diagonalCorrectedNodes2_card_le N

example {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C (manuscriptSmoothApply (d := d)) :=
  manuscriptSmoothRecovery hd hp hr

example {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    mixedSobolevNorm p r f < ∞ ↔ ∃! g : Lp ℂ (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin (d + 1)))), IsMixedBesselDerivative r f g :=
  mixedSobolevNorm_finite_iff_existsUnique_mixedBesselDerivative hp r f

example (d N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (torusHyperbolicHaarProjection (d := d) hp N).toLinearMap.rank =
      ((tensorSparseGridNodes (d + 1) N).card : Cardinal) :=
  rank_torusHyperbolicHaarProjection d N p hp

example {N : ℕ} {x : UnitAddTorus (Fin 2)} (hx : x ∈ diagonalCorrectedNodes2 N) :
    ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k :=
  diagonalCorrectedNodes2_isDyadic hx

example {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : Lp ℂ (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin (d + 1)))), mixedBesovNorm p⁻¹ q f < ∞ →
        ∃! g : C(UnitAddTorus (Fin (d + 1)), ℂ),
          (⇑g) =ᵐ[volume] f ∧ ‖g‖ₑ ≤ C * mixedBesovNorm p⁻¹ q f :=
  exists_mixedBesov_continuousEmbedding hp hq0 hq

example {d N : ℕ} {r : ℝ} (hr : 0 < r) {x : UnitAddTorus (Fin d)}
    (hx : x ∈ tensorSparseGridNodes d N) : shiftedWeierstrassTail r N x = 0 :=
  shiftedWeierstrassTail_eq_zero_on_sparseGrid hr hx

example {d N : ℕ} {r : ℝ} (hr : 0 < r) :
    (∫ x, shiftedWeierstrassTail (d := d) r N x) =
      ∑' j : {j : Fin d → ℕ // (∀ i, 0 < j i) ∧ N < ∑ i, j i},
        ((2 : ℝ) ^ (-r * (∑ i, j.val i : ℕ)) : ℝ) * ((1 / 2 : ℂ) ^ d) :=
  integral_shiftedWeierstrassTail hr

example (d : ℕ) {r : ℝ} (hr : 0 < r) :
    mixedSobolevNorm 2 r (shiftedWeierstrassProduct (d + 1) r) = ∞ :=
  mixedSobolevNorm_shiftedWeierstrassProduct_at_endpoint d hr

example {d : ℕ} {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    mixedSobolevNorm 2 s (shiftedWeierstrassProduct d r) < ∞ :=
  mixedSobolevNorm_shiftedWeierstrassProduct_lt_top hs hsr

example {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    mixedSobolevNorm 2 s (weierstrassCosine r) < ∞ :=
  mixedSobolevNorm_weierstrassCosine_lt_top hs hsr

example {r : ℝ} (hr : 3 / 2 ≤ r) (x : UnitAddCircle) :
    ‖∑' j : ℕ, (((2 : ℝ) ^ (-r * (49 + j : ℕ)) : ℝ) : ℂ) *
      shiftedWeierstrassAtom (49 + j) x‖ₑ ≤ (2 : ℝ≥0∞) ^ (-71 : ℝ) :=
  shiftedWeierstrass_univariate_tail48_le hr x

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (declName, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? declName | continue
    let some origin := env.allImportedModuleNames[idx.toNat]? | continue
    if [`SparseGridCertificate, `TauCeti, `FunctionSpaces, `ApproximationSpaces, `HarmonicAnalysis, `BanachProbability].any
        (fun originPrefix => Name.isPrefixOf originPrefix origin) then
      for axiomName in ← collectAxioms declName do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {declName}"
      checked := checked + 1
  unless checked > 0 do
    throwError "No certificate declarations were audited"
  logInfo m!"PASS: {checked} declarations use only foundational axioms."
