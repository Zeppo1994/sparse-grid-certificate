import SparseGridCertificate.HaarAnalysisAxisBandPreserve

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

/-- Successively apply the actual pointwise coordinate Haar cells. -/
def torusAxesHaarCellValue {d : ℕ} (is : List (Fin (d + 1)))
    (j : Fin (d + 1) → ℕ) (g : UnitAddTorus (Fin (d + 1)) → ℂ) :
    UnitAddTorus (Fin (d + 1)) → ℂ :=
  is.foldr (fun i h => torusAxisHaarCellValue i (j i) h) g

/-- The product of one-dimensional Haar/Fourier interaction factors. -/
def torusAxesHaarFactor {d : ℕ} (is : List (Fin (d + 1)))
    (j k : Fin (d + 1) → ℕ) (M : ℕ) : ℝ≥0∞ :=
  (is.map (fun i => haarCellMaximalConstant M * haarBandFactor (j i) (k i))).prod

theorem measurable_torusAxesHaarCellValue {d : ℕ} (is : List (Fin (d + 1)))
    (j : Fin (d + 1) → ℕ) {g : UnitAddTorus (Fin (d + 1)) → ℂ} (hg : Measurable g) :
    Measurable (torusAxesHaarCellValue is j g) := by
  induction is with
  | nil => exact hg
  | cons i is ih => exact torusAxisHaarCellValue_measurable i (j i) ih

theorem norm_torusAxesHaarCellValue_le {d : ℕ} (is : List (Fin (d + 1)))
    (j : Fin (d + 1) → ℕ) (g : UnitAddTorus (Fin (d + 1)) → ℂ)
    (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) (x : UnitAddTorus (Fin (d + 1))) :
    ‖torusAxesHaarCellValue is j g x‖ ≤ (2 : ℝ) ^ is.length * B := by
  induction is generalizing x with
  | nil => simpa [torusAxesHaarCellValue] using hB x
  | cons i is ih =>
    change ‖torusAxisHaarCellValue i (j i) (torusAxesHaarCellValue is j g) x‖ ≤ _
    simpa [List.length_cons, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      norm_torusAxisHaarCellValue_le i (j i) (torusAxesHaarCellValue is j g)
        ((2 : ℝ) ^ is.length * B) ih x

theorem TorusHasAxisBand.torusAxesHaarCellValue {d : ℕ} {i : Fin (d + 1)}
    (is : List (Fin (d + 1))) (hi : i ∉ is) (j : Fin (d + 1) → ℕ)
    {k : ℕ} {g : UnitAddTorus (Fin (d + 1)) → ℂ} (hg : Measurable g)
    (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) (hband : TorusHasAxisBand i k g) :
    TorusHasAxisBand i k (torusAxesHaarCellValue is j g) := by
  induction is with
  | nil => exact hband
  | cons a is ih =>
    have hai : i ≠ a := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have his : i ∉ is := fun h => hi (List.mem_cons_of_mem _ h)
    exact (ih his).torusAxisHaarCellValue hai (j a) (measurable_torusAxesHaarCellValue is j hg)
      ((2 : ℝ) ^ is.length * B) (norm_torusAxesHaarCellValue_le is j g B hB)

private theorem torusAxisMax_mono {d : ℕ} (i : Fin (d + 1))
    {G H : UnitAddTorus (Fin (d + 1)) → ℝ≥0∞} (h : ∀ x, G x ≤ H x) (x : UnitAddTorus (Fin (d + 1))) :
    torusAxisMax i G x ≤ torusAxisMax i H x := by
  unfold torusAxisMax torusCoordinateMax rationalIntervalMax
  apply iSup_mono
  intro a
  apply iSup_mono
  intro b
  apply Set.indicator_le_indicator
  exact mul_le_mul_right (lintegral_mono fun y => h _) _

private theorem haarBandFactor_ne_top' (j k : ℕ) : haarBandFactor j k ≠ ∞ := by
  unfold haarBandFactor
  split_ifs
  · exact ENNReal.dyadicWeight_ne_top _ _
  · simp

theorem torusAxesHaarFactor_ne_top {d : ℕ} (is : List (Fin (d + 1)))
    (j k : Fin (d + 1) → ℕ) {M : ℕ} (hM : 1 < M) : torusAxesHaarFactor is j k M ≠ ∞ := by
  induction is with
  | nil => simp [torusAxesHaarFactor]
  | cons i is ih =>
    simpa [torusAxesHaarFactor] using ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (haarCellMaximalConstant_ne_top hM) (haarBandFactor_ne_top' _ _)) ih

/-- The full product of coordinate Haar cells obeys the tensor product of
sharp no-growth/one-power kernels, dominated by iterated ordinary maxima. -/
theorem enorm_torusAxesHaarCellValue_le_axesMax {d : ℕ} (is : List (Fin (d + 1))) (his : is.Nodup)
    (j k : Fin (d + 1) → ℕ) (M : ℕ) (hM : 1 < M)
    (g : UnitAddTorus (Fin (d + 1)) → ℂ) (hg : Measurable g)
    (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B)
    (hband : ∀ i ∈ is, TorusHasAxisBand i (k i) g) (x : UnitAddTorus (Fin (d + 1))) :
    ‖torusAxesHaarCellValue is j g x‖ₑ ≤
      torusAxesHaarFactor is j k M * torusAxesMax is (fun x => ‖g x‖ₑ) x := by
  induction is generalizing x with
  | nil => simp [torusAxesHaarCellValue, torusAxesHaarFactor, torusAxesMax]
  | cons i is ih =>
    have hi : i ∉ is := (List.nodup_cons.mp his).1
    have htail : is.Nodup := (List.nodup_cons.mp his).2
    have hbandTail : ∀ a ∈ is, TorusHasAxisBand a (k a) g := fun a ha => hband a (List.mem_cons_of_mem _ ha)
    have hiBand := (hband i (by simp)).torusAxesHaarCellValue is hi j hg B hB
    have h := enorm_torusAxisHaarCellValue_le_maximalKernel i (j i) (k i) M hM
      (torusAxesHaarCellValue is j g) (measurable_torusAxesHaarCellValue is j hg) hiBand x
    have hmono := torusAxisMax_mono i
      (fun z => ih htail hbandTail z) x
    rw [torusAxisMax_const_mul i (torusAxesHaarFactor_ne_top is j k hM)] at hmono
    change ‖torusAxisHaarCellValue i (j i) (torusAxesHaarCellValue is j g) x‖ₑ ≤ _
    refine h.trans ((mul_le_mul_right hmono _).trans_eq ?_)
    simp only [torusAxesHaarFactor, List.map_cons, List.prod_cons, torusAxesMax, List.foldr_cons]
    ring

/-- The pointwise iterated cells represent the genuine folded Lp tensor
Haar projection almost everywhere. -/
theorem torusTensorHaarProjection_ae_cells {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (is : List (Fin (d + 1))) (j : Fin (d + 1) → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    {g : UnitAddTorus (Fin (d + 1)) → ℂ} (hg : Measurable g) (hfg : f =ᵐ[volume] g) :
    torusTensorHaarProjection hp is j f =ᵐ[volume] torusAxesHaarCellValue is j g := by
  induction is with
  | nil => simpa [torusTensorHaarProjection, torusAxesHaarCellValue] using hfg
  | cons i is ih =>
    exact torusAxisHaarProjection_ae_cellValue hp i (j i) _ (measurable_torusAxesHaarCellValue is j hg) ih

end
end SparseGridCertificate
