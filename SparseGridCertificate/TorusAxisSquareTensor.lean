import SparseGridCertificate.HaarAnalysisAxisSquare

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev P (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- A rectangular array of levels, indexed by positions in a list of axes. -/
def HaarLevelTuple (N : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin (N + 1) × HaarLevelTuple N n

instance (N n : ℕ) : Fintype (HaarLevelTuple N n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih => change Fintype (Fin (N + 1) × HaarLevelTuple N n); infer_instance

/-- Read an axis-indexed level function in the order of an axis list. -/
def haarLevelTupleOfAxes {d : ℕ} (N : ℕ) : (axes : List (Fin (d + 1))) →
    (Fin (d + 1) → Fin (N + 1)) → HaarLevelTuple N axes.length
  | [], _ => PUnit.unit
  | i :: axes, levels => (levels i, haarLevelTupleOfAxes N axes levels)

private theorem haarLevelTuple_card (N n : ℕ) : Fintype.card (HaarLevelTuple N n) = (N + 1) ^ n := by
  induction n with
  | zero => simp [HaarLevelTuple]
  | succ n ih => simp [HaarLevelTuple, ih, pow_succ, mul_comm]

private theorem haarLevelTupleOfAxes_eq_of_mem {d N : ℕ}
    (axes : List (Fin (d + 1))) (u v : Fin (d + 1) → Fin (N + 1))
    (h : haarLevelTupleOfAxes N axes u = haarLevelTupleOfAxes N axes v)
    (i : Fin (d + 1)) (hi : i ∈ axes) : u i = v i := by
  induction axes with
  | nil => simp at hi
  | cons a axes ih =>
    change (u a, haarLevelTupleOfAxes N axes u) = (v a, haarLevelTupleOfAxes N axes v) at h
    have h' := Prod.mk.inj h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h'.1
    · exact ih h'.2 hi

/-- On the list of all axes, positional level tuples are in bijection with
axis-indexed rectangular level vectors. -/
noncomputable def haarFullLevelEquiv {d : ℕ} (N : ℕ) :
    (Fin (d + 1) → Fin (N + 1)) ≃ HaarLevelTuple N (List.finRange (d + 1)).length := by
  apply Equiv.ofBijective (haarLevelTupleOfAxes N (List.finRange (d + 1)))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v h
    funext i
    exact haarLevelTupleOfAxes_eq_of_mem (List.finRange (d + 1)) u v h i (List.mem_finRange i)
  · simp [haarLevelTuple_card]

/-- The rectangular finite set of all axis-level vectors below a cutoff. -/
def torusHaarLevelRectangle (d N : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  Fintype.piFinset (fun _ => Finset.range (N + 1))

@[simp] theorem mem_torusHaarLevelRectangle (d N : ℕ) (u : Fin (d + 1) → ℕ) :
    u ∈ torusHaarLevelRectangle d N ↔ ∀ i, u i ≤ N := by
  simp [torusHaarLevelRectangle, Fintype.mem_piFinset]

/-- The rectangle sum agrees exactly with the corresponding finite-type sum. -/
theorem sum_torusHaarLevelRectangle {d N : ℕ} {A : Type*} [AddCommMonoid A]
    (F : (Fin (d + 1) → ℕ) → A) :
    (∑ levels : Fin (d + 1) → Fin (N + 1), F (fun i => (levels i).val)) =
      ∑ levels ∈ torusHaarLevelRectangle d N, F levels := by
  classical
  apply Finset.sum_bij (fun levels _ i => (levels i).val)
  · intro levels hlevels
    exact (mem_torusHaarLevelRectangle d N _).2 (fun i => Nat.lt_succ_iff.mp (levels i).isLt)
  · intro a ha b hb hab
    funext i
    exact Fin.ext (congrFun hab i)
  · intro levels hlevels
    have hl := (mem_torusHaarLevelRectangle d N levels).1 hlevels
    refine ⟨fun i => ⟨levels i, Nat.lt_succ_of_le (hl i)⟩, Finset.mem_univ _, ?_⟩
    rfl
  · intro levels hlevels
    rfl

section
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Compose axis operators using the levels assigned to successive axes. -/
noncomputable def torusListAxisProjection (B : Fin (d + 1) → ℕ → P d p →L[ℂ] P d p)
    (N : ℕ) : (axes : List (Fin (d + 1))) → HaarLevelTuple N axes.length → P d p →L[ℂ] P d p
  | [], _ => ContinuousLinearMap.id ℂ _
  | i :: axes, levels => (B i levels.1.val).comp (torusListAxisProjection B N axes levels.2)

theorem torusListAxisProjection_eq_fold (B : Fin (d + 1) → ℕ → P d p →L[ℂ] P d p)
    (N : ℕ) (axes : List (Fin (d + 1))) (k : Fin (d + 1) → Fin (N + 1)) :
    torusListAxisProjection B N axes (haarLevelTupleOfAxes N axes k) =
      axes.foldr (fun i A => (B i (k i).val).comp A) (ContinuousLinearMap.id ℂ _) := by
  induction axes with
  | nil => rfl
  | cons i axes ih =>
    change (B i (k i).val).comp (torusListAxisProjection B N axes (haarLevelTupleOfAxes N axes k)) =
      (B i (k i).val).comp _
    rw [ih]

/-- The finite vector square estimate in each coordinate yields a tensor
square estimate, with one constant per axis. -/
theorem eLpNorm_torusListAxisSquare_le (B : Fin (d + 1) → ℕ → P d p →L[ℂ] P d p)
    (C : ℝ≥0∞) (N : ℕ) (axes : List (Fin (d + 1)))
    (hB : ∀ (i : Fin (d + 1)) (n : ℕ) (u : Fin n → P d p),
      eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ∑ j : Fin (N + 1),
        ‖B i j.val (u l) x‖ ^ 2)) p volume ≤
      C * eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ‖u l x‖ ^ 2)) p volume)
    (f : P d p) :
    eLpNorm (fun x => Real.sqrt (∑ levels : HaarLevelTuple N axes.length,
      ‖torusListAxisProjection B N axes levels f x‖ ^ 2)) p volume ≤
        C ^ axes.length * ‖f‖ₑ := by
  induction axes with
  | nil =>
    simp only [List.length_nil, HaarLevelTuple, torusListAxisProjection,
      Fintype.sum_unique, ContinuousLinearMap.id_apply, Real.sqrt_sq_eq_abs, abs_norm, pow_zero, one_mul]
    rw [eLpNorm_norm _ (Lp.aestronglyMeasurable f), Lp.eNorm_def]
  | cons i axes ih =>
    let T := HaarLevelTuple N axes.length
    let n := Fintype.card T
    let e : Fin n ≃ T := (Fintype.equivFin T).symm
    let u (l : Fin n) := torusListAxisProjection B N axes (e l) f
    have H := hB i n u
    have hsum (x : X d) :
        (∑ levels : HaarLevelTuple N (i :: axes).length,
          ‖torusListAxisProjection B N (i :: axes) levels f x‖ ^ 2) =
        ∑ l : Fin n, ∑ j : Fin (N + 1), ‖B i j.val (u l) x‖ ^ 2 := by
      change (∑ levels : Fin (N + 1) × T,
        ‖B i levels.1.val (torusListAxisProjection B N axes levels.2 f) x‖ ^ 2) = _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact (e.sum_comp (fun levels : T => ∑ j : Fin (N + 1),
        ‖B i j.val (torusListAxisProjection B N axes levels f) x‖ ^ 2)).symm
    have htail (x : X d) :
        (∑ l : Fin n, ‖u l x‖ ^ 2) =
          ∑ levels : T, ‖torusListAxisProjection B N axes levels f x‖ ^ 2 :=
      e.sum_comp (fun levels : T => ‖torusListAxisProjection B N axes levels f x‖ ^ 2)
    simp_rw [← hsum, htail] at H
    exact H.trans ((mul_le_mul_right ih _).trans_eq (by simp only [List.length_cons, pow_succ']; ring))

/-- The same estimate in the coordinates of the rectangular tensor. -/
theorem eLpNorm_torusTensorAxisSquare_le (B : Fin (d + 1) → ℕ → P d p →L[ℂ] P d p)
    (C : ℝ≥0∞) (N : ℕ)
    (hB : ∀ (i : Fin (d + 1)) (n : ℕ) (u : Fin n → P d p),
      eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ∑ j : Fin (N + 1),
        ‖B i j.val (u l) x‖ ^ 2)) p volume ≤
      C * eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ‖u l x‖ ^ 2)) p volume)
    (f : P d p) :
    eLpNorm (fun x => Real.sqrt (∑ k : Fin (d + 1) → Fin (N + 1),
      ‖((List.finRange (d + 1)).foldr (fun i A => (B i (k i).val).comp A)
        (ContinuousLinearMap.id ℂ _)) f x‖ ^ 2)) p volume ≤ C ^ (d + 1) * ‖f‖ₑ := by
  let axes := List.finRange (d + 1)
  let e := haarFullLevelEquiv (d := d) N
  have he (x : X d) :
      (∑ k : Fin (d + 1) → Fin (N + 1),
        ‖(axes.foldr (fun i A => (B i (k i).val).comp A) (ContinuousLinearMap.id ℂ _)) f x‖ ^ 2) =
        ∑ k : HaarLevelTuple N axes.length, ‖torusListAxisProjection B N axes k f x‖ ^ 2 := by
    calc
      _ = ∑ k : Fin (d + 1) → Fin (N + 1), ‖torusListAxisProjection B N axes (e k) f x‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [show e k = haarLevelTupleOfAxes N axes k from rfl, torusListAxisProjection_eq_fold]
      _ = _ := e.sum_comp (fun k => ‖torusListAxisProjection B N axes k f x‖ ^ 2)
  have H := eLpNorm_torusListAxisSquare_le B C N axes hB f
  simp_rw [← he] at H
  simpa only [axes, List.length_finRange] using H

omit [Fact (1 ≤ p)] in
/-- Monotone convergence upgrades square bounds on exhausting rectangular
level sets to the full countable square function. -/
theorem eLpNorm_torusSquare_tsum_le_of_rectangles (u : (Fin (d + 1) → ℕ) → X d → ℂ)
    (hu : ∀ k, AEStronglyMeasurable (u k) volume) {A : ℝ≥0∞}
    (hfinite : ∀ N : ℕ, eLpNorm (fun x => Real.sqrt
      (∑ levels : Fin (d + 1) → Fin (N + 1), ‖u (fun i => (levels i).val) x‖ ^ 2)) p volume ≤ A) :
    eLpNorm (fun x => (∑' k : Fin (d + 1) → ℕ, ‖u k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤ A := by
  let s : ℕ → Finset (Fin (d + 1) → ℕ) := torusHaarLevelRectangle d
  have hs : ∀ t : Finset (Fin (d + 1) → ℕ), ∃ N, t ⊆ s N := by
    intro t
    refine ⟨t.sup (fun u => Finset.univ.sup u), ?_⟩
    intro u hu
    apply (mem_torusHaarLevelRectangle d _ u).2
    intro i
    exact (Finset.le_sup (f := u) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun u => Finset.univ.sup u) hu)
  have hmono : Monotone s := by
    intro a b hab u hu
    apply (mem_torusHaarLevelRectangle d b u).2
    intro i
    exact ((mem_torusHaarLevelRectangle d a u).1 hu i).trans hab
  simp_rw [tsum_eq_iSup_sum' s hs, ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm
    (f := fun N x => (∑ k ∈ s N,
      ‖u k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
    (fun N => (Finset.aemeasurable_fun_sum _ fun k _ => (hu k).eNorm.pow_const 2).pow_const _)
    (.of_forall fun x a b hab => ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (hmono hab)) (by norm_num))]
  apply iSup_le
  intro N
  have he (x : UnitAddTorus (Fin (d + 1))) :
      (∑ k ∈ s N, ‖u k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
        ENNReal.ofReal (Real.sqrt (∑ levels : Fin (d + 1) → Fin (N + 1),
          ‖u (fun i => (levels i).val) x‖ ^ 2)) := by
    rw [← sum_torusHaarLevelRectangle]
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
    simp [Real.sqrt_eq_rpow, one_div]
  simp_rw [he]
  rw [show (fun x => ENNReal.ofReal (Real.sqrt (∑ levels : Fin (d + 1) → Fin (N + 1),
      ‖u (fun i => (levels i).val) x‖ ^ 2))) =
    ENNReal.ofReal ∘ (fun x => Real.sqrt (∑ levels : Fin (d + 1) → Fin (N + 1),
      ‖u (fun i => (levels i).val) x‖ ^ 2)) from rfl,
    eLpNorm_ofReal _ (.of_forall fun _ => Real.sqrt_nonneg _)]
  exact hfinite N

end
end SparseGridCertificate
