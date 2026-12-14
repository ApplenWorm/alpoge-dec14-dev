module
public import P.M95141

@[expose] public section

namespace w387988

open Matrix Finset

private noncomputable def w095569 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

private def w051309 {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i => (v i : ℝ)

private def w408305 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) : Prop :=
  ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ w095569 B (w051309 v)

private lemma w407618 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℤ) :
    ∑ i, ∑ j, B i j * (v i : ℝ) * (v j : ℝ) = w095569 B (w051309 v) := by
  simp only [w095569, dotProduct, mulVec, w051309, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma w501118 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) :
    w095569 (U.map (Int.castRingHom ℝ) * B * (U.map (Int.castRingHom ℝ))ᵀ) (w051309 w) =
      w095569 B (w051309 (Uᵀ *ᵥ w)) := by
  have hw : w051309 (Uᵀ *ᵥ w) = (U.map (Int.castRingHom ℝ))ᵀ *ᵥ w051309 w := by
    funext i
    rw [show w051309 w = ⇑(Int.castRingHom ℝ) ∘ w from rfl]
    simpa [w051309, transpose_map] using RingHom.map_mulVec (Int.castRingHom ℝ) Uᵀ w i
  rw [hw, w095569, w095569, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

private lemma w718506 {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℤ) (l : Fin k) :
    (V * U) l = Uᵀ *ᵥ V l := by
  funext m
  simp only [mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma w871516 {k : ℕ} (U : GL (Fin k) ℤ) {w : Fin k → ℤ} (hw : w ≠ 0) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w ≠ 0 := by
  intro h
  apply hw
  have h1 : ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one, one_mulVec]
  rw [← h1, h, mulVec_zero]

private lemma w363048 {k : ℕ} (U : GL (Fin k) ℤ) (v : Fin k → ℤ) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      (((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    transpose_one, one_mulVec]

private lemma w840504 {k : ℕ} (U : GL (Fin k) ℤ) :
    ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) = 1 := by
  have h : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (isUnit_iff_isUnit_det _).mp U.isUnit
  rcases Int.isUnit_iff.mp h with h | h <;> simp [h]

private noncomputable def w820708 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ) * B *
    ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ))ᵀ

private lemma w653498 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℤ) :
    w095569 (w820708 U B) (w051309 w) =
      w095569 B (w051309 ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w)) :=
  w501118 B U w

private lemma w762921 {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (U : GL (Fin k) ℤ)
    (hB : B.IsSymm) (hμ : w408305 B μ) :
    (w820708 U B).IsSymm ∧ (w820708 U B).det = B.det ∧ w408305 (w820708 U B) μ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [w820708, IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  · have hd : ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ)).det =
        ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) := (RingHom.map_det _ _).symm
    simp only [w820708, det_mul, det_transpose, hd]
    linear_combination B.det * w840504 U
  · intro w hw
    rw [w653498]
    exact hμ _ (w871516 U hw)

private def w734991 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => B 0 j.succ

private noncomputable def w400324 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i.succ j.succ - B 0 i.succ * B 0 j.succ / B 0 0

private lemma w300034 {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    w051309 (Fin.cons x y : Fin (n + 1) → ℤ) = Fin.cons (x : ℝ) (w051309 y) := by
  funext i
  cases i using Fin.cases <;> rfl

private lemma w495347 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsSymm)
    (h0 : B 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    w095569 B (Fin.cons x y) =
      B 0 0 * (x + w734991 B ⬝ᵥ y / B 0 0) ^ 2 + w095569 (w400324 B) y := by
  have hsym : ∀ i : Fin n, B i.succ 0 = B 0 i.succ := fun i => hB.apply 0 i.succ
  have key : w095569 (w400324 B) y =
      ∑ i, y i * ∑ j, B i.succ j.succ * y j - (w734991 B ⬝ᵥ y) ^ 2 / B 0 0 := by
    have hsq : (w734991 B ⬝ᵥ y) ^ 2 / B 0 0 =
        ∑ i, y i * ∑ j, B 0 i.succ * B 0 j.succ / B 0 0 * y j := by
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [w734991]; ring
    rw [hsq, ← Finset.sum_sub_distrib, w095569, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    simp only [mulVec, dotProduct, w400324, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : w095569 B (Fin.cons x y) = B 0 0 * x ^ 2 + 2 * x * (w734991 B ⬝ᵥ y) +
      ∑ i, y i * ∑ j, B i.succ j.succ * y j := by
    simp only [w095569, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hsym, mul_add, Finset.sum_add_distrib, w734991]
    have h3 : ∑ i, y i * (B 0 i.succ * x) = x * ∑ i, B 0 i.succ * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    ring
  rw [e1, key]
  field_simp
  ring

private lemma w763310 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) (h0 : B 0 0 ≠ 0) : B.det = B 0 0 * (w400324 B).det := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => -(B i.succ 0 / B 0 0)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => B i j + c i * B 0 j
  have hA : A.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  rw [← hA, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by
    simp only [A, c, of_apply, Fin.cons_succ]
    field_simp
    ring
  have hs : A.submatrix Fin.succ Fin.succ = w400324 B := by
    ext i j
    simp only [A, c, w400324, submatrix_apply, of_apply, Fin.cons_succ, hB.apply 0 i.succ]
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs,
    Fin.val_zero, pow_zero, one_mul, A, c, of_apply, Fin.cons_zero]

private lemma w904943 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) : (w400324 B).IsSymm := by
  ext i j
  simp only [w400324, transpose_apply, of_apply, hB.apply i.succ j.succ]
  ring

private lemma w463687 (t : ℝ) : ((round (-t) : ℝ) + t) ^ 2 ≤ 1 / 4 := by
  have h2 := abs_sub_round (-t)
  rw [← abs_neg] at h2
  have h4 : |(round (-t) : ℝ) + t| ≤ 1 / 2 := by
    convert h2 using 2
    ring
  rw [← sq_abs]
  nlinarith [abs_nonneg ((round (-t) : ℝ) + t)]

private lemma w552733 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (h0 : 0 < B 0 0) (hμ : w408305 B μ) :
    w408305 (w400324 B) (μ - B 0 0 / 4) := by
  intro y hy
  have w573381 : (Fin.cons (round (-(w734991 B ⬝ᵥ w051309 y / B 0 0))) y : Fin (n + 1) → ℤ) ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa using congrFun h i.succ
  have h1 := hμ _ w573381
  rw [w300034, w495347 hB h0.ne'] at h1
  have h2 := w463687 (w734991 B ⬝ᵥ w051309 y / B 0 0)
  nlinarith

private lemma w585241 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    w095569 B (w051309 (Fin.cons 1 0 : Fin (n + 1) → ℤ)) = B 0 0 := by
  simp [w095569, dotProduct, mulVec, Fin.sum_univ_succ, w051309]

private lemma w294737 {n : ℕ} (v : Fin (n + 1) → ℤ) (w573381 : v ≠ 0) :
    ∃ (U : GL (Fin (n + 1)) ℤ) (g : ℤ), v = g • (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 := by
  classical
  obtain ⟨r, bM, bN, f, a, snf⟩ :=
    (Submodule.span ℤ {v}).smithNormalForm (Pi.basisFun ℤ (Fin (n + 1)))
  have hr : r ≤ 1 := by
    have h1 := Module.finrank_eq_card_basis bN
    have h2 := finrank_span_le_card (R := ℤ) ({v} : Set (Fin (n + 1) → ℤ))
    simp only [Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2
    omega
  have w974297 : v ∈ Submodule.span ℤ {v} := Submodule.subset_span rfl
  have hsum := congrArg Subtype.val (bN.sum_repr ⟨v, w974297⟩)
  obtain _ | _ | r := r
  · simp at hsum
    exact absurd hsum.symm w573381
  · rw [Fin.sum_univ_one, Submodule.coe_smul, snf, smul_smul] at hsum
    let bM' := bM.reindex (Equiv.swap 0 (f 0))
    let T := (Pi.basisFun ℤ (Fin (n + 1))).toMatrix bM'
    have hT : IsUnit T := by
      let _ := (Pi.basisFun ℤ (Fin (n + 1))).invertibleToMatrix bM'
      exact isUnit_of_invertible T
    have w421401 : IsUnit Tᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hT
    refine ⟨w421401.unit, bN.repr ⟨v, w974297⟩ 0 * a 0, hsum.symm.trans ?_⟩
    congr 1
    funext j
    simp [IsUnit.unit_spec, T, bM', Module.Basis.toMatrix_apply]
  · omega

private lemma w686911 {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Uᵀ *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℤ) = U 0 := by
  funext j
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

private lemma w948198 {n : ℕ} : (Fin.cons 1 0 : Fin (n + 1) → ℤ) ≠ 0 := fun h => by
  simpa using congrFun h 0

private lemma w033467 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (g : ℤ) (w : Fin k → ℤ) :
    w095569 B (w051309 (g • w)) = (g : ℝ) ^ 2 * w095569 B (w051309 w) := by
  have : w051309 (g • w) = (g : ℝ) • w051309 w := by
    funext i
    simp [w051309]
  rw [this, w095569, mulVec_smul, smul_dotProduct, dotProduct_smul, w095569]
  simp only [smul_eq_mul]
  ring

private lemma w712217 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : w408305 B μ) (v : Fin (n + 1) → ℤ) (w573381 : v ≠ 0) :
    ∃ U : GL (Fin (n + 1)) ℤ, (w820708 U B).IsSymm ∧ (w820708 U B).det = B.det ∧
      w408305 (w820708 U B) μ ∧ w820708 U B 0 0 ≤ w095569 B (w051309 v) := by
  obtain ⟨U, g, hg⟩ := w294737 v w573381
  obtain ⟨h1, h2, h3⟩ := w762921 U hB hμ
  refine ⟨U, h1, h2, h3, ?_⟩
  have w416294 : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 ≠ 0 := by
    intro h
    apply w573381
    rw [hg, h, smul_zero]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply w573381
    rw [hg, zero_smul]
  have w623877 : w820708 U B 0 0 =
      w095569 B (w051309 ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0)) := by
    rw [← w585241 (w820708 U B), w653498, w686911]
  have hpos := hμ _ w416294
  have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
    nlinarith [sq_abs (g : ℝ)]
  rw [w623877, hg, w033467]
  nlinarith

private lemma w129315 : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → w408305 B μ → ∀ c : ℝ, {v : Fin k → ℤ | w095569 B (w051309 v) ≤ c}.Finite
  | 0, _, _, _, _, _, _ => Set.toFinite _
  | n + 1, B, μ, hB, hμ0, hμ, c => by
    let S := {q : ℝ | ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ w095569 B (w051309 v) = q}
    have w901280 : S.Nonempty := ⟨_, Fin.cons 1 0, w948198, rfl⟩
    have w150316 : BddBelow S := ⟨μ, by rintro q ⟨v, w573381, rfl⟩; exact hμ v w573381⟩
    have hinf : μ ≤ sInf S := le_csInf w901280 (by rintro q ⟨v, w573381, rfl⟩; exact hμ v w573381)
    have w159613 : w408305 B (sInf S) := fun v w573381 => csInf_le w150316 ⟨v, w573381, rfl⟩
    obtain ⟨q, ⟨v, w573381, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt w901280 (show sInf S < 4 / 3 * sInf S by linarith)
    obtain ⟨U, h1, h2, h3, h4⟩ := w712217 hB (by linarith) w159613 v w573381
    have hm1 : sInf S ≤ w820708 U B 0 0 := by
      have := h3 _ w948198
      rwa [w585241] at this
    have hm0 : 0 < w820708 U B 0 0 := by linarith
    have hS := w552733 h1 hm0 h3
    have hY := w129315 n _ _ (w904943 h1) (by linarith) hS c
    have hfin : {w : Fin (n + 1) → ℤ | w095569 (w820708 U B) (w051309 w) ≤ c}.Finite := by
      refine (hY.biUnion fun y _ => (Set.finite_Icc
        (-⌈|w734991 (w820708 U B) ⬝ᵥ w051309 y / w820708 U B 0 0| + |c| / w820708 U B 0 0 + 1⌉)
        ⌈|w734991 (w820708 U B) ⬝ᵥ w051309 y / w820708 U B 0 0| + |c| / w820708 U B 0 0 + 1⌉).image
          fun x : ℤ => (Fin.cons x y : Fin (n + 1) → ℤ)).subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [← Fin.cons_self_tail w, w300034, w495347 h1 hm0.ne'] at hw
      generalize ht : w734991 (w820708 U B) ⬝ᵥ w051309 (Fin.tail w) / w820708 U B 0 0 = t at hw
      have w190203 : 0 ≤ w095569 (w400324 (w820708 U B)) (w051309 (Fin.tail w)) := by
        by_cases h0 : Fin.tail w = 0
        · have : w051309 (Fin.tail w) = 0 := by funext i; simp [w051309, h0]
          simp [this, w095569]
        · linarith [hS _ h0]
      have hsq : 0 ≤ w820708 U B 0 0 * ((w 0 : ℝ) + t) ^ 2 := by positivity
      refine Set.mem_biUnion (x := Fin.tail w) (by simp only [Set.mem_ofPred_eq]; linarith)
        ⟨w 0, ?_, Fin.cons_self_tail w⟩
      rw [ht]
      have hc : 0 ≤ |c| / w820708 U B 0 0 := div_nonneg (abs_nonneg c) hm0.le
      have hx : ((w 0 : ℝ) + t) ^ 2 ≤ |c| / w820708 U B 0 0 := by
        rw [le_div_iff₀ hm0]
        nlinarith [le_abs_self c]
      have hx2 : |(w 0 : ℝ) + t| ≤ |c| / w820708 U B 0 0 + 1 := by
        rcases le_or_gt (|(w 0 : ℝ) + t|) 1 with h | h
        · linarith
        · nlinarith [sq_abs ((w 0 : ℝ) + t)]
      have hx3 : |(w 0 : ℝ)| ≤ |t| + |c| / w820708 U B 0 0 + 1 := by
        have := abs_sub ((w 0 : ℝ) + t) t
        rw [add_sub_cancel_right] at this
        linarith
      have w501123 : ((|w 0| : ℤ) : ℝ) ≤ ((⌈|t| + |c| / w820708 U B 0 0 + 1⌉ : ℤ) : ℝ) := by
        rw [Int.cast_abs]
        exact hx3.trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast w501123)
    refine (hfin.image fun w => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ w).subset ?_
    intro v w573381
    refine ⟨((U⁻¹ : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ v, ?_,
      w363048 U v⟩
    simp only [Set.mem_ofPred_eq, w653498, w363048]
    exact w573381

private lemma w279149 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : w408305 B μ) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ w408305 B (w095569 B (w051309 v)) := by
  let e : Fin (n + 1) → ℤ := Fin.cons 1 0
  let s := {v : Fin (n + 1) → ℤ | v ≠ 0 ∧ w095569 B (w051309 v) ≤ w095569 B (w051309 e)}
  have hs : s.Finite := (w129315 _ B μ hB hμ0 hμ (w095569 B (w051309 e))).subset
    fun v w573381 => w573381.2
  obtain ⟨v, w573381, w159613⟩ := Set.exists_min_image s (fun v => w095569 B (w051309 v)) hs
    ⟨e, w948198, le_rfl⟩
  refine ⟨v, w573381.1, fun w hw => ?_⟩
  by_cases h : w095569 B (w051309 w) ≤ w095569 B (w051309 e)
  · exact w159613 w ⟨hw, h⟩
  · linarith [w573381.2]

private lemma w298232 (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [Nat.add_sub_cancel]
  rcases n with _ | p
  · rfl
  · rw [show (p + 1 + 1) * (p + 1) = (p + 1) * (p + 1 - 1) + 2 * (p + 1) by
      rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]

private lemma w669430 : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → w408305 B μ → ∃ U : GL (Fin k) ℤ,
      ∏ l, w095569 B (w051309 ((U : Matrix (Fin k) (Fin k) ℤ) l)) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * B.det
  | 0, B, _, _, _, _ => ⟨1, by simp⟩
  | n + 1, B, μ, hB, hμ0, hμ => by
    obtain ⟨v, w573381, w577425⟩ := w279149 hB hμ0 hμ
    have w598398 : 0 < w095569 B (w051309 v) := lt_of_lt_of_le hμ0 (hμ v w573381)
    obtain ⟨U, h1, h2, h3, h4⟩ := w712217 hB w598398 w577425 v w573381
    have hm : w408305 (w820708 U B) (w820708 U B 0 0) := fun w hw => le_trans h4 (h3 w hw)
    have hm0 : 0 < w820708 U B 0 0 := by
      have := h3 _ w948198
      rw [w585241] at this
      linarith
    have hS := w552733 h1 hm0 hm
    obtain ⟨V, hV⟩ := w669430 n (w400324 (w820708 U B)) _ (w904943 h1)
      (by linarith) hS
    let x : Fin n → ℤ := fun l =>
      round (-(w734991 (w820708 U B) ⬝ᵥ w051309 ((V : Matrix (Fin n) (Fin n) ℤ) l) /
        w820708 U B 0 0))
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of
      (Fin.cons (Fin.cons 1 0) fun l => Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))
    have w406998 : IsUnit (V : Matrix (Fin n) (Fin n) ℤ).det := (isUnit_iff_isUnit_det _).mp V.isUnit
    have hVl : ∀ l, (V : Matrix (Fin n) (Fin n) ℤ) l ≠ 0 := fun l h => by
      rw [det_eq_zero_of_row_eq_zero l fun j => congrFun h j] at w406998
      exact not_isUnit_zero w406998
    have w470025 : W.det = (V : Matrix (Fin n) (Fin n) ℤ).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [W, submatrix]
      rfl
    have hW : IsUnit W := by
      rw [isUnit_iff_isUnit_det, w470025]
      exact w406998
    refine ⟨hW.unit * U, ?_⟩
    have w908846 : ∀ l, w095569 B (w051309 (((hW.unit * U : GL (Fin (n + 1)) ℤ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l)) = w095569 (w820708 U B) (w051309 (W l)) := by
      intro l
      rw [Units.val_mul, IsUnit.unit_spec, w718506, w653498]
    simp only [w908846]
    rw [Fin.prod_univ_succ]
    have w547309 : W 0 = Fin.cons 1 0 := rfl
    have hWs : ∀ l, W l.succ = Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l) := fun l => rfl
    simp only [w547309, hWs, w585241]
    have hfac : ∀ l ∈ Finset.univ, w095569 (w820708 U B)
        (w051309 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) ≤
        4 / 3 * w095569 (w400324 (w820708 U B))
          (w051309 ((V : Matrix (Fin n) (Fin n) ℤ) l)) := by
      intro l _
      have hq := hS _ (hVl l)
      rw [w300034, w495347 h1 hm0.ne']
      have hr := w463687
        (w734991 (w820708 U B) ⬝ᵥ w051309 ((V : Matrix (Fin n) (Fin n) ℤ) l) / w820708 U B 0 0)
      nlinarith
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ w095569 (w820708 U B)
        (w051309 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) := by
      intro l _
      refine hm0.le.trans (hm _ fun h => hVl l ?_)
      funext j
      simpa using congrFun h j.succ
    have w728137 := Finset.prod_le_prod₀ hnn hfac
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w728137
    rw [w298232, pow_add, ← h2, w763310 h1 hm0.ne']
    calc w820708 U B 0 0 * ∏ l, w095569 (w820708 U B)
          (w051309 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l)))
        ≤ w820708 U B 0 0 * ((4 / 3) ^ n * ∏ l, w095569 (w400324 (w820708 U B))
          (w051309 ((V : Matrix (Fin n) (Fin n) ℤ) l))) :=
          mul_le_mul_of_nonneg_left w728137 hm0.le
      _ ≤ w820708 U B 0 0 * ((4 / 3) ^ n * ((4 / 3 : ℝ) ^ (n * (n - 1) / 2) *
          (w400324 (w820708 U B)).det)) := by gcongr
      _ = (4 / 3 : ℝ) ^ (n * (n - 1) / 2) * (4 / 3) ^ n *
          (w820708 U B 0 0 * (w400324 (w820708 U B)).det) := by ring

theorem w790736 : w247894 := by
  intro k B μ hB hμ0 hμ
  have w159613 : w408305 B μ := fun v w573381 => by
    rw [← w407618]
    exact hμ v w573381
  obtain ⟨U, hU⟩ := w669430 k B μ hB hμ0 w159613
  refine ⟨U, ?_⟩
  simpa only [w407618] using hU

end w387988
