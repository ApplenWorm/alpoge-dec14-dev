module
public import P.M83298
public import P.M30813

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v131027.v157981
open Matrix Module

theorem w353746 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι) : w (X.submatrix f id).det ≤ v542752 w X :=
  le_ciSup (f := fun f : κ → ι => w (Matrix.of fun b a => X (f b) a).det) (Set.finite_range _).bddAbove f

theorem w208833 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (h : 0 < v542752 w X) :
    ∃ f : κ → ι, (X.submatrix f id).det ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : v542752 w X = 0 := by
    have hf : ∀ f : κ → ι, w (Matrix.of fun b a => X (f b) a).det = 0 := fun f => by
      rw [show (Matrix.of fun b a => X (f b) a) = X.submatrix f id from rfl, hc f, map_zero]
    simp only [v542752, hf, Real.iSup_const_zero]
  linarith

theorem w101943 {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, w477261, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (w477261.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have w382661 : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp w382661)).ne_zero

theorem w233860 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F)
    (M : Matrix κ κ F) (α : ι) (a : κ) : (X * M⁻¹) α a = (M.updateRow a (X α)).det / M.det := by
  have h1 : (X * M.adjugate) α a = (M.updateRow a (X α)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1,
    div_eq_inv_mul]

theorem w687602 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι)
    (hmax : ∀ g : κ → ι, w (X.submatrix g id).det ≤ w (X.submatrix f id).det)
    (w713276 : (X.submatrix f id).det ≠ 0) (α : ι) (a : κ) : w ((X * (X.submatrix f id)⁻¹) α a) ≤ 1 := by
  have w974735 : (X.submatrix f id).updateRow a (X α) = X.submatrix (Function.update f a α) id := by
    ext i j
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [w233860, map_div₀, w974735, div_le_one (w.pos w713276)]
  exact hmax _

theorem w108654 {F ι κ μ ν : Type} [Field F] [Fintype κ] (X : Matrix ι κ F) (Y : Matrix κ μ F)
    (f : ν → ι) : (X * Y).submatrix f id = X.submatrix f id * Y := by
  ext i j
  rfl

theorem w723700 {F ι κ μ ν : Type} (X : Matrix ι κ F) (Y : Matrix ι μ F) (f : ν → ι) :
    (fromCols X Y).submatrix f id = fromCols (X.submatrix f id) (Y.submatrix f id) := by
  ext i (j | j) <;> rfl

def w793498 (F : Type) {ι ν : Type} [Field F] [DecidableEq ι] (f : ν → ι) : Matrix ν ι F :=
  Matrix.of fun i α => if α = f i then 1 else 0

theorem w521767 {F ι κ ν : Type} [Field F] [Fintype ι] [DecidableEq ι] (f : ν → ι)
    (Y : Matrix ι κ F) : w793498 F f * Y = Y.submatrix f id := by
  ext i j
  simp [w793498, Matrix.mul_apply, ite_mul]

end w439130.V.w564828.v131027.v157981

namespace w439130.V.w564828.v131027
open Matrix Module w439130.V.w564828.v131027.v157981

theorem w713097 : w084728 := by
  intro ι κ μ _ _ _ _ _
  refine ⟨Fintype.card κ + 1, ?_⟩
  intro F _ w A hvol
  classical
  let w929034 : Matrix ι κ F := Matrix.of fun α a => A α (.inl a)
  let w795248 : Matrix ι μ F := Matrix.of fun α b => A α (.inr b)
  have hX : Matrix.of A = fromCols w929034 w795248 := by ext α (a | b) <;> rfl
  obtain ⟨g, hg⟩ := w208833 w (Matrix.of A) hvol
  have hA : ∀ x, Matrix.of A *ᵥ x = 0 → x = 0 := fun x hx =>
    eq_zero_of_mulVec_eq_zero hg (by ext i; exact congrFun hx (g i))
  have hκ : ∀ y, w929034 *ᵥ y = 0 → y = 0 := fun y hy => by
    have h0 := hA (Sum.elim y 0) (by rw [hX, fromCols_mulVec_sumElim, hy, mulVec_zero, add_zero])
    funext a
    exact congrFun h0 (.inl a)
  obtain ⟨w085608, w029106⟩ := w101943 w929034 hκ
  have : Nonempty (κ → ι) := ⟨w085608⟩
  obtain ⟨f1, hf1⟩ := Finite.exists_max fun f : κ → ι => w (w929034.submatrix f id).det
  have hM1 : (w929034.submatrix f1 id).det ≠ 0 := w.pos_iff.mp ((w.pos w029106).trans_le (hf1 w085608))
  set P := (w929034.submatrix f1 id)⁻¹ with w799076
  have hP : ∀ α a, w ((w929034 * P) α a) ≤ 1 := w687602 w w929034 f1 hf1 hM1
  have hI1 : (w929034 * P).submatrix f1 id = 1 := by
    rw [w108654, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM1)]
  set C := w795248.submatrix f1 id with w517777
  set B := w795248 - w929034 * P * C with w332491
  have hB : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have h0 := hA (Sum.elim (-((P * C) *ᵥ x)) x) (by
      rw [hX, fromCols_mulVec_sumElim, mulVec_neg, mulVec_mulVec, neg_add_eq_sub, ← Matrix.mul_assoc,
        ← sub_mulVec]
      exact hx)
    funext b
    exact congrFun h0 (.inr b)
  have hB1 : B.submatrix f1 id = 0 := by
    have hsplit : B.submatrix f1 id = C - (w929034 * P).submatrix f1 id * C := by
      ext i j
      rfl
    rw [hsplit, hI1, Matrix.one_mul, sub_self]
  obtain ⟨w189500, hf2'⟩ := w101943 B hB
  have : Nonempty (μ → ι) := ⟨w189500⟩
  obtain ⟨f2, hf2⟩ := Finite.exists_max fun f : μ → ι => w (B.submatrix f id).det
  have hM2 : (B.submatrix f2 id).det ≠ 0 := w.pos_iff.mp ((w.pos hf2').trans_le (hf2 w189500))
  set R := (B.submatrix f2 id)⁻¹ with w726349
  have hR : ∀ α b, w ((B * R) α b) ≤ 1 := w687602 w B f2 hf2 hM2
  have hI2 : (B * R).submatrix f2 id = 1 := by
    rw [w108654, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM2)]
  have w081952 : (B * R).submatrix f1 id = 0 := by rw [w108654, hB1, Matrix.zero_mul]
  have hU : Matrix.of A * fromBlocks P (-(P * C * R)) 0 R = fromCols (w929034 * P) (B * R) := by
    rw [hX, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, w332491, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc (w929034 * P) C R, Matrix.mul_assoc w929034 P (C * R), Matrix.mul_assoc P C R]
    abel_nf
  let c : Matrix μ ι F := w793498 F f2 - (w929034 * P).submatrix f2 id * w793498 F f1
  refine ⟨P, -(P * C * R), R, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro α a
    rw [hU]
    rcases a with a | b
    · exact hP α a
    · exact hR α b
  · intro b α
    have w829616 : ∀ (ν : Type) (f : ν → ι) i, w (w793498 F f i α) ≤ 1 := fun ν f i => by
      simp only [w793498, Matrix.of_apply]
      split_ifs <;> simp
    have ht : ∀ a, w ((w929034 * P) (f2 b) a * w793498 F f1 a α) ≤ 1 := fun a => by
      rw [map_mul]
      exact (mul_le_mul (hP _ _) (w829616 _ _ _) (w.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hc : c b α = w793498 F f2 b α - ∑ a, (w929034 * P) (f2 b) a * w793498 F f1 a α := by
      simp only [c, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hc, sub_eq_add_neg]
    unfold w542240
    split_ifs with hna
    · refine (hna _ _).trans (max_le (w829616 _ _ _) ?_)
      rw [w.map_neg]
      rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (hna.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun a _ => ht a)
    · refine (w.add_le _ _).trans ?_
      rw [w.map_neg]
      have hs : w (∑ a, (w929034 * P) (f2 b) a * w793498 F f1 a α) ≤ Fintype.card κ :=
        (w.sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ht a).trans (by simp))
      linarith [w829616 _ f2 b]
  · rw [hU, Matrix.sub_mul, Matrix.mul_assoc, w521767, w521767, w723700,
      w723700, hI1, w081952, hI2, mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext b (a | a) <;> simp
  · have w573381 := w353746 w w929034 f1
    have hpos := w.pos hM1
    rw [w799076, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, ← div_eq_mul_inv, one_le_div hpos]
    exact w573381
  · have w150941 : (Matrix.of A).submatrix (Sum.elim f1 f2) id * fromBlocks P (-(P * C * R)) 0 R =
        fromBlocks 1 0 ((w929034 * P).submatrix f2 id) 1 := by
      rw [← w108654, hU, ← hI1, ← w081952, ← hI2]
      ext (i | i) (j | j) <;> rfl
    have w557112 := congrArg (fun M => w M.det) w150941
    simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, map_mul, map_one]
      at w557112
    have w573381 : w ((Matrix.of A).submatrix (Sum.elim f1 f2) id).det ≤ v542752 w A :=
      w353746 w (Matrix.of A) _
    rw [← w557112]
    exact mul_le_mul_of_nonneg_right w573381 (mul_nonneg (w.nonneg _) (w.nonneg _))

end w439130.V.w564828.v131027
