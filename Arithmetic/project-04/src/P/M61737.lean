module
public import P.M12791
public import P.M91607

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open Matrix Module w439130.V.w618655 w439130.V.w564828 w439130.V.w564828.v131027.v157981

private theorem w790391 (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]
    [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F)
    (hvol : 0 < v542752 w A) :
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ w542240 w ((Fintype.card κ : ℝ) + 1)) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ v542752 w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ v542752 w A * (w P.det * w R.det) := by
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

private theorem w268106 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {N N' : ℝ} (h : N ≤ N') :
    w542240 w N ≤ w542240 w N' := by
  unfold w542240
  split_ifs
  · exact le_rfl
  · exact h

private theorem w152519 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : b + 1 ≤ G' b := by
  have hG : ∀ x, x + 2 ≤ G x := fun x => (Nat.le_self_pow (by omega) (x + 2)).trans (hL.1.2 x)
  have w571671 : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hG (G^[n] b)
      omega
  have w832365 : G^[99] b = G (G^[98] b) := Function.iterate_succ_apply' G 98 b
  have := hG (G^[98] b)
  have := w571671 98
  have := hL.2 b
  omega

theorem w045794 : w538493 := by
  intro G G' hL ι κ μ _ _ _ _ _ F _ w A hvol
  obtain ⟨P, Q, R, c, h1, h2, h3, h4, h5⟩ := w790391 ι κ μ F w A hvol
  refine ⟨P, Q, R, c, h1, fun b α => (h2 b α).trans (w268106 w ?_), h3, h4, h5⟩
  have := w152519 hL (Fintype.card ι + Fintype.card κ + Fintype.card μ)
  have hk : Fintype.card κ + 1 ≤ G' (Fintype.card ι + Fintype.card κ + Fintype.card μ) := by omega
  exact_mod_cast hk

end w439130.V.w214750.v131027
