import P.M11927

namespace w439130.w906888
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma w360712 {d : ℕ} (b : Fin d → E) (n : Fin d) :
    ⟪gramSchmidt ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b n]
  rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
  intro k hk
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.1 hk).ne', mul_zero]

private lemma w375753 {d : ℕ} (b : Fin d → E) {j n : Fin d} (h : j < n) :
    ⟪gramSchmidtNormed ℝ b n, b j⟫_ℝ = 0 := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidt_inv_triangular ℝ b h, mul_zero]

private lemma w664024 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (n : Fin d) :
    ⟪gramSchmidtNormed ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ := by
  have h : ‖gramSchmidt ℝ b n‖ ≠ 0 := norm_ne_zero_iff.2 (gramSchmidt_ne_zero n hb)
  rw [gramSchmidtNormed, real_inner_smul_left, w360712, RCLike.ofReal_real_eq_id, id]
  field_simp

theorem w769819 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (i : Fin d) :
    ∃ y ∈ span ℝ (Set.range b), y ≠ 0 ∧ w942821 (span ℤ (Set.range b)) y ∧
      ‖y‖ ^ (d - i : ℕ) * ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖ ≤ √(d - i : ℕ) ^ (d - i : ℕ) := by
  classical
  set m : ℕ := d - (i : ℕ) with hm
  have hm0 : 0 < m := by omega
  let emb : Fin m → Fin d := fun k => ⟨i + k, by omega⟩
  have w246726 : Function.Injective emb := fun a c h => by
    simp only [emb, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  let e : Fin m → E := fun k => gramSchmidtNormed ℝ b (emb k)
  have hon : Orthonormal ℝ e := (gramSchmidtNormed_orthonormal hb).comp emb w246726
  let P : ℝ := ∏ k, ‖gramSchmidt ℝ b (emb k)‖
  have hP : 0 < P := Finset.prod_pos fun k _ => norm_pos_iff.2 (gramSchmidt_ne_zero _ hb)
  have w728137 : ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖ = P := by
    have hI : Finset.Ici i = Finset.univ.image emb := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_image, Finset.mem_univ, true_and, emb, Fin.ext_iff, Fin.le_def]
      constructor
      · intro h; exact ⟨⟨k - i, by omega⟩, by simp only; omega⟩
      · rintro ⟨a, ha⟩; omega
    rw [hI, Finset.prod_image fun a _ c _ h => w246726 h]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l => ⟪e l, b (emb j)⟫_ℝ
  have w152692 : A.det = P := by
    rw [Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_congr rfl fun k _ => w664024 b hb (emb k)
    · intro j l hjl
      exact w375753 b (show emb j < emb l from by
        have : j < l := hjl
        simp only [emb, Fin.lt_def] at this ⊢; omega)
  have w074880 : IsUnit A.transpose.det := by rw [Matrix.det_transpose, w152692]; exact hP.ne'.isUnit
  let W : Matrix (Fin m) (Fin m) ℝ := (A.transpose)⁻¹
  have w712313 : W * A.transpose = 1 := Matrix.nonsing_inv_mul _ w074880
  have w952942 : |W.det| = P⁻¹ := by
    have h := congrArg Matrix.det w712313
    rw [Matrix.det_mul, Matrix.det_transpose, w152692, Matrix.det_one] at h
    rw [eq_inv_of_mul_eq_one_left h, abs_of_pos (inv_pos.2 hP)]
  have hW : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).2 (isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, abs_zero] at w952942; exact (inv_pos.2 hP).ne' w952942.symm)
  let v : Fin m → Fin m → ℝ := fun k l => W k l
  have w573381 : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_isUnit hW
  obtain ⟨x, hx, hx0, w984379⟩ := w142555 m hm0 v w573381
  have w002246 : Matrix.of v = W := rfl
  rw [w002246, w952942] at w984379
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have hxn : ∀ l, x l = ∑ k, (n k : ℝ) * W k l := fun l => by
    rw [← hn, Finset.sum_apply]; simp [v, zsmul_eq_mul]
  refine ⟨∑ l, x l • e l, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    exact Submodule.smul_mem _ _ (span_mono (Set.image_subset_range _ _) (gramSchmidt_mem_span ℝ b le_rfl))
  · intro hy
    exact hx0 (funext fun l => by simpa using Fintype.linearIndependent_iff.1 hon.linearIndependent x hy l)
  · intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      by_cases hij : (i : ℕ) ≤ j
      · let j' : Fin m := ⟨j - i, by omega⟩
        have hj : emb j' = j := Fin.ext (by simp only [emb, j']; omega)
        refine ⟨n j', ?_⟩
        have hc : ∀ k, ∑ l, W k l * A j' l = if k = j' then 1 else 0 := fun k => by
          have := congrFun (congrFun w712313 k) j'
          rw [Matrix.mul_apply, Matrix.one_apply] at this
          simpa [Matrix.transpose_apply] using this
        rw [sum_inner]
        simp_rw [real_inner_smul_left, hxn, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hA : ∀ l, ⟪e l, b j⟫_ℝ = A j' l := fun l => by rw [← hj]; rfl
        simp_rw [hA, hc]
        simp
      · refine ⟨0, ?_⟩
        rw [sum_inner, Int.cast_zero]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [real_inner_smul_left, w375753 b (show j < emb l from by
          simp only [emb, Fin.lt_def]; omega), mul_zero]
    | zero => exact ⟨0, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, ha⟩ := hz; obtain ⟨c, hc⟩ := hw
      exact ⟨a + c, by rw [inner_add_right, ha, hc]; push_cast; ring⟩
    | smul a z _ hz =>
      obtain ⟨c, hc⟩ := hz
      exact ⟨a * c, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hc]; push_cast; ring⟩
  · obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ (fun l => |x l|)
      ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    have hsq : ‖∑ l, x l • e l‖ ^ 2 ≤ (√m * |x l₀|) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hon.inner_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ l, (starRingEnd ℝ) (x l) * x l ≤ ∑ _l : Fin m, |x l₀| ^ 2 := Finset.sum_le_sum fun l _ => by
            rw [starRingEnd_apply, star_trivial, ← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hl₀ l (Finset.mem_univ _)) 2
        _ = m * |x l₀| ^ 2 := by simp
    have hle : ‖∑ l, x l • e l‖ ≤ √m * |x l₀| :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    rw [w728137]
    calc ‖∑ l, x l • e l‖ ^ m * P ≤ (√m * |x l₀|) ^ m * P :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle m) hP.le
      _ = √m ^ m * (|x l₀| ^ m * P) := by ring
      _ ≤ √m ^ m * (P⁻¹ * P) := by gcongr; exact w984379 l₀
      _ = √m ^ m := by rw [inv_mul_cancel₀ hP.ne', mul_one]

end w439130.w906888
