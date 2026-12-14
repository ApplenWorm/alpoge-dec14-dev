module
public import P.M00413
public import P.M64331
public import P.M73552

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain w351061

namespace w439130.w250134

theorem w410515 {k : Type*} [Field k] (v : AbsoluteValue k ℝ) {ι : Type*} [Finite ι] {m : ℕ}
    (A : Matrix ι (Fin m) k) (hA : LinearIndependent k A.col) :
    ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) k), M * A.submatrix I id = 1 ∧ ∀ e a, v ((A * M) e a) ≤ 1 := by
  classical
  let := Fintype.ofFinite ι
  have w908846 : LinearIndependent k A.transpose.row := by rwa [Matrix.row_transpose]
  have hr : finrank k (Submodule.span k (Set.range A.row)) = m := by
    rw [← A.rank_eq_finrank_span_row, ← A.rank_transpose, w908846.rank_matrix, Fintype.card_fin]
  obtain ⟨J, w513829, hc⟩ := w373689 v A.row hr
  choose c hc₁ hc₂ using hc
  set B := A.submatrix J id
  have hB : IsUnit B := Matrix.linearIndependent_rows_iff_isUnit.1 w513829
  have hAB : A = Matrix.of c * B := by
    ext e a
    have h := congrFun (hc₂ e) a
    simpa [Matrix.mul_apply, B, Matrix.row, Finset.sum_apply] using h
  refine ⟨J, B⁻¹, B.nonsing_inv_mul ((B.isUnit_iff_isUnit_det).1 hB), fun e a => ?_⟩
  rw [hAB, Matrix.mul_assoc, B.mul_nonsing_inv ((B.isUnit_iff_isUnit_det).1 hB), Matrix.mul_one]
  exact hc₁ e a

theorem w967743 (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (A : Matrix ι (Fin m) F) (H : ℝ), 0 ≤ H →
      LinearIndependent F A.col → (∀ e a, ht (A e a) ≤ H) →
      ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) F), M * A.submatrix I id = 1 ∧
        ∀ a b, ht (M a b) ≤ C * (H + 1) := by
  obtain ⟨C, hC, w155199⟩ := w709872 (Fin m)
  refine ⟨C, hC, fun F _ _ ι _ A H hH hA w184933 => ?_⟩
  classical
  obtain ⟨I, hI⟩ := w693691 A hA
  set B := A.submatrix I id
  have w557112 : IsUnit B.det := isUnit_iff_ne_zero.2 hI
  refine ⟨I, B⁻¹, B.nonsing_inv_mul w557112, fun a b => ?_⟩
  have hcols : LinearIndependent F B.col :=
    Matrix.linearIndependent_cols_iff_isUnit.2 ((B.isUnit_iff_isUnit_det).2 w557112)
  have hmul : B.mulVec (fun a => B⁻¹ a b) = fun i => (1 : Matrix (Fin m) (Fin m) F) i b := by
    ext i
    rw [← B.mul_nonsing_inv w557112]
    rfl
  refine w155199 F (Fin m) B _ _ H hH hcols (fun i j => w184933 _ _) (fun i => ?_) hmul a
  rw [Matrix.one_apply]
  split_ifs <;> simpa using hH

theorem w393378 {F : Type} [Field F] [NumberField F] {α : Type*} [Fintype α] (y : α → F)
    {H : ℝ} (hH : 0 ≤ H) (hy : ∀ i, ht (y i) ≤ H) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ finrank ℚ F * (Fintype.card α + 1) * H + 1 ∧
      (∀ (l : HeightOneSpectrum (𝓞 F)) i, l.valuation F (N * y i) ≤ 1) ∧
      ∀ (v : InfinitePlace F) i, v (y i) ≤ N := by
  classical
  obtain ⟨N₀, hN₀, w463900, hw⟩ := w625975 y
  set d : ℝ := (finrank ℚ F : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set K : ℕ := ⌈Real.exp (d * H)⌉₊
  have w354342 : 1 ≤ Real.exp (d * H) := Real.one_le_exp (mul_nonneg hd hH)
  have hK : 0 < K := Nat.ceil_pos.2 (Real.exp_pos _)
  have hK2 : (K : ℝ) ≤ 2 * Real.exp (d * H) := by
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (d * H)).le]
  refine ⟨N₀ * K, Nat.mul_pos hN₀ hK, ?_, fun l i => ?_, fun v i => ?_⟩
  · have hsum : ∑ i, ht (y i) ≤ Fintype.card α * H := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hy i
    have w194647 : Real.log K ≤ 1 + d * H := by
      calc Real.log K ≤ Real.log (2 * Real.exp (d * H)) :=
            Real.log_le_log (by exact_mod_cast hK) hK2
        _ = Real.log 2 + d * H := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 1 + d * H := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hN₀.ne') (by exact_mod_cast hK.ne')]
    nlinarith [mul_le_mul_of_nonneg_left hsum hd]
  · have w334571 : l.valuation F (N₀ * y i) ≤ 1 := by
      rw [← w564607, map_mul]
      have hle : FinitePlace.mk l (y i) ≤ ∏ j, max 1 (FinitePlace.mk l (y j)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => max 1 (FinitePlace.mk l (y j))) (Finset.mem_univ i)]
        exact (le_max_right 1 _).trans (le_mul_of_one_le_right (by positivity)
          (Finset.one_le_prod₀ fun j _ => le_max_left _ _))
      exact (mul_le_mul_of_nonneg_left hle (apply_nonneg _ _)).trans (hw _)
    have w284176 : l.valuation F (K : F) ≤ 1 := by
      have : (K : F) = algebraMap (𝓞 F) F (K : 𝓞 F) := by simp
      rw [this]
      exact l.valuation_le_one _
    rw [Nat.cast_mul, mul_comm (N₀ : F), mul_assoc, map_mul]
    exact mul_le_one' w284176 w334571
  · have h1 : Real.log (max 1 (v (y i))) ≤ d * H :=
      (w273483 v (y i)).trans (mul_le_mul_of_nonneg_left (hy i) hd)
    have h2 : max 1 (v (y i)) ≤ Real.exp (d * H) :=
      (Real.log_le_iff_le_exp (by positivity)).1 h1
    have h3 : (K : ℝ) ≤ N₀ * K := le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hN₀)
    push_cast
    calc v (y i) ≤ max 1 (v (y i)) := le_max_right _ _
      _ ≤ Real.exp (d * H) := h2
      _ ≤ K := Nat.le_ceil _
      _ ≤ N₀ * K := h3

end w439130.w250134
