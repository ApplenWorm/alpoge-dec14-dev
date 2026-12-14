import Mathlib
set_option autoImplicit false

namespace w249175.P.w767836
open Matrix Finset
variable {K : Type} [Field K] {r r' : ℕ}
theorem w683382 {ι ρ κ : Type} [Fintype ι] [Fintype ρ] [Fintype κ] [DecidableEq ι] [DecidableEq ρ] [DecidableEq κ] {A : Matrix ι ι K} {X P : Matrix ι ρ K} {M : Matrix ρ ρ K}
    (h : A * X = P * M) (e : ρ ⊕ κ ≃ ι) : A.det * (X.submatrix (e ∘ .inl) id).det = (fromCols (P.submatrix e id) (A.submatrix e (e ∘ .inr))).det * M.det := by
  have a : A.submatrix e e * fromBlocks (X.submatrix e id).toRows₁ 0 (X.submatrix e id).toRows₂ 1 = fromCols (P.submatrix e id) (A.submatrix e e).toCols₂ * fromBlocks M 0 0 1 := by
    rw [← fromCols_fromRows_eq_fromBlocks, fromRows_toRows, mul_fromCols, submatrix_mul_equiv, h, fromCols_mul_fromBlocks]
    conv_lhs => rw [← fromCols_toCols (A.submatrix e e), fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
    rfl
  have b := congrArg det a
  rw [det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_submatrix_equiv_self, det_one, mul_one, mul_one] at b
  exact b
variable (v : AbsoluteValue K ℝ)
theorem w225675 {Y : Matrix (Fin r) (Fin r') K} (h : Function.Injective Y.mulVec) :
    ∃ J : Fin r' → Fin r, (Y.submatrix J id).det ≠ 0 ∧ ∃ Z : Matrix (Fin r) (Fin r') K, Y = Z * Y.submatrix J id ∧ ∀ i j, v (Z i j) ≤ 1 := by
  obtain ⟨f, a, -, b⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range Y.row)
  have c : r' = Module.finrank K (Submodule.span K (Set.range Y.row)) := by
    rw [← rank_eq_finrank_span_row, rank, LinearMap.finrank_range_of_inj h, Module.finrank_fin_fun]
  choose J₀ e using fun j => a (Fin.cast c j)
  have d : (Y.submatrix J₀ id).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (by
    rw [show (Y.submatrix J₀ id).row = f ∘ Fin.cast c from funext e]
    exact b.comp _ (Fin.cast_injective c)))).ne_zero
  have : Nonempty (Fin r' → Fin r) := ⟨J₀⟩
  obtain ⟨J, m⟩ := Finite.exists_max fun J : Fin r' → Fin r => v (Y.submatrix J id).det
  have p := (v.pos d).trans_le (m J₀)
  have n := v.pos_iff.1 p
  refine ⟨J, n, of fun i j => cramer (Y.submatrix J id)ᵀ (Y i) j / (Y.submatrix J id).det, ?_, fun i j => ?_⟩
  · ext i k
    have := congrFun (mulVec_cramer (Y.submatrix J id)ᵀ (Y i)) k
    rw [det_transpose, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, ← mul_div_cancel_left₀ (Y i k) n, ← this, mulVec, dotProduct, sum_div]
    exact sum_congr rfl fun j _ => by rw [of_apply, transpose_apply]; ring
  · have : (Y.submatrix J id).updateRow j (Y i) = Y.submatrix (Function.update J j i) id := by
      ext a b
      by_cases q : a = j <;> simp [updateRow_apply, q]
    rw [of_apply, map_div₀, div_le_one p, cramer_transpose_apply, this]
    exact m _
variable {w : ℕ → ℝ} (w579066 : ∀ n, 0 ≤ w n) (hw : ∀ (ι : Type) [Fintype ι] (f : ι → K) (c : ℝ), 0 ≤ c → (∀ i, v (f i) ≤ c) → v (∑ i, f i) ≤ w (Fintype.card ι) * c)
  {W : ℝ} (hW : r' ≤ r → w r.factorial * w r ^ r' ≤ W)
include w579066 hw hW
theorem v122109 {A : Matrix (Fin r) (Fin r) K} {X Z : Matrix (Fin r) (Fin r') K} {M : Matrix (Fin r') (Fin r') K} {μ : Fin r → K} {n : Fin r → ℝ} {β : ℝ}
    (hn : ∀ i j, v (A i j) ≤ n i) (h : A * X = diagonal μ * A * (Z * M)) (z : ∀ i j, v (Z i j) ≤ 1) (b : ∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (μ i) ≤ β)
    {J : Fin r' → Fin r} (d : (X.submatrix J id).det ≠ 0) : v A.det * v (X.submatrix J id).det ≤ W * (β * ∏ i, n i) * v M.det := by
  classical
  have inj : J.Injective := fun a c q => by_contra fun o => d (det_zero_of_row_eq o (congrArg X q))
  have n0 : ∀ i, 0 ≤ n i := fun i => (v.nonneg _).trans (hn i i)
  obtain ⟨κ, _, e, rfl⟩ : ∃ (κ : Type) (_ : Fintype κ) (e : Fin r' ⊕ κ ≃ Fin r), J = e ∘ .inl :=
    ⟨_, inferInstance, ((Equiv.ofInjective J inj).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range J)), rfl⟩
  have b' : ∀ g : Fin r' ⊕ κ ≃ Fin r, ∏ a, v (μ (g (.inl a))) ≤ β := fun g =>
    (prod_map univ ⟨_, g.injective.comp Sum.inl_injective⟩ fun i => v (μ i)).ge.trans (b _ (by simp))
  have w314287 : 0 ≤ β * ∏ i, n i := mul_nonneg ((prod_nonneg fun _ _ => v.nonneg _).trans (b' e)) (prod_nonneg fun i _ => n0 i)
  have p : ∀ i a, v ((diagonal μ * A * Z) i a) ≤ w r * (v (μ i) * n i) := fun i a => by
    rw [Matrix.mul_assoc, diagonal_mul, map_mul, mul_left_comm, mul_apply]
    refine mul_le_mul_of_nonneg_left ((hw _ _ _ (n0 i) fun j => ?_).trans_eq (by rw [Fintype.card_fin])) (v.nonneg _)
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (z j a)).trans (hn i j)
  rw [← map_mul, w683382 (h.trans (Matrix.mul_assoc _ Z M).symm) e, map_mul, det_apply']
  refine mul_le_mul_of_nonneg_right ((hw _ _ (w r ^ r' * (β * ∏ i, n i)) (mul_nonneg (pow_nonneg (w579066 r) _) w314287) fun σ => ?_).trans ?_) (v.nonneg _)
  · have s : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with q | q <;> simp [q]
    rw [map_mul, s, one_mul, map_prod, Fintype.prod_sum_type, ← (σ.trans e).prod_comp n, Fintype.prod_sum_type, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul ((prod_le_prod₀ (fun _ _ => v.nonneg _) fun a _ => p (e (σ (.inl a))) a).trans ?_) (prod_le_prod₀ (fun _ _ => v.nonneg _) fun k _ => hn _ _)
      (prod_nonneg fun _ _ => v.nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg (w579066 r) _) ((prod_nonneg fun _ _ => v.nonneg _).trans (b' e))) (prod_nonneg fun _ _ => n0 _))
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (b' (σ.trans e)) (prod_nonneg fun _ _ => n0 _)) (pow_nonneg (w579066 r) _)
  · rw [Fintype.card_perm, Fintype.card_congr e, Fintype.card_fin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hW (by simpa using Fintype.card_le_of_injective _ inj)) w314287
theorem v044035 {A A' : Matrix (Fin r) (Fin r) K} {S T : Matrix (Fin r) (Fin r') K} {l l' : Fin r → K} {n n' : Fin r → ℝ} {α α' : ℝ} (hn : ∀ i j, v (A i j) ≤ n i)
    (hn' : ∀ i j, v (A' i j) ≤ n' i) (d : A.det ≠ 0) (d' : A'.det ≠ 0) (t : Function.Injective T.mulVec) (w702372 : ∀ i, l i ≠ 0) (h : A * S = diagonal l * A * T)
    (h' : A' * S = diagonal l' * A' * T) (α0 : 0 < α) (b : ∀ I : Finset (Fin r), I.card = r' → α ≤ ∏ i ∈ I, v (l i) ∧ ∏ i ∈ I, v (l' i) ≤ α') :
    Real.log α - Real.log α' ≤ (∑ i, Real.log (n i) - Real.log (v A.det)) + (∑ i, Real.log (n' i) - Real.log (v A'.det)) + 2 * Real.log W := by
  have g : A * T = diagonal l⁻¹ * A * S := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal, show (fun i => l⁻¹ i * l i) = fun _ => 1 from funext fun i => inv_mul_cancel₀ (w702372 i),
      diagonal_one, Matrix.one_mul]
  have s : Function.Injective S.mulVec := fun x y q => t (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 d.isUnit) (by
    rw [mulVec_mulVec, mulVec_mulVec, g, ← mulVec_mulVec, q, mulVec_mulVec]))
  have pos : ∀ {B : Matrix (Fin r) (Fin r) K} {m : Fin r → ℝ}, (∀ i j, v (B i j) ≤ m i) → B.det ≠ 0 → ∀ i, 0 < m i := fun u o i => not_le.1 fun q =>
    o (det_eq_zero_of_row_eq_zero i fun j => v.eq_zero.1 (((u i j).trans q).antisymm (v.nonneg _)))
  obtain ⟨J, j, Z, e, z⟩ := w225675 v t
  obtain ⟨J', j', Z', e', z'⟩ := w225675 v s
  have a := v122109 v w579066 hw hW hn (g.trans (congrArg _ e')) z' (β := α⁻¹) (fun I q => by
    simp only [Pi.inv_apply, map_inv₀, prod_inv_distrib]
    exact inv_anti₀ α0 (b I q).1) j
  have a' := v122109 v w579066 hw hW hn' (h'.trans (congrArg _ e)) z (fun I q => (b I q).2) j'
  have N := prod_pos fun i (_ : i ∈ univ) => pos hn d i
  have N' := prod_pos fun i (_ : i ∈ univ) => pos hn' d' i
  have c := mul_pos (v.pos d) (v.pos j)
  have c' := mul_pos (v.pos d') (v.pos j')
  have o := left_ne_zero_of_mul (c'.trans_le a').ne'
  have w492572 := left_ne_zero_of_mul o
  have x := Real.log_le_log c a
  have x' := Real.log_le_log c' a'
  rw [Real.log_mul (v.pos d).ne' (v.pos j).ne', Real.log_mul (mul_ne_zero w492572 (mul_pos (inv_pos.2 α0) N).ne') (v.pos j').ne', Real.log_mul w492572 (mul_pos (inv_pos.2 α0) N).ne',
    Real.log_mul (inv_pos.2 α0).ne' N.ne', Real.log_inv, Real.log_prod fun i _ => (pos hn d i).ne'] at x
  rw [Real.log_mul (v.pos d').ne' (v.pos j').ne', Real.log_mul o (v.pos j).ne', Real.log_mul w492572 (right_ne_zero_of_mul o),
    Real.log_mul (left_ne_zero_of_mul (right_ne_zero_of_mul o)) N'.ne', Real.log_prod fun i _ => (pos hn' d' i).ne'] at x'
  linarith
omit w579066 hw hW
theorem v754230 (ι : Type) [Fintype ι] (f : ι → K) (c : ℝ) (_ : 0 ≤ c) (h : ∀ i, v (f i) ≤ c) : v (∑ i, f i) ≤ (Fintype.card ι : ℝ) * c :=
  (v.sum_le _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => h i).trans_eq (nsmul_eq_mul _ _))
theorem w173738 (u : IsNonarchimedean v) (ι : Type) [Fintype ι] (f : ι → K) (c : ℝ) (c0 : 0 ≤ c) (h : ∀ i, v (f i) ≤ c) : v (∑ i, f i) ≤ 1 * c :=
  (sum_induction f (v · ≤ c) (fun a b p q => (u a b).trans (max_le p q)) (v.map_zero.trans_le c0) fun i _ => h i).trans_eq (one_mul c).symm
theorem v952775 (h : r' ≤ r) : r.factorial * r ^ r' ≤ r ^ (2 * r) := by
  rcases r.eq_zero_or_pos with rfl | p
  · rw [Nat.le_zero.1 h]; rfl
  · rw [two_mul, pow_add]
    exact Nat.mul_le_mul r.factorial_le_pow (Nat.pow_le_pow_right p h)
end w249175.P.w767836
