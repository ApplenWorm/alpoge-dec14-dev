import P.M43338
import P.M11848

noncomputable section
namespace w439130.D
open NumberField Polynomial

theorem v653925.w120458 {K : Type} [Field K] {m n : ℕ} (B : Matrix (Fin m) (Fin n) K) :
    ∃ (a : Fin B.rank → Fin m) (c : Fin B.rank → Fin n), Function.Injective a ∧ (B.submatrix a c).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, w217862, hli⟩ := exists_linearIndependent' K B.row
  letI : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ = B.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← w217862, finrank_span_eq_card hli]
  set T : Matrix (Fin n) κ K := (B.submatrix a id).transpose with hT
  have w630199 : T.rank = Fintype.card κ := by
    rw [hT, Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row, ← finrank_span_eq_card hli]
    rfl
  obtain ⟨κ', c, hc, w592597, w382661⟩ := exists_linearIndependent' K T.row
  letI : Fintype κ' := Fintype.ofInjective c hc
  have hk' : Fintype.card κ' = Fintype.card κ := by
    rw [← w630199, Matrix.rank_eq_finrank_span_row, ← w592597, finrank_span_eq_card w382661]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hk'.symm
  let S : Matrix κ κ K := B.submatrix a (c ∘ e)
  have hS : S.det ≠ 0 := by
    have h1 : LinearIndependent K fun i => S.transpose i := (w382661.comp e e.injective)
    rw [← Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h1)).ne_zero
  let f : Fin B.rank ≃ κ := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨a ∘ f, c ∘ e ∘ f, ha.comp f.injective, ?_⟩
  have : B.submatrix (a ∘ f) (c ∘ e ∘ f) = S.submatrix f f := rfl
  rw [this, Matrix.det_submatrix_equiv_self]
  exact hS

theorem v653925.w243986 {K : Type} [Field K] {m n κ : Type} [Fintype m] [Fintype n]
    [Fintype κ] [DecidableEq κ] (D : Matrix m n K) (a : κ → m) (c : κ → n) (h : (D.submatrix a c).det ≠ 0) :
    Fintype.card κ ≤ D.rank := by
  have h1 := Matrix.linearIndependent_rows_of_det_ne_zero h
  have h2 : LinearIndependent K fun i => D.row (a i) := LinearIndependent.of_comp (LinearMap.funLeft K K c) h1
  rw [Matrix.rank_eq_finrank_span_row, ← finrank_span_eq_card h2]
  exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨a x, rfl⟩))

theorem v653925.w712301 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) (c : ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ c) : ‖M.det‖ ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have key : ∀ σ : Equiv.Perm κ, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ ≤ c ^ Fintype.card κ := by
    intro σ
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    rw [norm_mul, hs, one_mul, norm_prod]
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ _i : κ, c := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = c ^ Fintype.card κ := by rw [Finset.prod_const, Finset.card_univ]
  calc ‖M.det‖ = ‖∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ := by
        rw [Matrix.det_apply']
    _ ≤ ∑ σ : Equiv.Perm κ, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm κ, c ^ Fintype.card κ := Finset.sum_le_sum fun σ _ => key σ
    _ = (Fintype.card κ).factorial * c ^ Fintype.card κ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

section Field
variable {F : Type} [Field F] [NumberField F]

theorem w344355 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have hcoe : ((M.det : 𝓞 F) : F) = ((algebraMap (𝓞 F) F).mapMatrix M).det := RingHom.map_det _ M
  unfold house
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
  rw [NumberField.canonicalEmbedding.apply_at, hcoe, RingHom.map_det]
  refine v653925.w712301 _ c fun i j => ?_
  refine le_trans (le_of_eq ?_) ((norm_le_pi_norm (canonicalEmbedding F ((M i j : 𝓞 F) : F)) φ).trans (h i j))
  rw [NumberField.canonicalEmbedding.apply_at]
  rfl

theorem w911032 (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  have hP : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix b x) (Algebra.leftMulMatrix b x).charpoly = 0 :=
      Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    exact Algebra.leftMulMatrix_injective b (h1.trans (map_zero _).symm)
  have hn : Algebra.norm ℤ x = (-1) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) *
      (Algebra.leftMulMatrix b x).charpoly.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  have hq : x * aeval x (divX (Algebra.leftMulMatrix b x).charpoly) +
      (((Algebra.leftMulMatrix b x).charpoly.coeff 0 : ℤ) : 𝓞 F) = 0 := by
    rw [← hP]
    conv_rhs => rw [← X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly]
    simp only [map_add, map_mul, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) *
    aeval x (divX (Algebra.leftMulMatrix b x).charpoly)), ?_⟩
  rw [hn]
  push_cast
  linear_combination ((-1 : 𝓞 F) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F))) * hq

end Field

theorem w864435 : w026141 := by
  intro d F _ _ hd m n A l hl hA
  classical
  subst hd
  set B := A.map (algebraMap (𝓞 F) F) with hB
  obtain ⟨a, c, ha, w557112⟩ := v653925.w120458 B
  set δ : 𝓞 F := (A.submatrix a c).det with hδ
  have w789391 : ((δ : 𝓞 F) : F) = (B.submatrix a c).det := RingHom.map_det _ _
  have w522544 : δ ≠ 0 := by
    intro h0
    apply w557112
    rw [← w789391, h0]
    rfl
  refine ⟨Algebra.norm ℤ δ, Algebra.norm_ne_zero_iff.mpr w522544, ?_, ?_⟩
  ·
    have hk : B.rank ≤ m := by
      simpa using Fintype.card_le_of_injective a ha
    set Y : ℝ := ((m + n + 1 : ℕ) : ℝ) * Real.exp l with hY
    have w722820 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 (m + n))
      (Real.one_le_exp hl)
    have w023342 : ∀ i j, house (((A.submatrix a c) i j : 𝓞 F) : F) ≤ Real.exp l := by
      intro i j
      have h1 := hA (a i) (c j)
      have h2 : max 1 (house ((A (a i) (c j) : 𝓞 F) : F)) ≤ Real.exp l :=
        by
        have h3 := Real.exp_le_exp.2 h1
        rwa [Real.exp_log (by positivity)] at h3
      exact (le_max_right _ _).trans h2
    have hfac : ((B.rank.factorial : ℕ) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank := by
      exact_mod_cast (Nat.factorial_le_pow B.rank).trans (Nat.pow_le_pow_left (by omega) _)
    have hh : house ((δ : 𝓞 F) : F) ≤ Y ^ (m + n) := by
      calc house ((δ : 𝓞 F) : F) ≤ (Fintype.card (Fin B.rank)).factorial * Real.exp l ^ Fintype.card (Fin B.rank) :=
            w344355 _ _ (Real.exp_pos l).le w023342
        _ = (B.rank.factorial : ℝ) * Real.exp l ^ B.rank := by rw [Fintype.card_fin]
        _ ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank * Real.exp l ^ B.rank :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = Y ^ B.rank := by rw [hY, mul_pow]
        _ ≤ Y ^ (m + n) := pow_le_pow_right₀ w722820 (by omega)
    have hE : max 1 |((Algebra.norm ℤ δ : ℤ) : ℝ)| ≤ (Y ^ (m + n)) ^ Module.finrank ℚ F :=
      max_le (one_le_pow₀ (one_le_pow₀ w722820))
        ((w439130.v896959.w170482 δ).trans (pow_le_pow_left₀ (house_nonneg _) hh _))
    calc v023688 (Algebra.norm ℤ δ) ≤ Real.log ((Y ^ (m + n)) ^ Module.finrank ℚ F) :=
          Real.log_le_log (by positivity) hE
      _ = (Module.finrank ℚ F : ℝ) * (m + n) * (l + Real.log (m + n + 1)) := by
          rw [Real.log_pow, Real.log_pow, hY, Real.log_mul (by positivity) (Real.exp_pos l).ne', Real.log_exp]
          push_cast
          ring
  ·
    intro K _ φ hE
    have w792448 : φ δ ≠ 0 := by
      obtain ⟨t, ht⟩ := w911032 δ
      intro h0
      apply hE
      rw [← map_intCast φ, ht, map_mul, h0, zero_mul]
    have w401108 : ((A.map φ).submatrix a c).det ≠ 0 := by
      have : (A.map φ).submatrix a c = φ.mapMatrix (A.submatrix a c) := rfl
      rw [this, ← RingHom.map_det]
      exact w792448
    calc B.rank = Fintype.card (Fin B.rank) := (Fintype.card_fin _).symm
      _ ≤ (A.map φ).rank := v653925.w243986 _ a c w401108

end w439130.D
