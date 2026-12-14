module
public import P.M53808

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Real Module Finset

namespace w551664

theorem w972554 (n : ℕ) (f : Fin n → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (f i + f j) = ((n : ℝ) - 1) * ∑ i, f i := by
  have hswap : ∑ i, ∑ j ∈ Ioi i, f j = ∑ j, ∑ i ∈ Iio j, f j :=
    Finset.sum_comm' (fun i j => by simp)
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib, Finset.sum_add_distrib, hswap,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul, Fin.card_Ioi,
    Fin.card_Iio]
  have hi := i.isLt
  rw [← Nat.cast_add, show n - 1 - (i : ℕ) + i = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one]

theorem w072701 (a b : ℂ) :
    log⁺ ‖b - a‖ ≤ (log 2 / 2 + log⁺ ‖a‖) + (log 2 / 2 + log⁺ ‖b‖) := by
  have h := posLog_norm_add_le b (-a)
  rw [norm_neg, ← sub_eq_add_neg] at h
  linarith

theorem w764131 (n : ℕ) (v : Fin n → ℂ) :
    log⁺ (‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2) ≤
      ((n : ℝ) - 1) * (n * log 2 + 2 * ∑ i, log⁺ ‖v i‖) := by
  have h1 : log⁺ (‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2) ≤
      2 * log⁺ ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ := by
    rw [pow_two]
    linarith [posLog_mul (x := ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖)
      (y := ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖)]
  have h2 : log⁺ ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ≤ ∑ i, ∑ j ∈ Ioi i, log⁺ ‖v j - v i‖ := by
    rw [norm_prod]
    refine (posLog_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_prod]
    exact posLog_prod _ _
  have h3 : ∑ i, ∑ j ∈ Ioi i, log⁺ ‖v j - v i‖ ≤
      ∑ i, ∑ j ∈ Ioi i, ((log 2 / 2 + log⁺ ‖v i‖) + (log 2 / 2 + log⁺ ‖v j‖)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => w072701 _ _
  rw [w972554 n (fun i => log 2 / 2 + log⁺ ‖v i‖), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 2 * (((n : ℝ) - 1) * (n * (log 2 / 2) + ∑ i, log⁺ ‖v i‖)) =
      ((n : ℝ) - 1) * (n * log 2 + 2 * ∑ i, log⁺ ‖v i‖) := by ring
  linarith

theorem w167424 {F : Type*} [Field F] [NumberField F] (x : F) :
    ∑ σ : F →ₐ[ℚ] ℂ, log⁺ ‖σ x‖ ≤ Height.logHeight₁ x := by
  classical
  have h1 : ∑ σ : F →ₐ[ℚ] ℂ, log⁺ ‖σ x‖ = ∑ φ : F →+* ℂ, log⁺ ‖φ x‖ :=
    (Equiv.sum_comp (RingHom.equivRatAlgHom F ℂ) (fun σ : F →ₐ[ℚ] ℂ => log⁺ ‖σ x‖)).symm
  have h2 : ∑ φ : F →+* ℂ, log⁺ ‖φ x‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) := by
    rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ => log⁺ ‖φ x‖)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)), log⁺ ‖φ x‖ = log⁺ (w x) := by
      intro φ hφ
      rw [← (Finset.mem_filter.1 hφ).2, InfinitePlace.apply]
    rw [Finset.sum_congr rfl h, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  rw [h1, h2, NumberField.logHeight₁_eq]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)

end w551664

theorem w139496 : w551664 := by
  intro F _ _ α
  classical
  set d := finrank ℚ F
  let e : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq (AlgHom.card ℚ F ℂ)).symm
  set v : Fin d → ℂ := fun i => e i α
  have w841431 : Algebra.embeddingsMatrixReindex ℚ ℂ (fun i : Fin d => α ^ (i : ℕ)) e =
      (Matrix.vandermonde v).transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, Matrix.vandermonde, v]
  have key := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (fun i : Fin d => α ^ (i : ℕ)) e
  rw [w841431, Matrix.det_transpose, Matrix.det_vandermonde] at key
  have habs : |((Algebra.discr ℚ (fun i : Fin d => α ^ (i : ℕ)) : ℚ) : ℝ)| =
      ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2 := by
    rw [← norm_pow, ← key, ← Complex.norm_ratCast]
    rfl
  have hS : ∑ i, log⁺ ‖v i‖ ≤ Height.logHeight₁ α := by
    have := Equiv.sum_comp e (fun σ : F →ₐ[ℚ] ℂ => log⁺ ‖σ α‖)
    simp only [v]
    rw [this]
    exact w551664.w167424 α
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos
  have w203211 : 0 ≤ log 2 := log_nonneg one_le_two
  have hS0 : 0 ≤ ∑ i, log⁺ ‖v i‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hmul : ((d : ℝ) - 1) * ∑ i, log⁺ ‖v i‖ ≤ ((d : ℝ) - 1) * Height.logHeight₁ α :=
    mul_le_mul_of_nonneg_left hS (by linarith)
  have hsq : ((d : ℝ) - 1) * d * log 2 ≤ (d : ℝ) ^ 2 * log 2 := by nlinarith
  rw [habs]
  calc log (‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2)
      ≤ log⁺ (‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2) := le_max_right _ _
    _ ≤ ((d : ℝ) - 1) * (d * log 2 + 2 * ∑ i, log⁺ ‖v i‖) :=
        w551664.w764131 d v
    _ ≤ 2 * ((d : ℝ) - 1) * Height.logHeight₁ α + (d : ℝ) ^ 2 * log 2 := by nlinarith

end w439130.w165611
