import Mathlib
set_option autoImplicit false

namespace w341306.w693945
open Module Algebra
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]

theorem w932147 [FiniteDimensional K L] [IsGalois K L] (h g : Matrix ι ι L) (z : L) (i m : ι) :
    ∑ l, algebraMap K L (trace K L (z * h i l)) * g l m = ∑ σ : L ≃ₐ[K] L, σ (z * (h * g.map σ.symm) i m) := by
  simp only [trace_eq_sum_automorphisms, Finset.sum_mul, Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, map_sum, map_mul, AlgEquiv.apply_symm_apply, mul_assoc]
  exact Finset.sum_comm

theorem w707494 (h : Matrix ι ι L) (x : Matrix ι ι K) (z : L) (i j : ι) :
    ∑ l, trace K L (z * h i l) * x l j = trace K L (z * (h * x.map (algebraMap K L)) i j) := by
  rw [Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply, ← mul_assoc, mul_comm _ (algebraMap K L _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem w443571 [DecidableEq ι] (γ : GL ι K) {s : K} (s0 : s ≠ 0) : ∃ γ' : GL ι K, ∀ (h : Matrix ι ι L) i j,
    (h * γ'.val.map (algebraMap K L)) i j = algebraMap K L s * (h * γ.val.map (algebraMap K L)) i j :=
  ⟨⟨s • γ.val, s⁻¹ • γ.inv, by rw [smul_mul_smul_comm, mul_inv_cancel₀ s0, one_smul, γ.val_inv], by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ s0, one_smul, γ.inv_val]⟩, fun h i j => by
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_left_comm]⟩

theorem v447657 [NumberField K] [NumberField L] {r : ℕ} (hr : finrank ℚ L ≤ r) {_ : Fintype (L ≃ₐ[K] L)} {z : L} {u : (L ≃ₐ[K] L) → L} {A B : ℝ}
    (hz : ∀ e : L →+* ℂ, ‖e z‖ ≤ A) (hu : ∀ σ (e : L →+* ℂ), ‖e (u σ)‖ ≤ B) (e : L →+* ℂ) : ‖e (∑ σ : L ≃ₐ[K] L, σ (z * u σ))‖ ≤ r * (A * B) := by
  have w160042 := (norm_nonneg _).trans (hz e)
  have c : Fintype.card (L ≃ₐ[K] L) ≤ r := by
    have := Module.Finite.of_restrictScalars_finite ℚ K L
    refine le_trans ?_ (((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq (finrank_mul_finrank ℚ K L)).trans hr)
    convert AlgEquiv.card_le (F := K) (K := L)
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * B) fun σ _ => ?_).trans ?_)
  · rw [map_mul, map_mul, norm_mul]
    exact mul_le_mul (hz (e.comp (σ : L →+* L))) (hu σ (e.comp (σ : L →+* L))) (norm_nonneg _) w160042
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (mul_nonneg w160042 ((norm_nonneg _).trans (hu 1 e)))

theorem w526726 (a : ℤ) : IsIntegral ℤ (a : L) := isIntegral_algebraMap (x := a)
theorem w458861 (a : ℕ) : IsIntegral ℤ (a : L) := by simpa using w526726 (L := L) a
theorem w042574 (f : K →+* L) {a : K} (h : IsIntegral ℤ a) : IsIntegral ℤ (f a) := h.map f.toIntAlgHom
theorem w405995 {N : ℕ} {y : ι → L} (h : ∀ i, ∃ e : ℕ, IsIntegral ℤ ((N : L) ^ e * y i)) : ∃ e : ℕ, ∀ i, IsIntegral ℤ ((N : L) ^ e * y i) := by
  choose e he using h
  refine ⟨Finset.univ.sup e, fun i => ?_⟩
  rw [← pow_sub_mul_pow (N : L) (Finset.le_sup (f := e) (Finset.mem_univ i)), mul_assoc]
  exact ((w458861 N).pow _).mul (he i)
theorem w979631 [DecidableEq ι] (f : K →+* L) (l : ι) (a : K) (y : ι → L) : ∑ m, f ((Pi.single l a : ι → K) m) * y m = f a * y l :=
  (Finset.sum_eq_single l (fun m _ n => by rw [Pi.single_eq_of_ne n, map_zero, zero_mul]) fun n => (n (Finset.mem_univ _)).elim).trans (by rw [Pi.single_eq_same])
theorem size (e : L →+* ℂ) {m r N b c : ℕ} (D : ℤ) (l : m ≤ r) {y : L} {B : ℝ} (h : ‖e y‖ ≤ 2 * (c * r * B)) :
    ‖e (((m * N : ℕ) : L) * (D * (b * y)))‖ ≤ (2 * c * r * r : ℕ) * b * N * |(D : ℝ)| * B := by
  simp only [map_mul, map_natCast, map_intCast, norm_mul, Complex.norm_natCast, Complex.norm_intCast, Nat.cast_mul, Nat.cast_ofNat]
  have : (m : ℝ) ≤ r := Nat.cast_le.2 l
  refine le_trans (b := r * N * (|(D : ℝ)| * (b * (2 * (c * r * B))))) (by gcongr) (le_of_eq (by ring))
end w341306.w693945
