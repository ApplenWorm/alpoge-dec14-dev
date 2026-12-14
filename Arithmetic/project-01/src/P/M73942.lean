import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Finset
variable {n : ℕ} {Q T : Matrix (Fin n) (Fin n) ℝ}

structure w609625 (Q T : Matrix (Fin n) (Fin n) ℝ) where
  F : (ℝ → ℝ) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ
  s : Finset ℝ
  id : F id = T
  ext : ∀ f g, (∀ a ∈ s, f a = g a) → F f = F g
  w648953 : ∀ a ∈ s, ∃ v, v ≠ 0 ∧ T *ᵥ v = a • v
  pos : ∀ f, (∀ a ∈ s, 0 < f a) → (Q * F f).PosDef
  sym : ∀ f, (F f)ᵀ * Q = Q * F f
  exp : ∀ f, NormedSpace.exp (F f) = F (Real.exp ∘ f)
  tr : ∀ f, (∀ a ∈ s, 0 ≤ f a) → 0 ≤ (F f).trace

open scoped MatrixOrder in
theorem w450089 (h : Q.PosDef) (s : Tᵀ * Q = Q * T) :
    ∃ (P P' : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), P * P' = 1 ∧ Q = P'ᵀ * P' ∧ T = P * diagonal d * P' := by
  obtain ⟨S, a, rfl⟩ : ∃ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S ∧ S * S = Q :=
    ⟨CFC.sqrt Q, (CFC.sqrt_nonneg Q).posSemidef.1, CFC.sqrt_mul_sqrt_self Q h.posSemidef.nonneg⟩
  obtain ⟨R, r⟩ := (isUnit_of_mul_isUnit_left h.isUnit).exists_right_inv
  have r' := mul_eq_one_comm.1 r
  have t : Rᵀ * S = 1 := by rw [← a, ← transpose_mul, r, transpose_one]
  have H : (S * T * R).IsHermitian := by
    change (S * T * R)ᵀ = _
    rw [transpose_mul, transpose_mul, a]
    linear_combination (norm := noncomm_ring) Rᵀ * s * R + t * S * T * R - Rᵀ * Tᵀ * S * r
  obtain ⟨U, d, u, e⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), U * Uᵀ = 1 ∧ S * T * R = U * diagonal d * Uᵀ :=
    ⟨H.eigenvectorUnitary, H.eigenvalues, H.eigenvectorUnitary.2.2, H.spectral_theorem⟩
  refine ⟨R * U, Uᵀ * S, d, ?_, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) R * u * S + r'
  · rw [transpose_mul, transpose_transpose, a]
    linear_combination (norm := noncomm_ring) -(S * u * S)
  · linear_combination (norm := noncomm_ring) R * e * S - r' * T * R * S - T * r'

theorem w240553 (h : Q.PosDef) (s : Tᵀ * Q = Q * T) : Nonempty (w609625 Q T) := by
  obtain ⟨P, P', d, e, rfl, rfl⟩ := w450089 h s
  have e' := mul_eq_one_comm.1 e
  let F : (ℝ → ℝ) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ := AlgHom.ofLinearMap
    (LinearMap.mulLeftRight ℝ (P, P') ∘ₗ diagonalLinearMap _ ℝ ℝ ∘ₗ LinearMap.funLeft ℝ ℝ d)
    (show P * 1 * P' = 1 by rw [mul_one, e]) fun f g => show P * diagonal (fun i => (f ∘ d) i * (g ∘ d) i) * P' =
      P * diagonal (f ∘ d) * P' * (P * diagonal (g ∘ d) * P') by
        rw [← diagonal_mul_diagonal]
        linear_combination (norm := noncomm_ring) -(P * diagonal (f ∘ d) * e' * diagonal (g ∘ d) * P')
  have q : ∀ f, P'ᵀ * P' * F f = P'ᵀ * diagonal (f ∘ d) * P' := fun f => by
    change _ * (P * diagonal (f ∘ d) * P') = _
    linear_combination (norm := noncomm_ring) P'ᵀ * e' * diagonal (f ∘ d) * P'
  refine ⟨⟨F, univ.image d, rfl, fun f g a => congrArg (P * diagonal · * P') (funext fun i => a _ (mem_image_of_mem _ (mem_univ i))),
    fun a m => ?_, fun f a => ?_, fun f => ?_, fun f => ?_, fun f a => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 m
    have k : P' *ᵥ P *ᵥ Pi.single i (1 : ℝ) = Pi.single i 1 := by rw [mulVec_mulVec, e', one_mulVec]
    refine ⟨P *ᵥ Pi.single i 1, fun z => ?_, ?_⟩
    · rw [z, mulVec_zero] at k
      simpa using congrFun k i
    · rw [← mulVec_mulVec, ← mulVec_mulVec, k, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]
  · rw [q]
    exact (PosDef.diagonal fun i => a _ (mem_image_of_mem _ (mem_univ i))).conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
  · have := congrArg transpose (q f)
    simp only [transpose_mul, transpose_transpose, diagonal_transpose] at this
    rw [this, q, mul_assoc]
  · change NormedSpace.exp (P * diagonal (f ∘ d) * P') = P * diagonal (Real.exp ∘ f ∘ d) * P'
    rw [← inv_eq_right_inv e, Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ e), exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
    rfl
  · change 0 ≤ (P * diagonal (f ∘ d) * P').trace
    rw [trace_mul_cycle, e', one_mul, trace_diagonal]
    exact sum_nonneg fun i _ => a _ (mem_image_of_mem _ (mem_univ i))

namespace w609625
variable (c : w609625 Q T) {a b : ℝ} {v : Fin n → ℝ}
theorem v987712 (h : T *ᵥ v = a • v) (f : ℝ → ℝ) : c.F f *ᵥ v = f a • v := by
  have : f = (fun x => (f x - f a) / (x - a)) * (_root_.id - a • 1) + f a • 1 := funext fun x => by
    by_cases e : x = a
    · simp [e]
    · simp [div_mul_cancel₀ _ (sub_ne_zero.2 e)]
  rw [congrArg c.F this, map_add, map_mul, map_sub, map_smul, map_smul, map_one, c.id, add_mulVec, ← mulVec_mulVec, sub_mulVec,
    smul_mulVec, smul_mulVec, one_mulVec, h, sub_self, mulVec_zero, zero_add]
open Classical in
def E (a : ℝ) : Matrix (Fin n) (Fin n) ℝ := c.F fun x => if x = a then 1 else 0
theorem w335017 (a : ℝ) (v : Fin n → ℝ) : T *ᵥ c.E a *ᵥ v = a • c.E a *ᵥ v := by
  rw [mulVec_mulVec, ← smul_mulVec, E, ← map_smul]
  refine congrArg (· *ᵥ v) ((congrArg (· * _) c.id.symm).trans ((map_mul _ _ _).symm.trans (c.ext _ _ fun x _ => ?_)))
  by_cases e : x = a <;> simp [e]
theorem w859079 (h : T *ᵥ v = a • v) : c.E a *ᵥ v = v := by rw [E, c.v987712 h, if_pos rfl, one_smul]
theorem w122294 (h : T *ᵥ v = a • v) (e : a ≠ b) : c.E b *ᵥ v = 0 := by rw [E, c.v987712 h, if_neg e, zero_smul]
theorem w258110 (h : a ∉ c.s) : c.E a = 0 := (c.ext _ 0 fun _ m => if_neg (ne_of_mem_of_not_mem m h)).trans (map_zero _)
theorem v509008 (h : T *ᵥ v = a • v) (z : v ≠ 0) : a ∈ c.s := by_contra fun m => z (by rw [← c.w859079 h, c.w258110 m, zero_mulVec])
theorem w086473 (v : Fin n → ℝ) : ∑ a ∈ c.s, c.E a *ᵥ v = v := by
  rw [← sum_mulVec]
  simp only [E]
  rw [← map_sum, c.ext _ 1 fun x m => by simp [m], map_one, one_mulVec]
include c in
theorem v777704 {M : Type} [AddCommMonoid M] {f g : (Fin n → ℝ) →+ M} (h : ∀ a ∈ c.s, ∀ v, T *ᵥ v = a • v → f v = g v) (v : Fin n → ℝ) :
    f v = g v := by
  rw [← c.w086473 v, map_sum, map_sum]
  exact sum_congr rfl fun a m => h a m _ (c.w335017 a v)
include c in
theorem ext' {M N : Matrix (Fin n) (Fin n) ℝ} (h : ∀ a ∈ c.s, ∀ v, T *ᵥ v = a • v → M *ᵥ v = N *ᵥ v) : M = N :=
  mulVec_injective (funext (c.v777704 (f := (mulVecLin M).toAddMonoidHom) (g := (mulVecLin N).toAddMonoidHom) h))
theorem w731930 {Q' T' M : Matrix (Fin n) (Fin n) ℝ} (c' : w609625 Q' T') {φ : ℝ → ℝ}
    (h : ∀ a ∈ c.s, ∀ v, T *ᵥ v = a • v → T' *ᵥ M *ᵥ v = φ a • M *ᵥ v) (f : ℝ → ℝ) : c'.F f * M = M * c.F (f ∘ φ) :=
  c.ext' fun a m v e => by rw [← mulVec_mulVec, ← mulVec_mulVec, c'.v987712 (h a m v e), c.v987712 e, mulVec_smul]; rfl
theorem w006465 {U : Submodule ℝ (Fin n → ℝ)} (h : ∀ x ∈ U, T *ᵥ x ∈ U) (f : ℝ → ℝ) : ∀ x ∈ U, c.F f *ᵥ x ∈ U := by
  rw [c.ext f (Polynomial.aeval (_root_.id : ℝ → ℝ) (Lagrange.interpolate c.s _root_.id f)) fun a m => by
    rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval, Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) m],
    ← Polynomial.aeval_algHom_apply, c.id]
  refine Polynomial.induction_on (motive := fun p => ∀ x ∈ U, Polynomial.aeval T p *ᵥ x ∈ U) _ (fun a x m => ?_)
    (fun p q a b x m => ?_) fun k a b x m => ?_
  · rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact U.smul_mem _ m
  · rw [map_add, add_mulVec]; exact add_mem (a x m) (b x m)
  · rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec]; exact b _ (h x m)
end w609625
theorem w597312 {a : ℝ} {v : Fin n → ℝ} (h : Q.PosDef) (h' : (Q * T).PosDef) (e : T *ᵥ v = a • v) (z : v ≠ 0) : 0 < a := by
  have := h'.dotProduct_mulVec_pos z
  rw [← mulVec_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact (pos_iff_pos_of_mul_pos this).2 (h.dotProduct_mulVec_pos z)
theorem w115587 (h : Q.PosDef) (R : ℝ) {S : Set (Fin n → ℝ)} (c : IsClosed S) (b : ∀ x ∈ S, x ⬝ᵥ Q *ᵥ x ≤ R) : IsCompact S := by
  obtain ⟨P, P', -, e, rfl, -⟩ := w450089 h (T := 1) (by simp)
  refine ((isCompact_closedBall (0 : Fin n → ℝ) √R).image (f := P.mulVec) (by fun_prop)).of_isClosed_subset c fun x m =>
    ⟨P' *ᵥ x, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).2 fun i => Real.abs_le_sqrt ?_),
      by rw [mulVec_mulVec, e, one_mulVec]⟩
  have := b x m
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  exact ((sq _).trans_le (single_le_sum (f := fun i => (P' *ᵥ x) i * (P' *ᵥ x) i) (fun i _ => mul_self_nonneg _) (mem_univ i))).trans this

end w581521.L
