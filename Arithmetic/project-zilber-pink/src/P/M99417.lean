import Mathlib

set_option autoImplicit false
namespace w581521.w608183.w760293
open Matrix Polynomial
variable {n : ℕ}
theorem w889202 {A : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} : z ∈ spectrum ℂ A ↔ ∃ x ≠ 0, A *ᵥ x = z • x := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
theorem w182879 {R : Type} [CommRing R] [Algebra R ℂ] {A : Matrix (Fin n) (Fin n) ℂ} (h : IsIntegral R A) {z : ℂ} (m : z ∈ spectrum ℂ A) :
    IsIntegral R z := by
  obtain ⟨p, p1, p2⟩ := h
  have := spectrum.subset_polynomial_aeval A (p.map (algebraMap R ℂ)) ⟨z, m, rfl⟩
  rw [aeval_map_algebraMap, show aeval A p = 0 from p2] at this
  obtain ⟨x, d, e⟩ := w889202.1 this
  rw [zero_mulVec] at e
  exact ⟨p, p1, (eval_map _ _).symm.trans ((smul_eq_zero.1 e.symm).resolve_right d)⟩
theorem w216860 {A : Matrix (Fin n) (Fin n) ℂ} (h : IsIntegral ℤ A) : IsIntegral ℤ A.trace := by
  rw [trace_eq_sum_roots_charpoly]
  exact (integralClosure ℤ ℂ).multiset_sum_mem fun z m => w182879 h (mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots m))
theorem w329513 {R : Type} [CommRing R] [Algebra R ℂ] (A : Matrix (Fin n) (Fin n) R) : IsIntegral R (A.map (algebraMap R ℂ)) :=
  A.isIntegral.map (Algebra.ofId R ℂ).mapMatrix
theorem w110703 {m : ℕ} {ψ : Matrix (Fin m) (Fin n) ℂ} {X : Matrix (Fin n) (Fin n) ℂ} {Y : Matrix (Fin m) (Fin m) ℂ} (h : IsIntegral ℤ Y) (e : ψ * X = Y * ψ)
    (i : ∀ a, ψ *ᵥ a = 0 → X *ᵥ a = 0) : IsIntegral ℤ X := by
  obtain ⟨p, p1, p2⟩ := h
  have k : ∀ p : ℤ[X], ψ * aeval X p = aeval Y p * ψ := fun p => p.induction_on (fun a => by
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
    (fun p q a b => by rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]) fun k a b => by
      rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, aeval_X, aeval_X, ← Matrix.mul_assoc, b, Matrix.mul_assoc, e, Matrix.mul_assoc]
  refine ⟨Polynomial.X * p, monic_X.mul p1, show aeval X _ = 0 from ext_iff_mulVec.2 fun a => ?_⟩
  rw [map_mul, aeval_X, ← mulVec_mulVec, zero_mulVec]
  exact i _ (by rw [mulVec_mulVec, k, show aeval Y p = 0 from p2, Matrix.zero_mul, zero_mulVec])
open scoped ComplexOrder in
theorem w065107 {Q A : Matrix (Fin n) (Fin n) ℂ} (q : Q.PosDef) (h : Aᴴ * Q = Q * A) {z : ℂ} (m : z ∈ spectrum ℂ A) : star z = z := by
  obtain ⟨x, d, e⟩ := w889202.1 m
  refine mul_right_cancel₀ (q.dotProduct_mulVec_pos d).ne' ?_
  have := congrArg (star x ⬝ᵥ · *ᵥ x) h
  simp only [← mulVec_mulVec, dotProduct_mulVec (star x) Aᴴ, ← star_mulVec, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul] at this
  exact this
theorem w397363 (S : Set ℂ) (f : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ star z = z ∧ ∀ σ : ℂ ≃+* ℂ, σ z ∈ S) : ∃ F : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ F ∧ (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ S ⊆ F := by
  have := f.to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin fun z m => (h z m).1, fun z m σ => ?_, IntermediateField.subset_adjoin _ _⟩
  induction m using IntermediateField.adjoin_induction with
  | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ ((h z m).2.2 σ), (h z m).2.1⟩
  | algebraMap a => simp
  | add a b _ _ p q => exact ⟨by rw [map_add]; exact add_mem p.1 q.1, by rw [star_add, p.2, q.2]⟩
  | inv a _ p => exact ⟨by rw [map_inv₀]; exact inv_mem p.1, by rw [star_inv₀, p.2]⟩
  | mul a b _ _ p q => exact ⟨by rw [map_mul]; exact mul_mem p.1 q.1, by rw [star_mul', p.2, q.2]⟩
open scoped ComplexOrder in
theorem w901007 {M : Matrix (Fin n) (Fin n) ℝ} {ω : Matrix (Fin n) (Fin n) ℚ} (q : (M.map Complex.ofReal).PosDef)
    (h : (ω.map (Rat.cast : ℚ → ℝ))ᵀ * M = M * ω.map (Rat.cast : ℚ → ℝ)) {z : ℂ} (m : z ∈ spectrum ℂ (ω.map (Rat.cast : ℚ → ℂ))) :
    star z = z := w065107 q (Matrix.ext fun i j => by
  simpa [Matrix.mul_apply] using congrArg Complex.ofReal (congrFun₂ h i j)) m
theorem w662402 (m : ℤ) : IsIntegral ℤ (m : ℂ) := eq_intCast (algebraMap ℤ ℂ) m ▸ isIntegral_algebraMap
theorem w893366 (T : Matrix (Fin n) (Fin n) ℤ) {x : Fin n → ℂ} (h : ∀ i, IsIntegral ℤ (x i)) (i : Fin n) :
    IsIntegral ℤ ((T.map (Int.cast : ℤ → ℂ) *ᵥ x) i) :=
  show IsIntegral ℤ (∑ k, (T i k : ℂ) * x k) from IsIntegral.sum _ fun k _ => (w662402 _).mul (h k)
end w581521.w608183.w760293
