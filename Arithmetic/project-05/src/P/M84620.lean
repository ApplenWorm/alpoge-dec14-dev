module
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section
namespace w387988.w430892.w578328
open MvPolynomial TensorProduct

variable {E K L M : Type} [Field E] [Field K] [Field L] [Field M] [Algebra E K] [Algebra E L] [Algebra E M]
  (i : K →ₐ[E] M) (j : L →ₐ[E] M)

theorem w027764 (hi : Function.Injective (Algebra.TensorProduct.productMap i j))
    {σ τ : Type} {y : σ → K} {z : τ → L} (hy : AlgebraicIndependent E y) (hz : AlgebraicIndependent E z) :
    AlgebraicIndependent E (Sum.elim (fun s => i (y s)) fun t => j (z t)) := by
  rw [algebraicIndependent_iff_injective_aeval] at hy hz ⊢
  let φ : MvPolynomial (σ ⊕ τ) E →ₐ[E] MvPolynomial σ E ⊗[E] MvPolynomial τ E :=
    aeval (Sum.elim (fun s => X s ⊗ₜ 1) fun t => 1 ⊗ₜ X t)
  let ψ : MvPolynomial σ E ⊗[E] MvPolynomial τ E →ₐ[E] MvPolynomial (σ ⊕ τ) E :=
    Algebra.TensorProduct.productMap (rename Sum.inl) (rename Sum.inr)
  have hψφ : ψ.comp φ = AlgHom.id E _ := by
    apply MvPolynomial.algHom_ext
    rintro (s | t) <;> simp [φ, ψ]
  have hφ : Function.Injective φ := Function.LeftInverse.injective (g := ψ) fun p =>
    DFunLike.congr_fun hψφ p
  have hfac : (aeval (Sum.elim (fun s => i (y s)) fun t => j (z t)) : MvPolynomial (σ ⊕ τ) E →ₐ[E] M) =
      (Algebra.TensorProduct.productMap i j).comp ((Algebra.TensorProduct.map (aeval y) (aeval z)).comp φ) := by
    apply MvPolynomial.algHom_ext
    rintro (s | t) <;> simp [φ]
  rw [hfac]
  exact hi.comp ((TensorProduct.map_injective_of_flat_flat (aeval y : MvPolynomial σ E →ₐ[E] K).toLinearMap
    (aeval z : MvPolynomial τ E →ₐ[E] L).toLinearMap hy hz).comp hφ)

theorem w300780 (hi : Function.Injective (Algebra.TensorProduct.productMap i j)) {h : ℕ}
    {l : Fin h → L} (hl : LinearIndependent E l) {κ : Fin h → K} (hs : ∑ u, i (κ u) * j (l u) = 0) : κ = 0 := by
  have h0 : ∑ u, κ u ⊗ₜ[E] l u = 0 := hi (by simpa [map_sum] using hs)
  funext u
  exact Fintype.linearIndependent_iff.1 (Module.Flat.linearIndependent_one_tmul (S := K) hl) κ
    (by simpa [TensorProduct.smul_tmul', smul_eq_mul] using h0) u

end w387988.w430892.w578328
