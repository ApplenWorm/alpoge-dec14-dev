import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.F.w927262
open MvPolynomial TensorProduct
variable {k L V : Type} [Field k] [Field L]

theorem v975481 [Algebra k L] {P : Ideal (MvPolynomial V k)} {f : MvPolynomial V L} (h : f ∉ P.map (map (algebraMap k L))) :
    ∃ p ∉ P, ∀ x : V → k, eval (algebraMap k L ∘ x) f = 0 → eval x p = 0 := by
  have b := Module.Basis.ofVectorSpace k L
  obtain ⟨F, rfl⟩ : ∃ F : _ →₀ MvPolynomial V k, f = F.sum fun i p => C (b i) * map (algebraMap k L) p := by
    clear h
    induction f using MvPolynomial.induction_on' with
    | monomial s a =>
      refine ⟨(b.repr a).mapRange (monomial s) (map_zero _), ?_⟩
      rw [Finsupp.sum_mapRange_index fun _ => by simp]
      conv_lhs => rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply, map_finsuppSum]
      exact Finsupp.sum_congr fun i _ => by rw [map_monomial, C_mul_monomial, Algebra.smul_def, mul_comm]
    | add p q x y =>
      obtain ⟨F, rfl⟩ := x
      obtain ⟨G, rfl⟩ := y
      exact ⟨F + G, (Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [map_add, mul_add]).symm⟩
  obtain ⟨i, m, n⟩ : ∃ i ∈ F.support, F i ∉ P := by_contra fun q => h (sum_mem fun i m =>
    Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (by_contra fun z => q ⟨i, m, z⟩)))
  refine ⟨F i, n, fun x z => linearIndependent_iff'.1 b.linearIndependent F.support (fun i => eval x (F i)) ?_ i m⟩
  rw [Finsupp.sum, map_sum] at z
  refine (Finset.sum_congr rfl fun j _ => ?_).trans z
  rw [map_mul, eval_C, eval_map, ← eval₂_comp, Algebra.smul_def, mul_comm]

theorem up [IsAlgClosed k] [Finite V] (ψ : k →+* L) {P : Ideal (MvPolynomial V k)} (h : P.IsPrime) : (P.map (map ψ)).IsPrime := by
  let _ := ψ.toAlgebra
  have n : ∀ p, (∀ x ∈ zeroLocus k P, eval x p = 0) → p ∈ P := fun p q =>
    h.radical.le ((vanishingIdeal_zeroLocus_eq_radical (K := k) P).le (mem_vanishingIdeal_iff.2 q))
  have z : ∀ x ∈ zeroLocus k P, P.map (map ψ) ≤ RingHom.ker (eval (ψ ∘ x)) := fun x m => Ideal.map_le_iff_le_comap.2 fun p q => by
    rw [Ideal.mem_comap, RingHom.mem_ker, eval_map, ← eval₂_comp, show eval x p = 0 from m p q, map_zero]
  refine ⟨fun t => h.one_notMem (n 1 fun x m => (one_ne_zero ((map_one _).symm.trans (z x m (t.ge Submodule.mem_top)))).elim),
    fun {f g} m => by_contra fun q => ?_⟩
  obtain ⟨p, p1, p2⟩ := v975481 (not_or.1 q).1
  obtain ⟨r, r1, r2⟩ := v975481 (not_or.1 q).2
  refine (h.mem_or_mem (n (p * r) fun x w => ?_)).elim p1 r1
  rw [map_mul]
  exact mul_eq_zero.2 ((mul_eq_zero.1 ((map_mul _ f g).symm.trans (z x w m))).imp (p2 x) (r2 x))

theorem v927822 {k₀ k₁ : Type} [Field k₀] [Field k₁] (φ₀ : k →+* k₀) (φ₁ : k →+* k₁) :
    ∃ (L : Type) (_ : Field L) (w652736 : k₀ →+* L) (ψ₁ : k₁ →+* L), w652736.comp φ₀ = ψ₁.comp φ₁ := by
  let _ := φ₀.toAlgebra
  let _ := φ₁.toAlgebra
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k k₀ k₁ φ₀.injective φ₁.injective
  obtain ⟨M, _⟩ := Ideal.exists_maximal (k₀ ⊗[k] k₁)
  exact ⟨_, Ideal.Quotient.field M, (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom,
    congrArg (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap⟩

theorem v817012 {A B : Type} [CommRing A] [CommRing B] (φ : k →+* A) (ψ : A →+* B) (I : Ideal (MvPolynomial V k)) :
    (I.map (map φ)).map (map ψ) = I.map (map (ψ.comp φ)) := by
  rw [Ideal.map_map, show (map ψ).comp (map φ) = map (ψ.comp φ) from RingHom.ext (map_map φ ψ)]

end w675311.F.w927262
