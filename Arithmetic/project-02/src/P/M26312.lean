import P.M83051

namespace w439130.w902588

open scoped Classical TensorProduct

private lemma w436174 {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {a : A} (ha : a ≠ 0) :
    ∃ φ : A →ₐ[k] k, φ a ≠ 0 := by
  have w513829 : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := w513829.out Ideal.isRadical_bot
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by
    rw [hbot, Ideal.mem_bot]
    exact ha
  rw [Ideal.jacobson, Ideal.mem_sInf] at hmem
  push Not at hmem
  obtain ⟨m, ⟨-, hm⟩, ham⟩ := hmem
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k _) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), fun h0 => ham ?_⟩
  have h1 : e.symm (Ideal.Quotient.mk m a) = e.symm 0 := by
    rw [map_zero]
    exact h0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact e.symm.injective h1

private lemma w883775 {k A B ι : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (b : Module.Basis ι k B) (φ : A →ₐ[k] k) (x : A ⊗[k] B) (i : ι) :
    b.repr (Algebra.TensorProduct.productMap ((Algebra.ofId k B).comp φ) (AlgHom.id k B) x) i =
      φ ((Algebra.TensorProduct.basis A b).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    simp [Algebra.TensorProduct.productMap_apply_tmul, ← Algebra.smul_def]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma w630600 {k A B : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B]
    [Algebra k B] {x y : A ⊗[k] B} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra! hxy
  obtain ⟨hx, hy⟩ := hxy
  let b := Module.Free.chooseBasis k B
  let e := Algebra.TensorProduct.basis A b
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ((LinearEquiv.map_ne_zero_iff e.repr).mpr hx)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ((LinearEquiv.map_ne_zero_iff e.repr).mpr hy)
  obtain ⟨φ, hφ⟩ := w436174 (k := k) (mul_ne_zero hi hj)
  rw [map_mul] at hφ
  let ψ := Algebra.TensorProduct.productMap ((Algebra.ofId k B).comp φ) (AlgHom.id k B)
  have hψ : ψ x * ψ y = 0 := by rw [← map_mul, h, map_zero]
  rcases mul_eq_zero.mp hψ with h0 | h0
  · have := w883775 b φ x i
    rw [h0, map_zero, Finsupp.zero_apply] at this
    exact left_ne_zero_of_mul hφ this.symm
  · have := w883775 b φ y j
    rw [h0, map_zero, Finsupp.zero_apply] at this
    exact right_ne_zero_of_mul hφ this.symm

private lemma w472623 {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    (b : Module.Basis ι k F) (A : Subalgebra k F) (z : F ⊗[k] F)
    (hz : ∀ i, (Algebra.TensorProduct.basis F b).repr z i ∈ A) :
    ∃ z' : A ⊗[k] F, Algebra.TensorProduct.map A.val (AlgHom.id k F) z' = z := by
  let e := Algebra.TensorProduct.basis F b
  refine ⟨(e.repr z).support.sum fun i => (⟨e.repr z i, hz i⟩ : A) ⊗ₜ[k] b i, ?_⟩
  conv_rhs => rw [← e.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [e, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul']

theorem w219493 : w276250 := by
  intro _ k F _ _ _ hC
  have := hC.w026728
  have : Nontrivial (F ⊗[k] F) :=
    (Algebra.TensorProduct.lmul' k : F ⊗[k] F →ₐ[k] F).toRingHom.domain_nontrivial
  have : NoZeroDivisors (F ⊗[k] F) := by
    refine ⟨fun {x y} h => ?_⟩
    let b := Module.Free.chooseBasis k F
    let e := Algebra.TensorProduct.basis F b
    let A : Subalgebra k F := Algebra.adjoin k (((e.repr x).frange ∪ (e.repr y).frange : Finset F) : Set F)
    have : Algebra.FiniteType k A :=
      (Subalgebra.fg_iff_finiteType A).mp (Subalgebra.fg_adjoin_finset _)
    have w721131 : ∀ (z : F ⊗[k] F), (∀ c ∈ (e.repr z).frange, c ∈ A) → ∀ i, e.repr z i ∈ A := by
      intro z hz i
      by_cases h0 : e.repr z i = 0
      · rw [h0]
        exact zero_mem A
      · exact hz _ (Finsupp.mem_frange.mpr ⟨h0, i, rfl⟩)
    obtain ⟨x', hx'⟩ := w472623 b A x (w721131 x fun c hc =>
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ hc)))
    obtain ⟨y', hy'⟩ := w472623 b A y (w721131 y fun c hc =>
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ hc)))
    have hinj : Function.Injective (Algebra.TensorProduct.map A.val (AlgHom.id k F)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := F) A.val.toLinearMap
        Subtype.val_injective
    have hmul : x' * y' = 0 := hinj (by rw [map_mul, hx', hy', h, map_zero])
    rcases w630600 hmul with h0 | h0
    · left
      rw [← hx', h0, map_zero]
    · right
      rw [← hy', h0, map_zero]
  exact NoZeroDivisors.to_isDomain _

end w439130.w902588
