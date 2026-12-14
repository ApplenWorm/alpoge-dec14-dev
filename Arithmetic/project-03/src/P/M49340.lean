import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w817209

open scoped TensorProduct

theorem w128764 {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [Algebra k E] [IsScalarTower k K E]
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) {β : E}
    (hβ : IsIntegral k β) : (minpoly k β).map (algebraMap k K) = minpoly K β := by
  refine minpoly.map_algebraMap hβ ?_
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  have hdvd : minpoly K β ∣ (minpoly k β).map (algebraMap k K) :=
    minpoly.dvd_map_of_isScalarTower k K β
  have hint := Polynomial.isIntegral_coeff_of_dvd (minpoly k β) (minpoly K β)
    (minpoly.monic hβ) (minpoly.monic hβ.tower_top) hdvd n
  obtain ⟨c, hc⟩ := hK _ hint.isAlgebraic
  exact ⟨c, hc⟩

theorem w160493 {k K k' : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Field k'] [Algebra k k'] [FiniteDimensional k k']
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    IsDomain (k' ⊗[k] K) := by
  let ι : k' →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let A : IntermediateField k (AlgebraicClosure K) := ι.fieldRange
  let e : k' ≃ₐ[k] A := AlgEquiv.ofInjectiveField ι
  let pb := Field.powerBasisOfFiniteOfSeparable k k'
  have hβ : IsIntegral k (ι pb.gen) := pb.isIntegral_gen.map ι
  have w795580 : (minpoly K (ι pb.gen)).natDegree = pb.dim := by
    rw [← w128764 hK hβ, Polynomial.natDegree_map, minpoly.algHom_eq ι ι.injective,
      pb.natDegree_minpoly]
  have w745081 : LinearIndependent K (A.val ∘ (pb.basis.map e.toLinearEquiv)) := by
    have h := (linearIndependent_pow (K := K) (ι pb.gen)).comp (Fin.cast w795580.symm)
      (Fin.cast_injective _)
    convert h using 1
    funext i
    simp only [Function.comp_apply, Module.Basis.map_apply, PowerBasis.coe_basis]
    rw [← map_pow]
    rfl
  have H : A.LinearDisjoint K := IntermediateField.LinearDisjoint.of_basis_left _ w745081
  have := H.isDomain
  exact (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain

theorem w506168 {k K R S ι : Type} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (b : Module.Basis ι k K) (f : R →ₐ[k] S) (z : R ⊗[k] K) (i : ι) :
    (Algebra.TensorProduct.basis S b).repr (Algebra.TensorProduct.map f (AlgHom.id k K) z) i =
      f ((Algebra.TensorProduct.basis R b).repr z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul r m => simp [Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy => simp [hx, hy]

theorem v232593 {k K Ω : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field Ω]
    [Algebra k Ω] (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    IsDomain (Ω ⊗[k] K) := by
  classical
  let b := Module.Free.chooseBasis k K
  let B := Algebra.TensorProduct.basis Ω b
  have hB : ∀ z : Ω ⊗[k] K, z ≠ 0 → ∃ i, B.repr z i ≠ 0 := by
    intro z hz
    by_contra h
    push Not at h
    exact hz (B.repr.injective (by ext i; simp [h i]))
  have : Nontrivial (Ω ⊗[k] K) := by
    obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex k K) := b.index_nonempty
    exact ⟨⟨B i, 0, B.ne_zero i⟩⟩
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy => ?_⟩
  by_contra w713276
  push Not at w713276
  obtain ⟨i, hi⟩ := hB x w713276.1
  obtain ⟨j, hj⟩ := hB y w713276.2
  let s : Finset Ω := (B.repr x).support.image (B.repr x) ∪ (B.repr y).support.image (B.repr y)
  let A : Subalgebra k Ω := Algebra.adjoin k (s : Set Ω)
  have hmem : ∀ z : Ω ⊗[k] K, (z = x ∨ z = y) → ∀ l, B.repr z l ∈ A := by
    intro z hz l
    by_cases hl : B.repr z l = 0
    · rw [hl]; exact A.zero_mem
    refine Algebra.subset_adjoin ?_
    rcases hz with rfl | rfl
    · exact Finset.mem_coe.2 (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hl)))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hl)))
  let φ := Algebra.TensorProduct.map A.val (AlgHom.id k K)
  let w418024 := Algebra.TensorProduct.basis A b
  have hlift : ∀ z : Ω ⊗[k] K, (∀ l, B.repr z l ∈ A) → ∃ w470140, φ w470140 = z := by
    intro z hz
    have hfin : (Function.support fun l => (⟨B.repr z l, hz l⟩ : A)).Finite := by
      refine (B.repr z).support.finite_toSet.subset ?_
      intro l hl
      simp only [Function.mem_support, ne_eq] at hl
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hl (Subtype.ext h0)
    refine ⟨w418024.repr.symm (Finsupp.ofSupportFinite _ hfin), B.repr.injective ?_⟩
    ext l
    rw [w506168 b A.val]
    change ((w418024.repr (w418024.repr.symm (Finsupp.ofSupportFinite _ hfin))) l : Ω) = _
    rw [LinearEquiv.apply_symm_apply, Finsupp.ofSupportFinite_coe]
  have hinj : ∀ w470140 : A ⊗[k] K, φ w470140 = 0 → w470140 = 0 := by
    intro w470140 hz
    refine w418024.repr.injective ?_
    ext l
    have h := w506168 b A.val w470140 l
    rw [hz] at h
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    simpa using h.symm
  obtain ⟨xA, hxA⟩ := hlift x (hmem x (Or.inl rfl))
  obtain ⟨w989778, hyA⟩ := hlift y (hmem y (Or.inr rfl))
  have w728137 : xA * w989778 = 0 := hinj _ (by rw [map_mul, hxA, hyA, hxy])
  let c : A := w418024.repr xA i * w418024.repr w989778 j
  have hc : c ≠ 0 := by
    intro h0
    have w573381 : (c : Ω) = B.repr x i * B.repr y j := by
      rw [← hxA, ← hyA, w506168 b A.val, w506168 b A.val]
      rfl
    rw [h0] at w573381
    exact mul_ne_zero hi hj (by rw [← w573381]; rfl)
  have : Algebra.FiniteType k A :=
    (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_adjoin_finset s)
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨m, hm, w672386⟩ : ∃ m : Ideal A, m.IsMaximal ∧ c ∉ m := by
    have w083319 := IsJacobsonRing.out' (⊥ : Ideal A) Ideal.isRadical_bot
    have hc' : c ∉ (⊥ : Ideal A).jacobson := by
      rw [w083319]; exact hc
    by_contra h
    push Not at h
    apply hc'
    rw [Ideal.jacobson, Submodule.mem_sInf]
    intro J w513829
    exact h J w513829.2
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : FiniteDimensional k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have := w160493 (k' := A ⧸ m) (K := K) hK
  let ψ := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k m) (AlgHom.id k K)
  have hψ : ψ xA * ψ w989778 = 0 := by rw [← map_mul, w728137, map_zero]
  have w721131 : ∀ w470140 : A ⊗[k] K, ψ w470140 = 0 → ∀ l, w418024.repr w470140 l ∈ m := by
    intro w470140 hz l
    have h := w506168 b (Ideal.Quotient.mkₐ k m) w470140 l
    rw [hz] at h
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm
  rcases mul_eq_zero.1 hψ with h | h
  · exact w672386 (m.mul_mem_right _ (w721131 xA h i))
  · exact w672386 (m.mul_mem_left _ (w721131 w989778 h j))

end w817209

theorem w817209 : w855401 := by
  intro _ k K _ _ _ _ _ hF Ω _ _
  exact w817209.v232593 hF.2

end w439130.w285463
