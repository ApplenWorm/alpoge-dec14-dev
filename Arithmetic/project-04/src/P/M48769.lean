import P.M32390

namespace w439130.w772194.w554757

open MvPolynomial TensorProduct

theorem w728790 {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    (h : Function.Surjective (algebraMap A B)) {ι : Type*} (g : ι → A)
    (hg : Ideal.span (Set.range g) = RingHom.ker (algebraMap A B)) :
    Function.Exact
      (Finsupp.linearCombination B fun j => (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A (g j))
      (KaehlerDifferential.mapBaseChange R A B) := by
  have hgk : ∀ j, algebraMap A B (g j) = 0 := fun j => by
    rw [← RingHom.mem_ker, ← hg]
    exact Ideal.subset_span ⟨j, rfl⟩
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ LinearMap.range (KaehlerDifferential.kerCotangentToTensor R A B) := by
      rw [KaehlerDifferential.range_kerCotangentToTensor R A B h]
      exact hx
    obtain ⟨y, rfl⟩ := hx'
    clear hx
    obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    refine (?_ : ∀ z ∈ Ideal.span (Set.range g), (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A z ∈
      LinearMap.range (Finsupp.linearCombination B fun j =>
        (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A (g j))) z (hg ▸ hz)
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨Finsupp.single j 1, by simp⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, TensorProduct.tmul_add]
      exact add_mem hx hy
    | smul a x hxI hx =>
      have hx0 : algebraMap A B x = 0 := by
        rw [← RingHom.mem_ker, ← hg]
        exact hxI
      have : (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A (a • x) =
          algebraMap A B a • ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A x) := by
        rw [smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul, algebraMap_smul, TensorProduct.smul_tmul' x, Algebra.smul_def,
          mul_one, hx0, TensorProduct.zero_tmul, add_zero]
      rw [this]
      exact Submodule.smul_mem _ _ hx
  · rintro _ ⟨c, rfl⟩
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, LinearMap.mem_ker] at *; rw [hc, hd, add_zero]
    | single j b => simp [hgk]

variable {k : Type} [Field k] {N : ℕ}

theorem w122688 {S F : Type} [CommRing S] [Algebra k S] [Field F] [Algebra k F]
    [Algebra S F] [IsScalarTower k S F] (π : MvPolynomial (Fin N) k →ₐ[k] S)
    (hπ : Function.Surjective π) {ι : Type} (g : ι → MvPolynomial (Fin N) k)
    (hg : Ideal.span (Set.range g) = RingHom.ker π) :
    Module.finrank F (Submodule.span F
        (Set.range fun j => w815964 ((IsScalarTower.toAlgHom k S F).comp π) (g j))) +
      Module.finrank F (F ⊗[S] Ω[S⁄k]) = N := by
  classical
  let _ : Algebra (MvPolynomial (Fin N) k) S := π.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin N) k) S :=
    IsScalarTower.of_algebraMap_eq fun r => (π.commutes r).symm
  have hsurj : Function.Surjective (algebraMap (MvPolynomial (Fin N) k) S) := hπ
  have hex := w728790 (R := k) hsurj g hg
  have hms := KaehlerDifferential.mapBaseChange_surjective k (MvPolynomial (Fin N) k) S hsurj
  set f₁ := (Finsupp.linearCombination S fun j =>
    (1 : S) ⊗ₜ[MvPolynomial (Fin N) k] KaehlerDifferential.D k _ (g j)).baseChange F with hf₁
  set m := (KaehlerDifferential.mapBaseChange k (MvPolynomial (Fin N) k) S).baseChange F with hm₁
  have hex' : Function.Exact f₁ m := by
    have := _root_.lTensor_exact F hex hms
    rw [hf₁, hm₁, LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact this
  have hm : Function.Surjective m := by
    rw [hm₁, LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective _ hms
  let B := Algebra.TensorProduct.basis F
    (Algebra.TensorProduct.basis S (KaehlerDifferential.mvPolynomialBasis k (Fin N)))
  have := Module.Finite.of_basis B
  have hrank := LinearMap.finrank_range_add_finrank_ker m
  rw [LinearMap.range_eq_top.mpr hm, finrank_top, Module.finrank_eq_card_basis B,
    Fintype.card_fin] at hrank
  suffices Module.finrank F (Submodule.span F
      (Set.range fun j => w815964 ((IsScalarTower.toAlgHom k S F).comp π) (g j))) =
      Module.finrank F (LinearMap.ker m) by omega
  rw [LinearMap.exact_iff.mp hex']
  have w477261 : LinearMap.range f₁ = Submodule.span F (Set.range fun j =>
      (1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[MvPolynomial (Fin N) k] KaehlerDifferential.D k _ (g j))) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x with
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul a c =>
        rw [hf₁, LinearMap.baseChange_tmul]
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c d hc hd => rw [map_add, TensorProduct.tmul_add]; exact add_mem hc hd
        | single j s =>
          rw [Finsupp.linearCombination_single, ← TensorProduct.smul_tmul,
            ← mul_one (s • a), ← smul_eq_mul, ← TensorProduct.smul_tmul']
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨1 ⊗ₜ Finsupp.single j 1, by simp [hf₁]⟩
  have w102701 : Submodule.map B.equivFun.toLinearMap (Submodule.span F (Set.range fun j =>
      (1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[MvPolynomial (Fin N) k] KaehlerDifferential.D k _ (g j)))) =
      Submodule.span F
        (Set.range fun j => w815964 ((IsScalarTower.toAlgHom k S F).comp π) (g j)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine congrArg (fun f => Submodule.span F (Set.range f))
      (_root_.funext fun j => _root_.funext fun i => ?_)
    simp [B, w815964, Module.Basis.equivFun_apply, RingHom.algebraMap_toAlgebra]
  rw [w477261, ← w102701, LinearEquiv.finrank_map_eq]

end w439130.w772194.w554757
