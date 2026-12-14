module

public import P.M55825
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace w920300

open scoped Classical

open Module

namespace w011908

theorem v197494 {H W : Type*} [Group H] [Fintype H] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ H W) (U : Subrepresentation τ) :
    ∃ K : Subrepresentation τ, IsCompl U.toSubmodule K.toSubmodule := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U.toSubmodule
  let p : W →ₗ[ℂ] W := U.toSubmodule.subtype ∘ₗ U.toSubmodule.linearProjOfIsCompl C hC
  let π : W →ₗ[ℂ] W := (Fintype.card H : ℂ)⁻¹ • ∑ h : H, τ h ∘ₗ p ∘ₗ τ h⁻¹
  have w573408 : ∀ w, p w ∈ U.toSubmodule := fun w => Submodule.coe_mem _
  have w429728 : ∀ u ∈ U.toSubmodule, p u = u := fun u hu =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hC ⟨u, hu⟩)
  have hπ : ∀ w, π w = (Fintype.card H : ℂ)⁻¹ • ∑ h : H, τ h (p (τ h⁻¹ w)) := fun w => by
    simp [π]
  have w741689 : ∀ w, π w ∈ U.toSubmodule := fun w => by
    rw [hπ]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun h _ => U.apply_mem_toSubmodule h (w573408 _))
  have w054934 : ∀ u ∈ U.toSubmodule, π u = u := by
    intro u hu
    have key : ∀ h : H, τ h (p (τ h⁻¹ u)) = u := fun h => by
      rw [w429728 _ (U.apply_mem_toSubmodule _ hu), ← Module.End.mul_apply, ← map_mul,
        mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hπ]
    simp only [key, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  have w236359 : ∀ g w, π (τ g w) = τ g (π w) := by
    intro g w
    rw [hπ, hπ, map_smul, map_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft g) (fun h => τ g (τ h (p (τ h⁻¹ w))))
      (fun k => τ k (p (τ k⁻¹ (τ g w)))) ?_).symm
    intro h
    simp [map_mul, Module.End.mul_apply, mul_inv_rev]
  refine ⟨⟨LinearMap.ker π, fun g w hw => ?_⟩, ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hw ⊢
    rw [w236359, hw, map_zero]
  · rw [Submodule.disjoint_def]
    intro u hu hk
    rw [LinearMap.mem_ker] at hk
    rw [← w054934 u hu]
    exact hk
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    have hw : w = π w + (w - π w) := by abel
    rw [hw]
    refine Submodule.add_mem_sup (w741689 w) ?_
    rw [LinearMap.mem_ker, map_sub, w054934 _ (w741689 w), sub_self]

theorem w274822 {H W : Type*} [Monoid H] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ H W) (U K : Subrepresentation τ)
    (hUK : IsCompl U.toSubmodule K.toSubmodule) (g : H) :
    LinearMap.trace ℂ W (τ g) =
      LinearMap.trace ℂ U.toSubmodule (U.toRepresentation g) +
        LinearMap.trace ℂ K.toSubmodule (K.toRepresentation g) := by
  let e := Submodule.prodEquivOfIsCompl _ _ hUK
  have hc : e.conj (LinearMap.prodMap (U.toRepresentation g) (K.toRepresentation g)) = τ g := by
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    obtain ⟨a, b⟩ := x
    simp [e, Submodule.coe_prodEquivOfIsCompl', Subrepresentation.toRepresentation,
      LinearMap.restrict_apply, map_add]
  rw [← hc, LinearMap.trace_conj', LinearMap.trace_prodMap']

end w011908

theorem w160243 {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hW : Nontrivial W) (w418967 : ¬ w301290 τ) :
    ∃ (W₁ W₂ : Type) (_ : AddCommGroup W₁) (_ : Module ℂ W₁) (_ : FiniteDimensional ℂ W₁)
      (_ : AddCommGroup W₂) (_ : Module ℂ W₂) (_ : FiniteDimensional ℂ W₂)
      (τ₁ : Representation ℂ H W₁) (τ₂ : Representation ℂ H W₂),
      finrank ℂ W₁ < finrank ℂ W ∧ finrank ℂ W₂ < finrank ℂ W ∧
        ∀ h : H, τ.character h = τ₁.character h + τ₂.character h := by
  have hex : ∃ U : Submodule ℂ W, (∀ h : H, ∀ u ∈ U, τ h u ∈ U) ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra hcon
    refine w418967 ⟨hW, fun U hU => ?_⟩
    by_contra h2
    exact hcon ⟨U, hU, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
  obtain ⟨U, hU, hbot, htop⟩ := hex
  let U' : Subrepresentation τ := ⟨U, fun g _ w573381 => hU g _ w573381⟩
  obtain ⟨K, hK⟩ := w011908.v197494 τ U'
  refine ⟨U, K.toSubmodule, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, U'.toRepresentation, K.toRepresentation,
    Submodule.finrank_lt htop, ?_,
    fun h => w011908.w274822 τ U' K hK h⟩
  refine Submodule.finrank_lt fun w387574 => hbot ?_
  have hd := hK.disjoint
  rw [w387574] at hd
  exact disjoint_top.1 hd

end w920300
