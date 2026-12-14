import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Set.Card

noncomputable section
namespace w403962.w578840
open IntermediateField Module

theorem w140282 {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [Algebra k Ω] (t y w : Ω)
    [FiniteDimensional k⟮t⟯ Ω] (hy : k⟮t, y⟯ = ⊤) :
    {c : k | k⟮t, w + algebraMap k Ω c * y⟯ ≠ ⊤}.Finite ∧
      {c : k | k⟮t, w + algebraMap k Ω c * y⟯ ≠ ⊤}.ncard ≤ finrank k⟮t⟯ Ω ^ 2 := by
  classical
  set E := k⟮t⟯
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsSeparable E Ω := Algebra.IsSeparable.of_integral E Ω
  set A := AlgebraicClosure E
  have hA : ∀ x : Ω, ((minpoly E x).map (algebraMap E A)).Splits := fun _ ↦ IsAlgClosed.splits _
  have hprim : ∀ z : Ω, k⟮t, z⟯ = ⊤ ↔ Function.Injective fun φ : Ω →ₐ[E] A ↦ φ z := fun z ↦ by
    rw [← adjoin_simple_adjoin_simple, restrictScalars_eq_top_iff,
      Field.primitive_element_iff_algHom_eq_of_eval' E A hA]
  set S := {c : k | k⟮t, w + algebraMap k Ω c * y⟯ ≠ ⊤}
  have key : ∀ c ∈ S, ∃ p : (Ω →ₐ[E] A) × (Ω →ₐ[E] A),
      p.1 (w + algebraMap k Ω c * y) = p.2 (w + algebraMap k Ω c * y) ∧ p.1 ≠ p.2 := by
    intro c hc
    obtain ⟨φ, ψ, h, w713276⟩ := Function.not_injective_iff.mp fun h ↦ hc ((hprim _).mpr h)
    exact ⟨(φ, ψ), h, w713276⟩
  have : Nonempty (Ω →ₐ[E] A) := ⟨IsAlgClosed.lift⟩
  choose! f hf using key
  have hd : ∀ (φ : Ω →ₐ[E] A) (c : k),
      φ (w + algebraMap k Ω c * y) = φ w + algebraMap E A (algebraMap k E c) * φ y := by
    intro φ c
    rw [map_add, map_mul, IsScalarTower.algebraMap_apply k E Ω, AlgHom.commutes]
  have hinj : S.InjOn f := by
    intro c hc c' hc' w626819
    obtain ⟨h1, w713276⟩ := hf c hc
    obtain ⟨h2, -⟩ := hf c' hc'
    rw [← w626819] at h2
    rw [hd, hd] at h1 h2
    have hy' : (f c).1 y - (f c).2 y ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ w713276 ((hprim y).mp hy h)
    have hmul : (algebraMap E A (algebraMap k E c) - algebraMap E A (algebraMap k E c')) *
        ((f c).1 y - (f c).2 y) = 0 := by linear_combination h1 - h2
    have := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy')
    exact (algebraMap k E).injective ((algebraMap E A).injective this)
  have hfin : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  refine ⟨hfin, ?_⟩
  rw [← hinj.ncard_image]
  calc (f '' S).ncard ≤ Nat.card ((Ω →ₐ[E] A) × (Ω →ₐ[E] A)) := Set.ncard_le_card _
    _ = finrank E Ω ^ 2 := by rw [Nat.card_prod, AlgHom.natCard_of_splits E Ω A hA, sq]

end w403962.w578840
