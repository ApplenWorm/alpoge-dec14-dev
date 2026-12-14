import P.M95339

namespace w217432.w554128

variable {p : ℕ} [Fact p.Prime]

instance w612507 : IsAlgClosure ℚ w340002 := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance w962265 : IsGalois ℚ w340002 := IsAlgClosure.isGalois ℚ w340002

noncomputable def w107386 : RingAut w340002 →* (w340002 ≃ₐ[ℚ] w340002) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem w242266 (S : Finset w340002) : ∃ (L : w870640) (_ : FiniteDimensional ℚ L)
    (r : RingAut w340002 →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L), (r g y : w340002) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set w340002)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance, (AlgEquiv.restrictNormalHom L).comp w107386,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set w340002) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem w051271 (S : Finset w340002) (g : RingAut w340002) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := w242266 S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end w217432.w554128
