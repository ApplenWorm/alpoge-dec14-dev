import Statements.DedekindConjecture
import P.M72031

set_option autoImplicit false

namespace w638770

section
open NumberField IntermediateField

theorem w145054 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (e : A ≃+* B) (s : ℂ) :
    dedekindZeta A s = dedekindZeta B s := by
  let f : 𝓞 A ≃+* 𝓞 B := RingOfIntegers.mapRingEquiv e
  have hn : ∀ I : Ideal (𝓞 A), Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = Ideal.absNorm I := fun I => by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv I _ f rfl).toEquiv).symm
  let E : Ideal (𝓞 A) ≃ Ideal (𝓞 B) :=
    { toFun := fun I => I.map (f : 𝓞 A →+* 𝓞 B)
      invFun := fun J => J.comap (f : 𝓞 A →+* 𝓞 B)
      left_inv := fun I => Ideal.comap_map_of_bijective (f : 𝓞 A →+* 𝓞 B) f.bijective
      right_inv := fun J => Ideal.map_comap_of_surjective (f : 𝓞 A →+* 𝓞 B) f.surjective J }
  have hc : ∀ n : ℕ, Nat.card {I : Ideal (𝓞 A) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 B) // Ideal.absNorm J = n} := fun n =>
    Nat.card_congr (Equiv.subtypeEquiv E fun I => by
      change _ ↔ Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = n
      rw [hn])
  unfold dedekindZeta
  simp only [hc]

theorem w600904
    (H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K M : IntermediateField ℚ L),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  intro K M _ _ _ _
  let N : IntermediateField ℚ (AlgebraicClosure ℚ) := normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : FiniteDimensional ℚ ↥(K ⊔ M) := NumberField.to_finiteDimensional
  haveI : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : NumberField N := ⟨⟩
  haveI : Normal ℚ N := normalClosure.normal ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : IsGalois ℚ N := ⟨⟩
  have hN : K ⊔ M ≤ N := le_normalClosure _
  have hK : K ≤ N := le_sup_left.trans hN
  have hM : M ≤ N := le_sup_right.trans hN
  obtain ⟨g, hg, h⟩ := H N (restrict hK) (restrict hM)
  refine ⟨g, hg, fun s hs => ?_⟩
  have hs1 : lift (restrict hK ⊔ restrict hM) = K ⊔ M := by rw [lift_sup, lift_restrict, lift_restrict]
  have w344415 : lift (restrict hK ⊓ restrict hM) = K ⊓ M := by rw [lift_inf, lift_restrict, lift_restrict]
  rw [w145054 (restrict_algEquiv hK).toRingEquiv s, w145054 (restrict_algEquiv hM).toRingEquiv s,
    ← w145054 ((liftAlgEquiv _).trans (equivOfEq hs1)).toRingEquiv s,
    ← w145054 ((liftAlgEquiv _).trans (equivOfEq w344415)).toRingEquiv s]
  exact h s hs

theorem w893639
    (H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K M : Subfield L),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  refine w600904 fun L _ _ _ K M => ?_
  obtain ⟨g, hg, h⟩ := H L K.toSubfield M.toSubfield
  refine ⟨g, hg, fun s hs => ?_⟩
  have e := h s hs
  rw [← w145054 (RingEquiv.subfieldCongr (sup_toSubfield K M)) s,
    ← w145054 (RingEquiv.subfieldCongr (inf_toSubfield K M)) s] at e
  exact e

theorem w692599
    (H : ∀ (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)]
      [NumberField ↥(K ⊓ M)],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  intro K M _ _ _ _
  let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let eK := (K.equivMap φ).toRingEquiv
  let w717726 := (M.equivMap φ).toRingEquiv
  let w459056 := (((K ⊔ M).equivMap φ).trans (equivOfEq (IntermediateField.map_sup K M φ))).toRingEquiv
  let w790517 := (((K ⊓ M).equivMap φ).trans (equivOfEq (IntermediateField.map_inf K M φ))).toRingEquiv
  haveI := NumberField.of_ringEquiv _ _ eK
  haveI := NumberField.of_ringEquiv _ _ w717726
  haveI := NumberField.of_ringEquiv _ _ w459056
  haveI := NumberField.of_ringEquiv _ _ w790517
  obtain ⟨g, hg, h⟩ := H (K.map φ) (M.map φ)
  refine ⟨g, hg, fun s hs => ?_⟩
  rw [w145054 eK s, w145054 w717726 s, w145054 w459056 s, w145054 w790517 s]
  exact h s hs

end

theorem w765667 : DedekindConjecture.Compositum := by
  first
  | (refine w600904 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := w920300.w696083.w353361 L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine w600904 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := w920300.w696083.w353361 ℚ L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine w600904 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := w920300.w696083.w353361 L ℚ K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine w600904 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := w920300.w696083.w353361 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine w893639 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := w920300.w696083.w353361 L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine w893639 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := w920300.w696083.w353361 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine w692599 fun K M _ _ _ _ => ?_
     obtain ⟨g, hg, h⟩ := w920300.w696083.w353361 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact w920300.w696083.w353361

end w638770
