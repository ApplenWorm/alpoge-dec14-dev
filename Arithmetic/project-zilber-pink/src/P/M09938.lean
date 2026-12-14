import Mathlib
import P.M33870
import P.M96595
import P.M86658
import P.M10642
import P.M90195

namespace v648205

namespace w507089

namespace v900284

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w547748 (ψ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    (∀ g ∈ Q.inertia Gal(L/K), ψ g = 1) ↔
      (Q.under (𝓞 (w599111 ψ))).inertia Gal(↥(w599111 ψ)/K) = ⊥ := by
  constructor
  · intro h
    have hinv : Algebra.IsInvariant (𝓞 (w599111 ψ)) (𝓞 L) ψ.ker := by
      refine ⟨fun x hx => ?_⟩
      have hmem : (x : L) ∈ w599111 ψ := by
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        have := congrArg (fun y : 𝓞 L => (y : L)) (hx ⟨g, hg⟩)
        exact this
      have hint : IsIntegral ℤ (⟨(x : L), hmem⟩ : w599111 ψ) :=
        (isIntegral_algHom_iff ((w599111 ψ).val.restrictScalars ℤ)
          (w599111 ψ).val.injective).mp x.2
      exact ⟨⟨⟨(x : L), hmem⟩, hint⟩, rfl⟩
    have w441061 : ψ.ker ≤ (AlgEquiv.restrictNormalHom (w599111 ψ)).ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      apply w145345 ψ
      rw [w614903, hg, map_one]
    have hf : ∀ (g : Gal(L/K)) (x : 𝓞 (w599111 ψ)),
        algebraMap (𝓞 (w599111 ψ)) (𝓞 L) (AlgEquiv.restrictNormalHom (w599111 ψ) g • x) =
          g • algebraMap (𝓞 (w599111 ψ)) (𝓞 L) x := by
      intro g x
      apply Subtype.ext
      exact AlgEquiv.restrictNormal_commutes g (w599111 ψ) (x : w599111 ψ)
    have key := Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom (w599111 ψ)) ψ.ker
      (Q.under (𝓞 (w599111 ψ))) Q (AlgEquiv.restrictNormalHom_surjective L) w441061 hf
    rw [eq_bot_iff]
    intro τ hτ
    rw [← key] at hτ
    obtain ⟨g, hg, rfl⟩ := hτ
    rw [Subgroup.mem_bot]
    apply w145345 ψ
    rw [w614903, h g hg, map_one]
  · intro h g hg
    have h1 := w394048 (w599111 ψ) hg
    rw [h, Subgroup.mem_bot] at h1
    rw [← w614903, h1, map_one]

end

end v900284

end w507089

end v648205
