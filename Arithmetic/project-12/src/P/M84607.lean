module

public import P.M31575
public import P.M19394
import P.M56427

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem v968609.v666667 {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : v968609 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.v361912 U ⊓ Sub.v663963 k ⊥).map p := (w883257.w889969 h).fin
end v747052
theorem v747052.Hom.v478784 {R : Type} [CommRing R] {M N P : v747052.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.w107827, hχ, hχ, hχ, ψ.w107827]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.w102243, hχ, hχ, hχ, ψ.w102243]
  · change χ ι _ = _
    rw [← φ.w922136, hχ, ψ.w922136]
  · change χ ι _ = _
    rw [← φ.w696044, hχ, ψ.w696044]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.w169061, hχ, hχ, ψ.w169061]
  · change χ _ _ = (χ _ _).v663963 t
    rw [← φ.w884161, hχ, hχ, ψ.w884161]

end w357961
