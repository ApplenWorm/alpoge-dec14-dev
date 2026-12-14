import P.M92338
import P.M34617

namespace v790910

open CategoryTheory AlgebraicGeometry NumberField w217432
variable {K F M : w870640}

theorem w415653 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : w589644 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : w300491 A i) :
    (w300491.map A ψ h P).v207258 = w756521 ψ ≫ P.v207258 := rfl

theorem w350878 {K R R' : Type} [Field K] [Field R] [Field R'] (A : w589644 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (w300491.map A ψ h) := by
  intro P Q e
  have : Flat (w756521 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (w756521 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (w756521 ψ)
  exact w300491.ext ((cancel_epi (w756521 ψ)).mp (congrArg w300491.v207258 e))

theorem w996960 (h : w045149) {A : w589644 K} {σ : K →+* ℂ} {e : w340002 →+* ℂ}
    (he : e.comp (algebraMap K w340002) = σ) {n : ℕ} (hn : n ≠ 0) {P : w300491 A σ} (hP : n • P = 0) :
    ∃ Q : w207321 A, w300491.map A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := w207321 A) n).ker → (nsmulAddMonoidHom (α := w300491 A σ) n).ker :=
    fun Q => ⟨w300491.map A e he Q.1, by
      show n • w300491.map A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A w340002 (algebraMap K w340002) n hn
  have : Finite (nsmulAddMonoidHom (α := w300491 A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (w350878 A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem w513030 : Nonempty (w340002 →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)⟩

theorem w985020 [NumberField K] {z : w340002} (h : ∀ g : v419327 K, g.1 z = z) : z ∈ K := by
  have := w171972.w196243 K
  have h1 : z ∈ (⊥ : IntermediateField K w340002) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

variable {A : w589644 K} {B : w589644 F} {C : w589644 M} {a : w289150 A} {b : w289150 B} {c : w289150 C}
end v790910
