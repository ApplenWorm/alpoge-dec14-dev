module
public import P.M22421
import P.M28639
import P.M59848
import P.M79045
import P.M29278
import P.M91246

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem w095760 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (hΔ : W.Δ ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (w634954 W p L) := by
  classical
  choose τ₀ e₀ hj he hr hw using fun σ : F →+* ℂ => w304525 W hΔ σ p
  have w883547 : ∀ σ : F →+* ℂ, IsAlgebraic ℚ (w949631 (τ₀ σ)) := fun σ => by
    rw [hj σ]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (W.c₄ ^ 3 / W.Δ)).algHom σ.toRatAlgHom
  let s : Finset ℂ := insert (w996617 p) (Finset.univ.image
    fun x : (F →+* ℂ) × Fin 3 × (Fin 2 → ZMod p) => w709496 x.2.1 p x.2.2 (τ₀ x.1))
  have hs : ∀ x ∈ s, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact w790822
    · obtain ⟨⟨σ, k, v⟩, -, rfl⟩ := Finset.mem_image.1 hx
      exact w894010 k v (w883547 σ)
  obtain ⟨L, _, _, w779677, ι, a₀, -, hsL⟩ :=
    w233152 F (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom s hs
  obtain ⟨ζ, hζ⟩ := RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_self _ _))
  have hξ : ∀ (σ : F →+* ℂ) (k : Fin 3) (v : Fin 2 → ZMod p), ∃ x : L, ι x = w709496 k p v (τ₀ σ) :=
    fun σ k v => RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(σ, k, v), Finset.mem_univ _, rfl⟩)))
  choose ξ hξ using hξ
  have hinv : ∀ a : F →+* L, ι (a (W.c₄ ^ 3 / W.Δ)) = w949631 (τ₀ (ι.comp a)) := fun a => (hj (ι.comp a)).symm
  have hconj : ∀ (t : L ≃ₐ[ℚ] L) (a : F →+* L), ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (t x)) ∧
        w234058 σ (τ₀ (ι.comp a)) (τ₀ (ι.comp ((t : L →+* L).comp a))) S := by
    intro t a
    obtain ⟨σ, hσ⟩ := w081133 ι (ι.comp (t : L →+* L))
    have h : σ (w949631 (τ₀ (ι.comp a))) = w949631 (τ₀ (ι.comp ((t : L →+* L).comp a))) := by
      rw [← hinv, ← hinv, hσ]
      rfl
    obtain ⟨S, hS⟩ := w372797 (p := p) σ _ _ h
    exact ⟨S, σ, hσ, hS⟩
  choose S σ hσ hS using hconj
  exact ⟨L, inferInstance, inferInstance, ⟨{
    ι := ι
    ζ := ζ
    τ := fun a => τ₀ (ι.comp a)
    ξ := fun a => ξ (ι.comp a)
    S := S
    w196243 := w779677
    embeds := ⟨a₀⟩
    root := hζ
    invariant := hinv
    w766872 := fun a k v => hξ _ k v
    basis := fun a => ⟨e₀ (ι.comp a), he _, hr _, hw _⟩
    conj := fun t a => ⟨σ t a, hσ t a, hS t a⟩ }⟩⟩

end w387988.v622112
