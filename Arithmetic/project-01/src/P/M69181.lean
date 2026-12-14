import P.M04187
import P.M53352

noncomputable section
namespace w439130.V.w121505
open MvPolynomial w439130.V w439130.V.v817492 w439130.v262029.w988133.v645707.w470080
open Fintype (card)

theorem w030342 : w053988 := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, w159613, hreg, _⟩ ⟨E, _, _, t₀, w741417, w093338, w669670⟩
  set w430135 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with w645461
  have w428092 : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ w430135 =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [w645461, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, w513829⟩ := (w528807 𝒮 w093338 _).1 w669670
  have hE : w930919 (algebraMap ℚ E ∘ w430135) t₀ w741417 (w976284 𝒮 J) ≠ 0 := by
    rw [w428092 E]
    exact (w177737 𝒮 _ (fun b k => (z b k : E)) t₀ w741417 J).trans_ne w513829
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have w880090 : w930919 (algebraMap ℚ K ∘ w430135) t ϑ W' = 0 := by
    rw [w428092 K, w673992]
    exact hreg.1
  have w803201 : w972680.v896987 (algebraMap ℚ K ∘ w430135) t ϑ W' := by
    rw [w428092 K]
    exact w533234 z 𝒮.monic w159613
  have w445303 : w930919 (algebraMap ℚ E ∘ w430135) t₀ w741417 W' = 0 := by
    rw [w428092 E, w673992]
    exact w093338.1
  have hK := w233877 w430135 (w976284 𝒮 J) (𝒮.monic.map _) hT w880090 w803201 w445303 hE
  rw [w428092 K] at hK
  exact (w528807 𝒮 hreg _).2 ⟨J, (w177737 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩

end w439130.V.w121505
