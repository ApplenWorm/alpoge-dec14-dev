import P.M20284
import P.M53352

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.v262029.w988133.v645707.w470080
open Fintype (card)

theorem w469323 : w624565 := by
  intro w247319 a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT w432456 w159613 E _ _ z
    t₀ w741417 h hz w093338 w669670
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have w428092 : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, w513829⟩ := (w528807 𝒮 w093338 _).1 w669670
  have hE : w930919 (algebraMap F E ∘ cF) t₀ w741417 (w976284 𝒮 J) ≠ 0 := by
    rw [w428092 E]
    exact (w177737 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ w741417 J).trans_ne w513829
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have w880090 : w930919 (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [w428092 K, w673992]
    exact w432456
  have w803201 : w972680.v896987 (algebraMap F K ∘ cF) T Θ W' := w159613 _ d
  have w445303 : w930919 (algebraMap F E ∘ cF) t₀ w741417 W' = 0 := by
    rw [w428092 E, w673992]
    exact w093338.1
  have hK : w930919 (algebraMap F K ∘ cF) T Θ (w976284 𝒮 J) ≠ 0 := fun h0 =>
    hE (w247319 F _ (Fin s) K E cF T Θ W' (w976284 𝒮 J) hT (𝒮.monic.map _) w803201 w880090 h0 t₀ w741417 w445303)
  have w350180 := w698749 (g := g) (show card σ ≤ a by omega)
  have w048693 := hG.2 g
  have hγ := hsize.1
  have w179552 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have w703229 : w596923 (G g) W' := w069882 (by nlinarith) (w830596 _ hsize.2.1)
  have hfb : w596923 (G g) (w976284 𝒮 J) := w069882 (by omega) (w082638 𝒮 hsize J)
  have w837062 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have w447747 : w930919 cF t ϑ W' = 0 := by
    rw [hcF, w673992]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (w976284 𝒮 J) cF (H + |h|) K T Θ t ϑ w179552 (𝒮.monic.map _) w703229 hfb w837062 hc' hT w880090
    w803201 hK w447747 with hrel | w713276
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (w528807 𝒮 hreg _).2 ⟨J, (w177737 𝒮 c z t ϑ J).symm.trans_ne w713276⟩

end w439130.v262029.v819083.w964330
