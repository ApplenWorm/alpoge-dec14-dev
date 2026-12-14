module
public import P.M41266

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core MvPolynomial

namespace w391727
variable {γ ι S : Type} [CommRing S] (c : γ → ℤ)

theorem w872022 (x : ι → S) : (w294026 Empty.elim x).comp (w809924 c) = w294026 c x :=
  ringHom_ext (fun r => by simp) fun l => by
    rw [RingHom.comp_apply, w809924, w294026, w294026, eval₂Hom_X', eval₂Hom_X']
    rcases l with g | i
    · exact eval₂Hom_C _ _ _
    · exact eval₂Hom_X' _ _ _

theorem w952776 (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) : w294026 Empty.elim x (w809924 c F) = w294026 c x F :=
  DFunLike.congr_fun (w872022 c x) F

theorem w981202 (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w634623 Empty.elim x Θ (a.map (w809924 c)) = w634623 c x Θ a := by
  rw [w634623, Polynomial.eval₂_map, w872022, w634623]

theorem w069605 (o : ι) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (.inr o) (w809924 c F) = w809924 c (pderiv (.inr o) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => rw [w809924, eval₂Hom_C, pderiv_C, pderiv_C, map_zero]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F l hF =>
    have : pderiv (.inr o) (w809924 c (X l)) = w809924 c (pderiv (.inr o) (X l)) := by
      rw [w809924, eval₂Hom_X']
      rcases l with g | i
      · rw [Sum.elim_inl, pderiv_C, pderiv_X_of_ne Sum.inl_ne_inr, map_zero]
      · rcases eq_or_ne i o with rfl | h
        · rw [Sum.elim_inr, pderiv_X_self, pderiv_X_self, map_one]
        · rw [Sum.elim_inr, pderiv_X_of_ne (Sum.inr_injective.ne h), pderiv_X_of_ne (Sum.inr_injective.ne h), map_zero]
    simp only [map_mul, map_add, pderiv_mul, hF, this]

end w391727
open w391727

theorem w622510 : w158574 := by
  rintro γ Φ B s 𝓖 c 𝓜 ⟨⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩, hdl, hW, w298783, hP⟩
  refine ⟨fun h S _ T Θ v hu hw w573381 => ?_, fun S _ t => ?_, fun L _ _ t ϑ => funext fun f => ?_⟩
  · have arg : ∀ β, 𝓜.arg v β = 𝓖.arg v β := fun β => by
      unfold v827334.arg
      rw [h2, h4, h5]
    have := h S T Θ v (by rwa [← hdl, w952776]) (by rwa [← hW, w981202])
      fun f => by rw [← hdl, w952776, ← (w298783 f).1, w981202, w573381]
    simpa only [← hW, Polynomial.derivative_map, w981202, ← fun f => (w298783 f).1, ← fun f => (w298783 f).2, ← hP,
      w069605, w952776, arg, ← h1, ← h2, ← h3, ← h4, ← h5, ← w911673, ← h7, ← w376869] using this
  · exact ⟨by rw [← hdl, w952776], by rw [← hW, Polynomial.map_map, w872022],
      fun f => by rw [← (w298783 f).2, Polynomial.map_map, w872022]⟩
  · rw [v827334.val, v827334.val, ← hdl, w952776, ← (w298783 f).1, w981202]

end w439130.w966260.w930355
