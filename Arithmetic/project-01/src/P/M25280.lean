module
public import P.M49419

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open MvPolynomial w439130.V.v801307
open w439130.V (w021680)

theorem v248566 : w014311 := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, w021680]
  | add p q hp hq => simp only [specialize, w021680, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, w021680, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end w439130.v262029.w487073.w836271
