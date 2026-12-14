module
public import P.M78959

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial

private theorem w185312 (G : ℚ[X][X]) (c : ℚ[X]) (x : ℚ) :
    (G.eval c).eval x = G.eval₂ (evalRingHom x) (c.eval x) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n r => simp [eval₂_monomial]

theorem w377421 : w252413 := by
  intro G a b x y
  have hφ : (evalRingHom x).comp (compRingHom (X + C a)) = evalRingHom (x + a) := by
    ext q <;> simp
  simp only [shift, evalEval, eval_comp, eval_add, eval_X, eval_C]
  rw [← C_add, w185312, w185312, eval_C, eval₂_map, hφ, eval_C]

end w439130.w979832.w569116
