module
public import P.M08075

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

variable {F : Type} [Field F]

private theorem w901749 (x : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    aeval (algebraMap F (AlgebraicClosure F) ∘ x) p = algebraMap F (AlgebraicClosure F) (eval x p) := by
  rw [aeval_algebraMap_apply, ← coe_aeval_eq_eval]
  rfl

private theorem w247009.w447608 {δ : ℕ} (f : w247009 F δ) (x : Fin 2 → F)
    (hx : f.lift x = 0) : x = 0 := by
  have w579418 := f.coprime (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [w901749]
    have he : f.lift x e = 0 := by rw [hx]; rfl
    simp only [w247009.lift] at he
    rw [he, map_zero]
  funext e
  have he := congrFun w579418 e
  simpa using he

theorem w182702 : w562592 := fun _ _ _ f x hx hlift => hx (f.w447608 x hlift)

end w439130.w165611
