module

public import P.M94780

namespace w439130.w611278

open MvPolynomial

variable {g : ℕ}

private theorem w462727 (a : ℂ) :
    w296404 (fun _ : Matrix (Fin g) (Fin g) ℂ => a) :=
  fun _ _ _ => differentiableAt_const a

private theorem w773183 {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : w296404 F) (hG : w296404 G) :
    w296404 (fun τ => F τ + G τ) :=
  fun τ hτ D => (hF τ hτ D).add (hG τ hτ D)

private theorem w432609 {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : w296404 F) (hG : w296404 G) :
    w296404 (fun τ => F τ * G τ) :=
  fun τ hτ D => (hF τ hτ D).mul (hG τ hτ D)

public theorem w496109 : w994056 := by
  intro g σ F hF P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨w462727 _, continuousOn_const⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨w773183 hp.1 hq.1, hp.2.add hq.2⟩
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact ⟨w432609 hp.1 (hF s).1, hp.2.mul (hF s).2⟩

end w439130.w611278
