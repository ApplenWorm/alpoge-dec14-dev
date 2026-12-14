import P.M99403
import P.M95846

namespace w341306.w618655
open MvPolynomial

theorem w640563 : w903617 → w210951 := by
  intro _ b ι K _ _ _ τ u v ⟨R, ⟨a, ha, e⟩, z, n, _⟩
  obtain ⟨p, q⟩ := w600746.ev τ u R
  refine w600746.v044035 (aeval fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ) : MvPolynomial (Option ι) ℤ →ₐ[ℤ] Polynomial K).toRingHom C (fun o => o.elim 1 X) τ u
    (map_one _) (aeval_X _ _) (fun i => aeval_X _ _) a ha e (fun r => n (q.symm.trans ?_)) (p.trans z)
  rw [show aeval (fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ)) R = 0 from r, Polynomial.derivative_zero, Polynomial.eval_zero]

end w341306.w618655
