import P.M36137
import P.M78918

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w873567.A
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem w900494 : w380701 := fun e => ⟨0, fun R _ _ V x δ 𝔇 d h => ⟨fun B k r i ar A Y a b hy =>
  w370779 h w048350 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₀ => by
  rw [w779882, ← e₀] at i
  obtain ⟨Q, q0, -, w105579, w358612⟩ := v182749 (w131579 w048350 w072889) i
  refine (W.w703024.w176196 _ _ _ _ _).2 ⟨Q, w105579, fun y m => ?_, fun τ p t z => ?_⟩
  · obtain ⟨χ, c1, c2⟩ := hy y m
    have := congrArg χ.toRingHom w358612
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, e₀] at this
    rw [← c1, ← c2, ← this]
    congr 1
    exact ringHom_ext (fun a => by simp [w399938]) fun i => by simp [w399938]
  obtain ⟨χ, c⟩ := ext (Polynomial.aeval r).toRingHom (RingHom.IsIntegral.tower_top Polynomial.C _ fun u => by
    rw [show (Polynomial.aeval r).toRingHom.comp Polynomial.C = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) R from
      RingHom.ext fun a => Polynomial.aeval_C r a]
    exact Algebra.IsIntegral.isIntegral u)
    (Polynomial.eval₂RingHom (eval₂Hom τ.toRingHom p) t) fun P w => by
      obtain ⟨G, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral r) w
      rw [map_mul, ← q0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
      refine mul_eq_zero_of_left (.trans ?_ z) _
      congr 1
      exact ringHom_ext (fun a => (congrArg (eval₂Hom τ.toRingHom p) (map_C _ a)).trans (by simp; rfl))
        fun i => (congrArg (eval₂Hom τ.toRingHom p) (map_X _ i)).trans (by simp)
  have := ar τ χ fun a => by simpa [e₁] using c (.C (C a))
  rwa [show χ r = t by simpa using c .X, show χ ∘ x = p from funext fun i => by simpa [e₁] using c (.C (X i))] at this,
  fun _ _ => w259253 h⟩⟩

end w581521.w873567.A
