import P.M56032

noncomputable section

open MvPolynomial

namespace w439130.w772194

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def w288685 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  Polynomial.eval₂RingHom (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

theorem w916771 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    w288685 ξ t S = w492717 ξ t S := rfl

theorem w293528 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    w492717 ξ t (Polynomial.C h) = aeval ξ h :=
  Polynomial.eval₂_C _ _

variable [Algebra k ℂ]

def w765188 (p : v506607 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

theorem w426176 (p : v506607 n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    w765188 p S = w021680 (w379750 S) p := by
  have hcomp : (eval p.1).comp (map (algebraMap k ℂ)) =
      (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext fun h => by simp [eval_map, aeval_def]
  rw [w021680, w379750, Polynomial.eval₂_map, hcomp]
  rfl

theorem w318453 (p : v506607 n × ℂ) (h : MvPolynomial (Fin n) k) :
    w765188 p (Polynomial.C h) = eval p.1 (map (algebraMap k ℂ) h) := by
  rw [w765188, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval_map]
  exact aeval_def p.1 h

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : v748001 n}

theorem w744866.w134505 (w512847 : w744866 ξ t Δ Z)
    {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : w288685 ξ t S = 0) {p : v506607 n × ℂ} (hp : p ∈ Z.w715738) : w765188 p S = 0 := by
  obtain ⟨P, hP, -, w441061⟩ := w512847.2.1
  obtain ⟨Q, rfl⟩ := (w441061 S).1 hS
  have hPp : w765188 p P = 0 := by
    rw [w426176, ← hP]
    exact hp.1
  rw [map_mul, hPp, zero_mul]

theorem w744866.w789641 (w512847 : w744866 ξ t Δ Z) {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (hS : w288685 ξ t S = w288685 ξ t S') {p : v506607 n × ℂ}
    (hp : p ∈ Z.w715738) : w765188 p S = w765188 p S' := by
  have hdiff := w512847.w134505 (S := S - S') (by rw [map_sub, hS, sub_self]) hp
  rwa [map_sub, sub_eq_zero] at hdiff

theorem w744866.w937512 (w512847 : w744866 ξ t Δ Z) (p : v506607 n × ℂ) :
    w765188 p (Polynomial.C Δ) = eval p.1 Z.w739387 := by
  rw [w512847.1]
  exact w318453 p Δ

end w439130.w772194
