import Mathlib
import P.M35146

set_option autoImplicit false
noncomputable section
namespace w957154.V
open MvPolynomial w957154.A

theorem v537254 : w811879 := by
  intro ι κ _ w Q hQ
  let φ : v921748 ι →+* MvPolynomial κ (v921748 ι ⧸ Q) :=
    eval₂Hom (C.comp (algebraMap ℂ (v921748 ι ⧸ Q))) (fun i => C (Ideal.Quotient.mk Q (X i)) * X (w i))
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime φ, fun P => ?_⟩
  have key : ∀ c : κ → ℂ, eval (fun k => algebraMap ℂ (v921748 ι ⧸ Q) (c k)) (φ P) =
      Ideal.Quotient.mk Q (bind₁ (fun i => C (c (w i)) * X i) P) := by
    intro c
    have e : (eval (fun k => algebraMap ℂ (v921748 ι ⧸ Q) (c k))).comp φ =
        (Ideal.Quotient.mk Q).comp (bind₁ (fun i => C (c (w i)) * X i) : v921748 ι →ₐ[ℂ] v921748 ι).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [φ]
        rfl
      · intro i
        have hm : Ideal.Quotient.mk Q (C (c (w i))) = algebraMap ℂ (v921748 ι ⧸ Q) (c (w i)) := rfl
        simp [φ, hm, mul_comm]
    exact RingHom.congr_fun e P
  rw [RingHom.mem_ker]
  constructor
  · intro h c _
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← key, h, map_zero]
  · intro h
    have hinj : Function.Injective (algebraMap ℂ (v921748 ι ⧸ Q)) := (algebraMap ℂ (v921748 ι ⧸ Q)).injective
    refine MvPolynomial.funext_set (fun _ => algebraMap ℂ (v921748 ι ⧸ Q) '' ({0}ᶜ : Set ℂ))
      (fun _ => (Set.finite_singleton (0 : ℂ)).infinite_compl.image hinj.injOn) fun x hx => ?_
    choose c hc using fun k => hx k (Set.mem_univ k)
    have hxc : x = fun k => algebraMap ℂ (v921748 ι ⧸ Q) (c k) := funext fun k => (hc k).2.symm
    subst hxc
    rw [key, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact h c fun k => (hc k).1

end w957154.V
