module
public import P.M49419

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

namespace w177875

theorem w408621 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem w989180 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((w092630 p K (fun a => w317477 p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [w092630, coe_eval₂Hom, w408621, ← AlgHom.coe_toRingHom, hom_eval₂, MvPolynomial.eval,
    coe_eval₂Hom, w408621]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [w317477, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply, AlgHom.coe_toRingHom]
    exact aeval_X _ _

end w177875

open w177875 in
theorem w921132 : w177875 := by
  intro p _ K _ n α β den x hn hx w640775
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) w640775
  rw [w445050, map_pow, w989180 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end w439130.v262029.w487073.w836271
