import P.M70600
set_option autoImplicit false
noncomputable section
namespace w399838.w814828.w658096
open MvPolynomial w581521 w581521.w380013 w581521.w438664 w060607 NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem w696970 (w127315 : K.w403636) {B : Type} [CommRing B] {f : σ → B} {υ : τ → B} (b : w524132 R) (r : Fintype.card σ ≤ R) (z : C.w495851 R υ)
    (e : ∀ l, C.w901829 R υ (f l)) (x : B →+* ℂ) (w379032 : {y : B →+* ℂ | y ∘ f = x ∘ f}.Finite) : w816339 ℂ (A 2 R) (x ∘ f) (x ∘ υ) := by
  choose P p1 p2 using e
  have k : ∀ x : B →+* ℂ, w997872 P (x ∘ f) (x ∘ υ) := fun x => funext fun l =>
    ((congrArg x (p2 l)).trans (comp_aeval_apply υ x.toIntAlgHom (P l)) : x (f l) = aeval (x ∘ υ) (P l))
  have u : ∀ {a a' b}, w997872 P a b → w997872 P a' b → a = a' := fun h h' => Eq.trans h (Eq.symm h')
  have c : {b : τ → ℂ | (∃ x : B →+* ℂ, b = x ∘ υ) ∧ w997872 P (x ∘ f) b}.Countable := ((w379032.image fun y : B →+* ℂ => y ∘ υ).subset
    fun b h => h.1.elim fun y e => ⟨y, u (e ▸ k y) h.2, e.symm⟩).countable
  exact ((w127315 (σ → ℂ) (τ → ℂ) R b (w113315 r) (w113315 z.1) _ (w458657 b z.2.2 p1) () (x ∘ f) (x ∘ υ) ⟨⟨x, rfl⟩, k x⟩).2 c).1

theorem w715738 (w127315 : K.w403636) : w188430 := fun _ _ _ _ _ g R _ b r _ _ _ z e x => 
  w595906 (R := A 2 R) (R' := A 4 R) (w696970 w127315 b ((Fintype.card_fin _).trans_le r) z e x (v892529 g _)) (w060607.w894628 (k := 2) (l := 4) (by omega) R)
end w399838.w814828.w658096
