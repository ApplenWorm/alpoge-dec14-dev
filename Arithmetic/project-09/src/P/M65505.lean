module
public import P.M05115
import P.M58525

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w192557

open w439130.V w439130.V.v651840 w439130.V.w214750

private def w793970 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M)
    (b : Fin s) : Derivation ℚ M M :=
  ∑ a, ((Matrix.of fun a i => D a (τ i) / τ i).adjugate b a / w693344 D τ) • D a

private theorem w798219 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M)
    (τ : Fin s → M) (b : Fin s) (f : M) : w793970 D τ b f / f = w025731 D τ b f :=
  w763997 D τ b f

private theorem w827973 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) {s : ℕ}
    (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s) (f : M) :
    w391705 O strict (w025731 D τ b f) f ↔ w352120 O strict (w793970 D τ b) f := by
  unfold w391705 w352120
  rw [w798219]

theorem w053697 : w735583 := by
  intro G hG E _ O g s γ _ c D τ b hq hc _ strict hf x hx hxs
  have h := hG E O g γ c hq hc strict (w793970 D τ b)
    (fun f hf' w596599 => (w827973 O strict D τ b f).1 (hf f hf' w596599)) x hx hxs
  exact (w827973 O strict D τ b x).2 h

end w439130.v262029.w374723.w192557
