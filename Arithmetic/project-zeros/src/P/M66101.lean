module

public import P.M04396
public import P.M65327
public import P.M08787
public import P.M37508

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335.w695718

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

def w778611 (N : ℕ) (τ : Type) (q : ℕ) : (∀ _k : τ × Fin N, ZMod q) ≃ (Box fun _ : Fin N × τ => q) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def w545507 {w : w178017} (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    (y : w889322 w (Box fun _ : τ => q)) : w889322 w (∀ _k : τ × Fin N, ZMod q) :=
  v477383.v663963 (w778611 N τ q) (v477383.w546029 (w778611 N τ q)) (w486739 N y)

theorem w656715 {w : w178017} {sc : w816080} {N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    {p : τ → ℕ → ℝ → ℝ≥0} {y : w889322 w (Box fun _ : Fin N × τ => q)} {lo U δ : ℝ}
    (h : w648824.w974681 sc (fun k : Fin N × τ => p k.2) y lo U δ) :
    w648824.w974681 sc (fun k : τ × Fin N => p k.1) (v477383.v663963 (w778611 N τ q) (v477383.w546029 _) y) lo U δ := by
  intro Q _ hQ w757490 J
  have hi := h (fun k : Fin N × τ => Q (k.2, k.1)) (fun k => hQ (k.2, k.1)) (fun k => w757490 (k.2, k.1))
    (fun k => J (k.2, k.1))
  have hcard : (Fintype.card (Fin N × τ) : ℝ) = Fintype.card (τ × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  rw [hcard] at hi
  let f : (∀ k : τ × Fin N, ZMod (Q k)) ≃ (∀ k : Fin N × τ, ZMod (Q (k.2, k.1))) :=
    { toFun := fun a k => a (k.2, k.1)
      invFun := fun b k => b (k.2, k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hl := w878660.w155350 (act := w961946) (act' := w961946) f (w778611 N τ q) (fun _ _ => rfl) hi
  refine w878660.w445284 (fun A hA => ?_) hl
  exact w139585.w045219 (Equiv.prodComm τ (Fin N)) (fun k => (J k).tow223076.tow889322) A hA

end w920300.v599355.w134335.w695718
