import P.M83250
set_option autoImplicit false

noncomputable section
namespace w249175.P
open w439130.w611278 w439130.w611278.Dual w439130.w611278.w681870
open scoped ENNReal NNReal Classical

namespace w868034
variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F] {a : L →+* w687479} {ψ : K →+* F} {g : ℕ}
theorem mono {m : w219925 L K g} {H H' : ℝ} (l : H ≤ H') (h : w002538 m H) : w002538 m H' := by
  obtain ⟨L₁, _, _, b, h⟩ := h
  exact ⟨L₁, inferInstance, inferInstance, b, fun L' K' _ _ _ _ _ c e => (h L' K' c e).imp fun _ p => ⟨p.1, p.2.1, p.2.2.trans l⟩⟩
theorem v130047 (m : w219925 L K g) : (m.coeff : K) ≠ 0 := fun e => m.coeff_ne_zero (Subtype.ext e)
theorem v447657 (al : w282408) (w085426 : w202453) (h : w475692 a ψ) (m : w219925 L K g) : v359387 w687479 (fun j => ψ (m.coord j)) ∧
    ∀ σ : w687479 →+* ℂ, w144350 σ (ψ m.coeff) (fun j => ψ (m.coord j)) = m.w484065 (σ.comp a) :=
  have p := (al L K g).1 m
  have q := w085426 L K F a ψ h g (m.coeff : K) fun j => (m.coord j : K)
  ⟨q.1.1 p.1, fun σ => (q.2 p.1 (v130047 m) σ).trans (p.2 _)⟩
theorem w641148 {g C : ℕ} (w586492 : g ≠ 0) (h : C + 1 ≤ ack 28 (g + 5)) : C + 1 ≤ ack 31 g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w586492
  have a : 28 + 1 + n < ack (28 + 1) n := add_lt_ack _ _
  have b : n + 1 + 5 ≤ ack (28 + 1) n := le_trans (show n + 1 + 5 ≤ 28 + 1 + n by omega) a.le
  exact h.trans ((ack_mono_right 28 b).trans ((ack_succ_succ 28 n).ge.trans (ack_mono_left (n + 1) (show 28 + 1 ≤ 31 by omega))))
def w143928 : Prop := ∃ (R M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ), (w015503 M₂ fun g M => C₂ g M) ∧
  ∀ g, 0 < R g ∧ Even (R g) ∧ M₂ (8 * g) ∣ R g ∧ C₂ (8 * g) (R g) + 1 ≤ ack 28 (g + 5)
end w868034
end w249175.P
