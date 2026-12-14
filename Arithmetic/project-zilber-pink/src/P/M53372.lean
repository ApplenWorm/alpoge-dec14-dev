import P.M38515

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix Complex w581521 w892357
def w743629 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := MvPolynomial.eval (fun p => F p.1 p.2) s
def w277387 : Prop := w625077 fun n D μ₀ g r B _ e => ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (w293545 D μ₀)) ℂ), 0 < q ∧
  (∀ (F : Matrix _ _ ℂ) (u : w427199 (w293545 D μ₀) ℂ), w743629 s (F * u) = u.det ^ q * w743629 s F) ∧ ∀ μ F, w012146 D μ₀ μ F → w743629 s (of F) ≠ 0 ∧
    ∀ (γ : w473129 n) (β : w810138.w467740 (g + r)) (δ : w473129 B.D.n), w228282.w419489 β → w581521.w323984 B.D.L B.D.y₀ δ →
      e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * w810138.v886128 β.1 = w810138.v886128 β.1 * e.ρ x) →
      ∀ μ' ∈ v202846 D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = v481252 β δ (e.σ μ') ∧
        w743629 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (w810138.den β.1 (e.σ μ').1).det *
          B.D.w825404 (δ.1.map (Int.cast : ℤ → ℂ)) (e.σ μ').2 ^ q = w743629 s (of F)
def w935359 : Prop := w625077 fun n D μ₀ g r B _ e => ∀ μ₁ ∈ v202846 D μ₀,
  (∀ F F', w012146 D μ₀ μ₁ F → w012146 D μ₀ μ₁ F' → ∃ u : w427199 (w293545 D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u) ∧
  ∃ L : Matrix (Fin n) (Fin (w293545 D μ₀)) (MvPolynomial (w228282.v297605 (g + r) ⊕ Fin B.D.n) ℂ),
    w012146 D μ₀ μ₁ (L.map (MvPolynomial.eval (v811181 (e.σ μ₁))) :) ∧ ∀ μ ∈ v202846 D μ₀,
      (ad D.L ℂ μ)ᵀ * L.map (MvPolynomial.eval (v811181 (e.σ μ))) = -L.map (MvPolynomial.eval (v811181 (e.σ μ)))
def w710694 : Prop := w625077 fun n D μ₀ g r B _ e => ∃ (l : w810138.v460876 (g + r) ℂ × w295602 B.D.n ℂ →ₗ[ℂ] w295602 n ℂ) (C : ℝ), ∀ μ ∈ v202846 D μ₀,
  μ = l (w228282.w779923 (e.σ μ).1, v337716 (e.σ μ).2) ∧ ∃ a t, w323984 D μ₀ a ∧ t ∈ w779923 D.L D.w ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • v337716 t ∧
    ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(w228282.w833695 (e.σ μ).1 i j).im|) ∧ ∀ F, w012146 D μ₀ μ₀ F → w012146 D μ₀ (a.map ofReal *ᵥ μ₀)
      ((a⁻¹.map ofReal)ᵀ * of F :) ∧ w012146 D μ₀ μ ((1 + ad D.L ℂ (-(I • v337716 t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :)
end w175273
