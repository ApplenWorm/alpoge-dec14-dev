import P.M40554
import P.M56307

open MvPolynomial
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 w949381

theorem w016329 (h₁ : w591097.w166135) (h₂ : w591097.w925301) (h₃ : w591097.w171433) {B : ℕ → ℕ → ℕ → ℕ}
    (w623496 : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : v129527 (w080701.w702044 p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ w271546 p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ w084218 _ _ (w664217 p _ ω) 1 θ) → Q = 0) :
    w293600 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn w943557 hθ hN hQ hω z
  refine w162881.2 fun I _ => ?_
  have w795580 : D p (w080701.w702044 p) I Q ∈ w271546 p dep (w080701.w702044 p) 1 N := w606670.2 fun a ha =>
    (w606670.1 (w780248 I hQ) a ha).trans (sub_le_self _ (w073840 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (w080701.w702044 p) I Q ∈ w084218 dep (w080701.w702044 p)
        (w300491.v254319 (fun l => n - dep l) fun l => eval (w664217 p (w080701.w702044 p) ω) (Ξ l)) 1 θ :=
    fun ω h => w230301.2 fun a ha => by
      have h1 := w230301.1 (w080979 I (hω ω h)) a ha
      have h2 : v957260 p (w502878 T) a ≤ v957260 p 1 a := w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
      linarith
  have h0 := w623496 d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn w943557 w795580)
    fun ω h => h₃ p _ ι dep d n Ξ (w664217 p (w080701.w702044 p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end w439130.w906888.v285448
