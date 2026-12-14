import P.M00535

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

def w293600 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (v608917 p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : v129527 (w080701.w702044 p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ w271546 p dep (w080701.w702044 p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ w084218 dep (w080701.w702044 p)
          (w300491.v254319 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : v608917 p)) (Ξ l)) (w502878 T) (θ' + θ)) →
      ∀ z : Fin d → v608917 p,
        Q ∈ w084218 dep (w080701.w702044 p) (w300491.v254319 (fun l => n - dep l) fun l => eval z (Ξ l)) (w502878 T) θ'

abbrev w600693 : Prop := w293600 w424983

end w439130.w906888.v285448
