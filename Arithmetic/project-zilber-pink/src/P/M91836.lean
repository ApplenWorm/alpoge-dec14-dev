module
public import P.M92145
public import P.M23357

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

theorem v118388 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (K : Type) [Field K] [CharP K p] [Infinite K] : ∃ π e, v411299 p dep K π e ∧ ∀ (E : Type) [Ring E]
      [Algebra K E] (D : ℕ) (t : v174850 (w088082 dep) →₀ E), w710721 p K t → (∀ I (β : v973332 dep),
        p ^ (D + β.1.2 + 1) ≤ w731930 p I β → t I = 0) → ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := w262928 (p := p)
  exact (w955033 (dep := dep) hc K).imp fun π hπ =>
    ⟨w888348 p dep c K, hπ, fun E _ _ D t ht w469651 => v768555 hc D ht w469651⟩

end w357961.w560388.w846893
