import P.M69035

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044)

private theorem w243909 {α L : Type} [Lattice L] [w919496 L] {f g : α → L}
    (h : ∀ x : w689164 α, w919496.val (x.eval f) = w919496.val (x.eval g)) (x y : w689164 α) :
    w919496.rel (x.eval f) (y.eval f) = w919496.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [w689164.eval] at hxy
  simp only [w919496.rel, h x, hxy]

private theorem w222148 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    w012146 (Matrix.of (w740474 dep p)) := by
  unfold w012146
  have hrows : (fun α l => (Matrix.of (w740474 dep p) α l).coeff 0) =
      fun α => Pi.basisFun (w702044 p) (G.w536022 dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [w740474]
    · simp [w740474, hl]
  rw [hrows]
  exact (Pi.basisFun (w702044 p) (G.w536022 dep)).linearIndependent

theorem w945706 : w322961 := by
  intro hF hU ι _ _ dep n k hι w578199 hk ε hε w316566 w715732 hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC w512847 hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) w512847 hw (fun i => i.elim)
  have hrel := w243909 (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (w740474 dep p) x hC w512847 hw hE
    (w222148 dep p))
  have hbase : w640548 ξ Z w σ ⟨A, ε, hA, hε⟩ = w640548 ξ E (w740474 dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι w578199 hk ε hε w316566 w715732 hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end w439130.w906888.w731238.w893160
