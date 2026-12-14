module
public import P.M48164
public import P.M12605
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w657994
open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466

theorem w082672 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 fun ω => E ω + E' ω := by
  let e : Γ × Γ ≃ Γ × Γ :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : w369767 (v908891 (fun ω => E ω + E' ω) E') := w523873 h e
  exact w812984 h2

theorem w525558 {K : Type} [Field K] {W : w058570 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
    {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E₀ w384364 : w131897 → Γ} (h₀ : w369767 (v908891 E₀ w384364))
    {δ : ℝ} (hd : dist (x (fun ω => E₀ ω + w384364 ω) ⊞₂ y w384364) (x E₀ ⊞₂ y w384364) ≤ δ) : w838105 δ x y := by
  intro E E' hE
  obtain ⟨g, hg, hg'⟩ := w058781 h₀.1 hE.1 (w664926 h₀ hE)
  subst hg hg'
  have e1 : x (fun ω => w205776 g E₀ ω + w205776 g w384364 ω) = g • x (fun ω => E₀ ω + w384364 ω) := by
    rw [hx g _ (w082672 h₀)]
    rfl
  rw [e1, ← hx g E₀ (w812984 h₀), ← hy g w384364 (w949131 h₀)]
  simp only [w058570.v050755, ← w058570.w648701, (W.w342734 g).dist_eq]
  exact hd

end w920300.v359527.w657994
