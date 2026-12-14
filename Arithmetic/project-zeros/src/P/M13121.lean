module

public import P.M41889
public import P.M48366
public import P.M67785

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

section Gen
variable {w : w883580.w178017} {Γ Δ Θ w223361 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype w223361]

theorem w227252 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0)
    (φ : Δ → Θ) : Le act ξ (w062687 ρ φ y) δ := by
  have h1 := v455543 h (w062687 ρ φ (v665726 : w889322 w Δ))
  have hn : w623087 (add y (w062687 ρ φ (v665726 : w889322 w Δ))) (w062687 ρ φ y) 0 := by
    intro X _
    simp [add, w062687, v665726, w889322.w883630, w305512]
  simpa using w958393 h1 hn

theorem w053567 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → w223361)
    (b : w223361 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (w062687 ρ φ ξ) (w062687 ρ ψ y) δ := by
  have h1 := v637389 h (w461069 (w := w) hact ρ φ ψ b hb hφ)
  have hn : w623087 (add ξ (w062687 ρ φ (v665726 : w889322 w Γ))) (w062687 ρ φ ξ) 0 := by
    intro X _
    simp [add, w062687, v665726, w889322.w883630, w305512]
  have hn' : w623087 (add y (w062687 ρ ψ (v665726 : w889322 w Δ))) (w062687 ρ ψ y) 0 := by
    intro X _
    simp [add, w062687, v665726, w889322.w883630, w305512]
  simpa using w958393 (w257263 h1 hn) hn'

end Gen

section w140551
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ)

def w137891 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') : Box Q' := fun α =>
  match e.symm α with
  | Sum.inl (π, j) => if j = i then b α + ((c π : ℤ) : ZMod (Q' α)) else b α
  | Sum.inr _ => b α

def w168088 {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  (((b (e.up π)).val % a + (d (e.up π)).val % a) / a : ℕ)

def w563677 {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  ((((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ) + (((d (e.up π)).val % a : ℕ) : ℤ)) / (a : ℤ)

end w140551

end w920300.w502244.w894803
