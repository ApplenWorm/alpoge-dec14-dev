module
public import P.M77800
public import P.M44052

@[expose] public section

noncomputable section
namespace w387988.w898504.w725692
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

theorem w812709 (σ τ₁ τ₂ : v750023 K) (f : v750023 K → ℝ) (h₁ : τ₁.A' = σ.A') (w713276 : σ.A'.Nonempty)
    (h₂ : τ₂.A' = ∅) : v750023.v463997 σ τ₁ τ₂ f = f τ₁ := by
  have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast w713276.card_pos.ne'
  simp [v750023.v463997, h₁, h₂, hc]

theorem w559271 (σ τ₁ τ₂ : v750023 K) (ε : ℝ) (hε : 0 ≤ ε) (hs : v750023.v155653 P A C σ τ₁ τ₂)
    (hnc : ¬ v750023.w163250 P A B C σ τ₁ τ₂ ε)
    (w128125 : 0 ≤ σ.w630835 P B C - v750023.v463997 σ τ₁ τ₂ (v750023.w630835 P B C)) :
    ε * (σ.w250974 P B C - v750023.v463997 σ τ₁ τ₂ (v750023.w250974 P B C)) ≤
      σ.w630835 P B C - v750023.v463997 σ τ₁ τ₂ (v750023.w630835 P B C) := by
  by_contra hlt
  push Not at hlt
  by_cases hg : v750023.v463997 σ τ₁ τ₂ (v750023.w250974 P B C) < σ.w250974 P B C
  · exact hnc ⟨hs, hlt.le, Or.inl hg⟩
  · push Not at hg
    have : ε * (σ.w250974 P B C - v750023.v463997 σ τ₁ τ₂ (v750023.w250974 P B C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
    linarith

theorem w122433 (σ : v750023 K) (ε κ : ℝ) (R₀ : ℕ) (hσ : σ.w587621 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    ε * (σ.w250974 P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : v750023 K).w250974 P B C) <
      σ.w630835 P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : v750023 K).w630835 P B C := by
  set τ₁ : v750023 K := ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ with hτ₁
  set τ₂ : v750023 K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ with hτ₂
  have w573381 := hσ.1
  have hs : v750023.v155653 P A C σ τ₁ τ₂ :=
    w722867.w071289 P A C σ w573381 q τ₂ rfl le_rfl le_rfl le_rfl le_rfl
  have hnc := hσ.2.2.2 τ₁ τ₂
  have hm : ∀ f : v750023 K → ℝ, v750023.v463997 σ τ₁ τ₂ f = f τ₁ := fun f =>
    w812709 σ τ₁ τ₂ f rfl w573381.2.1 rfl
  by_contra hle
  push Not at hle
  refine hnc ⟨hs, by rw [hm, hm]; exact hle, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩

end w387988.w898504.w725692
