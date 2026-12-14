module

public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

private lemma w651227 {g : ℕ} (a : ℂ) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : w296404 F) : w296404 (fun τ => a * F τ) :=
  fun τ hτ D => (hF τ hτ D).const_mul a

private lemma w041438 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    τ ∈ w069772 g := by
  have hT : τᵀ = τ := hτ.1
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hT]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma w422449 (hG : w895087) {g M : ℕ}
    (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ)
    (s : w935068 g M ⊕ Frame g M) :
    w296404 (fun τ => w923273 σ ζ τ s) ∧
      ContinuousOn (fun τ => w923273 σ ζ τ s) (w069772 g) := by
  rcases s with c | f
  · obtain ⟨h₁, h₂⟩ := (hG g M).1 (σ c)
    exact ⟨w651227 (ζ c) h₁, continuousOn_const.mul h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hG g M).2 (fun s => σ (f s))
    exact ⟨w651227 (∏ s, ζ (f s)) h₁, continuousOn_const.mul h₂⟩

theorem w292583 : w388140 := by
  intro hG hP g M σ ζ G
  have h := (hP g (w935068 g M ⊕ Frame g M) (fun s τ => w923273 σ ζ τ s)
    (w422449 hG σ ζ) G).2
  exact h.mono fun τ hτ => w041438 hτ

end w439130.w611278
