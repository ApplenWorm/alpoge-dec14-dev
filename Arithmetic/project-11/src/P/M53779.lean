import P.M86343
import P.M95527

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial _root_.NumberField w439130

def w368825 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (m k : ℕ)
    (ρ : w291855 N q d → MvPolynomial (w295913 N q d) R)
    (τ : w295913 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => m) :=
  null (ι := w295913 N q d × Fin d) (κ := w291855 N q d × Fin d) (φ := Unit) p (w080701.w702044 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => w317477 p (fun _ : w295913 N q d × Fin d => m) (w080701.w702044 p) (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, w199037 p _ _ (X (w359502 j, i))) ^ g j)

section Field
variable {F : Type} [Field F] [NumberField F]

def w353652 {N q d : ℕ} (z : w295913 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z w295913.v034202) * Algebra.norm ℤ (z w295913.g) * Algebra.norm ℤ (z w295913.v337716) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

end Field

def w442194 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (w295913 N q d) ≤ w093005 N q d t u ∧ Fintype.card (w291855 N q d) ≤ w093005 N q d t u ∧
    d + 1 ≤ w093005 N q d t u ∧ w883187 N q t + 1 ≤ w093005 N q d t u ∧ (∀ j ≤ d, w727033 N q d t u j ≤ w093005 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q)
      (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (x : w291855 N q d),
      (w071081 R B w546357 M M₀ w403562 j₁ j₂ (w239445 N q d t) (w721260 N q t) (w582906 N q t) x).totalDegree ≤ w093005 N q d t u

end w403962.w560503
