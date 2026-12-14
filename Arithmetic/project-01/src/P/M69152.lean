module
public import P.M66040

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959

def w292731 : Prop :=
  ∀ q s l m κ d r k : ℕ, w149250 q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : w541013 p (w080701.w702044 p) d q, ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, w199037 p _ (w080701.w702044 p) (∏ i, X (w667447.w136368, i) ^ e i) ∈
        w839517 p (w080701.w702044 p) d r m k (L.v064536 r (w182598 q m)) τ (w911179 d q r s l m κ τ)
          (w318563 d q s l m κ) (d + 1)


def w193011 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def w756441 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (w080701.w702044 p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (w009707 G 0 1) →
    ∀ (w965044 : WittVector p (w080701.w702044 p)) (u w : Polynomial (WittVector p (w080701.w702044 p))), IsUnit w965044 →
      u * w193011 G + w * Polynomial.derivative (w193011 G) = Polynomial.C w965044 →
      ∃ θ : Fin q → WittVector p (w080701.w702044 p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (w009707 G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure w817248 (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : w667447 r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (v748800 (𝓞 F) r K' G s₀ n₀ M i) = 0
  w475112 : G.IsHomogeneous q
  coeff : ∀ i, w168457 (G.coeff i) ≤ o
  w739387 : ∃ (w965044 : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = w009707 G 0 1 * w965044 ∧
    u * w193011 G + w * Polynomial.derivative (w193011 G) = Polynomial.C w965044
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z w667447.w136368 ≠ 0
  const : r * v023688 s₀ ≤ o ∧ v023688 n₀ ≤ o ∧ v023688 M ≤ o ∧ w168457 Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : w168457 (z w667447.w136368) ≤ h + o ∧ w168457 (z w667447.v198511) ≤ h + o
  norm_a : d * (h - o) ≤ v023688 (Algebra.norm ℤ (z w667447.w136368))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : w168457 (z w667447.beta) ≤ (q * h - A + o) / r
  core : w168457 (z w667447.v537254) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ v023688 (Algebra.norm ℤ (z w667447.lead))
  all : ∀ x, w168457 (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

def w797187 (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, w168457 (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → w009707 G a b ≠ 0 →
      cF d q r * (w627752 F + B) ≤ w351061.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : w667447 r → 𝓞 F),
        w351061.ht ((a : F) / b) ≤ h ∧
        w817248 d q r K' G' s₀ n₀ M Δ h (cF d q r * (w627752 F + B)) A (w708932 q G a b) z

end w439130.w000119
