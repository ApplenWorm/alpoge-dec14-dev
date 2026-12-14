import P.M09344
import P.M65151
import P.M97191

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial _root_.NumberField w439130

def w404638 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R)
    (w546357 : Fin d → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) : w291855 N q d → MvPolynomial (w295913 N q d) R :=
  w826097 R B w546357 M M₀ w403562 j₁ j₂ (w121947 N q d t) (w988487 N q t) (w492922 N q t) (w362988 N q t)

def w556826 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (m k : ℕ)
    (ρ : w291855 N q d → MvPolynomial (w295913 N q d) R) (τ : w295913 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => m) :=
  null (ι := w295913 N q d × Fin d) (κ := w291855 N q d × Fin d) (φ := Unit) p (w080701.w702044 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => w317477 p (fun _ : w295913 N q d × Fin d => m) (w080701.w702044 p) (l, x.2)) (ρ x.1))
          (fun x => τ x.1) γ
    (fun j _ => (∏ i, w199037 p _ _ (X (w359502 j, i))) ^ g j)

def w095365 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], w040448 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    w403562 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    w199037 p _ (w080701.w702044 p)
            (∏ i, X (w295913.v034202, i) ^ w757562 N q d t * X (w295913.g, i) ^ w844545 N q d t * X (w295913.v337716, i) ^ ex i) ∈
      w556826 p N q d σ (w401937 N q t + 1) (w040448 N q d t u)
        (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂) (w414595 N q d t c h') (w345651 N q d t u h')
            (w055593 N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def w933418 {N q d : ℕ} (z : w295913 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z w295913.v034202) * Algebra.norm ℤ (z w295913.g) * Algebra.norm ℤ (z w295913.v337716) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure w722904 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w546357 : Fin d → Fin q)
    (M M₀ : ℤ)
    (w403562 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : w295913 N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (w404638 N q d t (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ x) = 0
  coeff : ∀ x a, v896959.w168457 ((w404638 N q d t (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, v896959.w168457 (z l) ≤ w414595 N q d t c h' l * J
  weight : ∀ l, w414595 N q d t c h' l ≤ w040448 N q d t u
  w246440 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  w837950 : w403562 ≤ d
  w833129 : j₁ ≠ j₂
  w031609 : ∀ j ≤ d, w439130.v023688 (Algebra.norm ℤ (z (w359502 j))) ≤ (w040448 N q d t u : ℝ) * J ∧ 0 ≤
          w345651 N q d t u h' j ∧
    w345651 N q d t u h' j + 1 / (w040448 N q d t u : ℝ) ≤
        w055593 N q d t u j * (w439130.v023688 (Algebra.norm ℤ (z (w359502 j))) / J)
  ne : w933418 z B M M₀ ≠ 0
  small : w439130.v023688 (w933418 z B M M₀) ≤ (w040448 N q d t u : ℝ) * J
end Field

def w448327 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (w254510 : InfinitePlace F → Fin q) (w461042 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, w577833 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    w508213 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (w577833 B (w254510 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (w577833 B (w461042 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - w940780 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * w758976 B ≤ J →
    (w458572 N q t : ℝ) * Real.log (w285502 T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
        J / ((u : ℝ) + 1) < v818239 ξ →
    ∃ (z : w295913 N q d → 𝓞 F) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), w722904 N q d t u B w546357 M M₀ w403562 j₁ j₂ c' h'
          ((cF N q d t u : ℝ) * w758976 B) J z

def w053008 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (w295913 N q d) ≤ w040448 N q d t u ∧ Fintype.card (w291855 N q d) ≤ w040448 N q d t u ∧
    d + 1 ≤ w040448 N q d t u ∧ w401937 N q t + 1 ≤ w040448 N q d t u ∧ (∀ j ≤ d, w055593 N q d t u j ≤ w040448 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ)
        (w403562 : ℕ)
      (j₁ j₂ : Fin N) (x : w291855 N q d),
      (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂ x).totalDegree ≤ w040448 N q d t u

end w403962.w560503.w338905
