import P.M42423
import P.M86354
import P.M88377
import P.M42929

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def w671138 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    w300491 p (w291855 N q d × Fin d) (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => w317477 p (fun _ : w295913 N q d × Fin d => m) (w080701.w702044 p) (l, x.2))
    (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂ x.1)

def w946235 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
      w295913 N q d × Fin d => m)
    (a b) * w317477 p (fun _ : w295913 N q d × Fin d => m) (w080701.w702044 p) (w295913.y b j, i)

def w600782 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    (P : v129527 (w080701.w702044 p) fun _ : Fin N => m) : v129527 (w080701.w702044 p) fun _ :
        w295913 N q d × Fin d => m :=
  w199037 p _ (w080701.w702044 p) (X (w295913.v034202, i)) ^ w757562 N q d t *
    ev (w080701.w702044 p) (fun _ : Fin N => m) (w946235 p N q d m i a) P

def w634090 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (w080701.w702044 p)) :=
  ((B f).map (σ i))⁻¹
end

def w261256 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1 :=
  w199037 p _ (w080701.w702044 p) (∏ i : Fin d, X (w295913.v034202, i) ^ w757562 N q d t * X (w295913.g, i) ^ w844545 N q d t)

def w762726 (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (w080701.w702044 p)) :
    v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1 :=
  w199037 p _ (w080701.w702044 p) (∏ i : Fin d, aeval ![X (w295913.a, i), X (w295913.v337716, i)] (h i))

def w857090 (N q d t : ℕ) : ℕ :=
  (w757562 N q d t * (w121947 N q d t + 1) + w658495 N q d t + w492922 N q t + w016952 N q t + 4) ^ 4

def w481135 (N q d t u : ℕ) : ℕ := w040448 N q d t u / 2

def w506158 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], w040448 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
      (P : v129527 (w080701.w702044 p) fun _ : Fin N => w401937 N q t + 1)
    (γ : ℝ), P ∈ w548977 p _ _ 1 γ → γ ≤ w658495 N q d t →
    (∀ f j, ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w401937 N q t) N
        (w634090 p N q d σ B i f)) P ∈
      w360719 p _ _ (w502878 {j}) (w852908 N q t * w757562 N q d t)) →
    ∃ R' : v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1,
      R' ∈ w271546 p _ _ 1 (w857090 N q d t) ∧ R' ∈ w271546 p _ _ (fun x => w414595 N q d t c h' x.1)
          (w345651 N q d t u h' 0 / d) ∧
      w600782 p N q d t (w401937 N q t + 1) i a P - R' ∈
        w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) * w271546 p _ _ 1 (w857090 N q d t)

def w915491 : Prop :=
  w185718 → w484407 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime],
      w040448 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
      (P : v129527 (w080701.w702044 p) fun _ : Fin N => w401937 N q t + 1)
    (γ : ℝ), P ∈ w548977 p _ _ 1 γ → γ ≤ w658495 N q d t →
    (∀ f j, ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w401937 N q t) N
        (w634090 p N q d σ B i f)) P ∈
      w360719 p _ _ (w502878 {j}) (w852908 N q t * w757562 N q d t + 1)) →
    w600782 p N q d t (w401937 N q t + 1) i a P ∈
      (Submodule.span (w080701.w702044 p) {w199037 p _ (w080701.w702044 p) (X (w295913.v054334, i)) ^ w757562 N q d t} ⊔
        w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))) * w271546 p _ _ 1 (w857090 N q d t)

def w395751 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], w040448 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    w403562 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ w844545 N q d t) ∧
    w261256 p N q d t * w762726 p N q d t h ∈
      (w556826 p N q d σ (w401937 N q t + 1) (w040448 N q d t u) (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂)
          (w414595 N q d t c h') (w345651 N q d t u h') (w055593 N q d t u) 1 ⊔
        w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))) *
        w271546 p _ _ 1 (w481135 N q d t u)

def w411754 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
      (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (x : w291855 N q d) (i : Fin d), 1 ≤ w040448 N q d t u →
    w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (map ((iterateFrobenius (w080701.w702044 p) p (w401937 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂ x))) ∈
      w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
        (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))

def w923074 : Prop :=
  w722405 → w185718 → w484407 → w891440 → w411754 → w506158 →
      w915491 → w395751

def w926784 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (w757562 N q d t + w844545 N q d t) : ℕ) +
        4 * (w048044 N q d t u (d + 1) + w041529 N q d t u (d + 1) + w844545 N q d t + 2) ≤ w481135 N q d t u ∧
      2 * w481135 N q d t u ≤ w040448 N q d t u

def w291031 : Prop := w395751 → w294331 → w926784 → w411754 → w095365

end w403962.w560503.w338905
