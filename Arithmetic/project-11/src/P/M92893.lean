import P.M97191
import P.M86354
import P.M88377
import P.M78864
section

noncomputable section
namespace w403962.w560503
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def w825996 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    w300491 p (w813276 N q d (w818331 N t) × Fin d) (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin
        d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => m) (w080701.w702044 p) (l, x.2))
    (w313563 N q d t R B w546357 M M₀ w403562 j₁ j₂ x.1)

def w678172 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331
      N t) × Fin d => m)
    (a b) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => m) (w080701.w702044 p) (w549288.y b j, i)

def w657268 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    (P : v129527 (w080701.w702044 p) fun _ : Fin N => m) : v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N
        t) × Fin d => m :=
  w199037 p _ (w080701.w702044 p) (X (w549288.v034202, i)) ^ w391680 N q d t *
    ev (w080701.w702044 p) (fun _ : Fin N => m) (w678172 p N q d t m i a) P

def w784456 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (w080701.w702044 p)) :=
  ((B f).map (σ i))⁻¹
end

def w136646 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1 :=
  w199037 p _ (w080701.w702044 p) (∏ i : Fin d, X (w549288.v034202, i) ^ w391680 N q d t * X (w549288.g, i) ^ w457337 N q
          d t)

def w275401 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2)
    (w080701.w702044 p)) :
    v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1 :=
  w199037 p _ (w080701.w702044 p) (∏ i : Fin d, aeval ![X (w549288.a, i), X (w549288.v337716, i)] (h i))

def w973357 (N q d t : ℕ) : ℕ :=
  (w391680 N q d t * (w851471 N q d t + 1) + w376178 N q d t + w710829 N q t + w823957 N q t + 4) ^ 4

def w155098 (N q d t u : ℕ) : ℕ := w898457 N q d t u / 2

def w927473 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], w898457 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (P : v129527 (w080701.w702044 p) fun _ :
      Fin N => w907265 N q t + 1)
    (γ : ℝ), P ∈ w548977 p _ _ 1 γ → γ ≤ w376178 N q d t →
    (∀ f j, ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i
        f)) P ∈
      w360719 p _ _ (w502878 {j}) (w852908 N q t * w391680 N q d t)) →
    ∃ R' : v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1,
      R' ∈ w271546 p _ _ 1 (w973357 N q d t) ∧ R' ∈ w271546 p _ _ (fun x => w183004 N q d t c h' x.1) (w311434 N
          q d t u h' 0 / d) ∧
      w657268 p N q d t (w907265 N q t + 1) i a P - R' ∈
        w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) * w271546 p _ _ 1 (w973357 N q d t)

def w486887 : Prop :=
  w909731 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact
      p.Prime], w898457 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (P : v129527 (w080701.w702044 p) fun _ :
      Fin N => w907265 N q t + 1)
    (γ : ℝ), P ∈ w548977 p _ _ 1 γ → γ ≤ w376178 N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ w818331 N t) →
      ev (w080701.w702044 p) _ (w486480 p (w080701.w702044 p) (w907265 N q t) N e)
          (ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i
              f)) P) ∈
        w610794 p (w080701.w702044 p) (w907265 N q t) N ((w852908 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - w786239 N q) *
            w391680 N q d t +
          (w907265 N q t + 1) * (w818331 N t + 1))) →
    w657268 p N q d t (w907265 N q t + 1) i a P ∈
      (Submodule.span (w080701.w702044 p) {w199037 p _ (w080701.w702044 p) (X (w549288.v054334, i)) ^ w391680 N q d t} ⊔
        w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) * w271546 p _ _ 1 (w973357 N q d t)

def w036075 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], w898457 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    w403562 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ w457337 N q d t) ∧
    w136646 p N q d t * w275401 p N q d t h ∈
      (w998321 p N q d (w818331 N t) σ (w907265 N q t + 1) (w898457 N q d t u) (w313563 N q d t R B w546357 M M₀ w403562
          j₁ j₂)
          (w183004 N q d t c h') (w311434 N q d t u h') (w765310 N q d t u) 1 ⊔
        w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) *
        w271546 p _ _ 1 (w155098 N q d t u)

def w917626 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector
      p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (x : w813276 N q d (w818331 N t)) (i : Fin d), 1 ≤ w898457 N q d t u →
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
            (map ((iterateFrobenius (w080701.w702044 p) p (w907265 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (w313563 N q d t R B w546357 M M₀ w403562 j₁ j₂ x))) ∈
      w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
        (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))

def w243023 : Prop :=
  w951290 → w909731 → w484407 → w891440 → w917626
      → w927473 → w486887 →
      w036075

def w516225 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (w391680 N q d t + w457337 N q d t) : ℕ) +
        4 * (w494067 N q d t u (d + 1) + w970884 N q d t u (d + 1) + w457337 N q d t + 2) ≤ w155098 N q d t u ∧
      2 * w155098 N q d t u ≤ w898457 N q d t u

def w779443 : Prop := w036075 → w294331 → w516225 → w917626 → w950044

end w403962.w560503
