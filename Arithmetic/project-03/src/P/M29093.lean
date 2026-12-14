module
public import P.M53051
public import P.M95527

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130

def w368825 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (m k : ℕ) (ρ : w291855 N q d → MvPolynomial (w295913 N q d) R)
    (τ : w295913 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => m) :=
  null (ι := w295913 N q d × Fin d) (κ := w291855 N q d × Fin d) (φ := Unit) p (w080701.w702044 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => w317477 p (fun _ : w295913 N q d × Fin d => m) (w080701.w702044 p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, w199037 p _ _ (X (w359502 j, i))) ^ g j)

def w231154 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], w093005 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    w403562 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    w199037 p _ (w080701.w702044 p)
            (∏ i, X (w295913.v034202, i) ^ w040587 N q d t * X (w295913.g, i) ^ w039577 N q d t * X (w295913.v337716, i) ^ ex i) ∈
      w368825 p N q d σ (w883187 N q t + 1) (w093005 N q d t u)
        (w071081 R B w546357 M M₀ w403562 j₁ j₂ (w239445 N q d t) (w721260 N q t) (w582906 N q t)) (w226979 N q d t c h') (w576837 N q d t u h')
        (w727033 N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def w353652 {N q d : ℕ} (z : w295913 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z w295913.v034202) * Algebra.norm ℤ (z w295913.g) * Algebra.norm ℤ (z w295913.v337716) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure w797065 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w546357 : Fin d → Fin q) (M M₀ : ℤ)
    (w403562 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : w295913 N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (w071081 (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ (w239445 N q d t) (w721260 N q t) (w582906 N q t) x) = 0
  coeff : ∀ x a, v896959.w168457 ((w071081 (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ (w239445 N q d t) (w721260 N q t) (w582906 N q t) x).coeff a) ≤ o
  size : ∀ l, v896959.w168457 (z l) ≤ w226979 N q d t c h' l * J
  weight : ∀ l, w226979 N q d t c h' l ≤ w093005 N q d t u
  w246440 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  w837950 : w403562 ≤ d
  w833129 : j₁ ≠ j₂
  w031609 : ∀ j ≤ d, v023688 (Algebra.norm ℤ (z (w359502 j))) ≤ (w093005 N q d t u : ℝ) * J ∧ 0 ≤ w576837 N q d t u h' j ∧
    w576837 N q d t u h' j + 1 / (w093005 N q d t u : ℝ) ≤ w727033 N q d t u j * (v023688 (Algebra.norm ℤ (z (w359502 j))) / J)
  ne : w353652 z B M M₀ ≠ 0
  small : v023688 (w353652 z B M M₀) ≤ (w093005 N q d t u : ℝ) * J
end Field

def w193795 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (w254510 : InfinitePlace F → Fin q) (w461042 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (w577833 B (w254510 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (w577833 B (w461042 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * w386711 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < v818239 ξ →
    ∃ (z : w295913 N q d → 𝓞 F) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), w797065 N q d t u B w546357 M M₀ w403562 j₁ j₂ c' h' ((cF N q d t u : ℝ) * w386711 T B) J z

def w442194 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (w295913 N q d) ≤ w093005 N q d t u ∧ Fintype.card (w291855 N q d) ≤ w093005 N q d t u ∧
    d + 1 ≤ w093005 N q d t u ∧ w883187 N q t + 1 ≤ w093005 N q d t u ∧ (∀ j ≤ d, w727033 N q d t u j ≤ w093005 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ)
      (j₁ j₂ : Fin N) (x : w291855 N q d),
      (w071081 R B w546357 M M₀ w403562 j₁ j₂ (w239445 N q d t) (w721260 N q t) (w582906 N q t) x).totalDegree ≤ w093005 N q d t u

def w666327 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (T : Finset (FinitePlace F))
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ w386711 T B

end w439130.v447140.v804606
