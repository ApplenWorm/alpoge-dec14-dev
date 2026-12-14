import P.M79881
import P.M50334
import P.M95527
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial _root_.NumberField w439130

def w313563 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d
    → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) : w813276 N q d (w818331 N t) → MvPolynomial (w549288 N q d (w818331
        N t)) R :=
  w693312 R B w546357 M M₀ w403562 j₁ j₂ (w851471 N q d t) (w598375 N q t) (w710829 N q t)

def w998321 (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (m k : ℕ)
    (ρ : w813276 N q d r₁ → MvPolynomial (w549288 N q d r₁) R) (τ : w549288 N q d r₁ → ℝ) (γ : ℕ → ℝ) (g :
        ℕ → ℕ) :
    ℕ → Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : w549288 N q d r₁ × Fin d => m) :=
  null (ι := w549288 N q d r₁ × Fin d) (κ := w813276 N q d r₁ × Fin d) (φ := Unit) p (w080701.w702044 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => w317477 p (fun _ : w549288 N q d r₁ × Fin d => m) (w080701.w702044 p) (l, x.2)) (ρ
          x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, w199037 p _ _ (X (w248012 j, i))) ^ g j)

def w950044 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], w898457 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N),
    w403562 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    w199037 p _ (w080701.w702044 p)
            (∏ i, X (w549288.v034202, i) ^ w391680 N q d t * X (w549288.g, i) ^ w457337 N q d t * X (w549288.v337716, i) ^ ex
                i) ∈
      w998321 p N q d (w818331 N t) σ (w907265 N q t + 1) (w898457 N q d t u)
        (w313563 N q d t R B w546357 M M₀ w403562 j₁ j₂) (w183004 N q d t c h') (w311434 N q d t u h') (w765310 N q d
            t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def w031564 {N q d r₁ : ℕ} (z : w549288 N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀
    : ℤ) : ℤ :=
  Algebra.norm ℤ (z w549288.v034202) * Algebra.norm ℤ (z w549288.g) * Algebra.norm ℤ (z w549288.v337716) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure w930029 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w546357 : Fin d → Fin q) (M
    M₀ : ℤ)
    (w403562 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : w549288 N q d (w818331 N t) → 𝓞
             F) : Prop where
  rel : ∀ x, eval z (w313563 N q d t (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ x) = 0
  coeff : ∀ x a, v896959.w168457 ((w313563 N q d t (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, v896959.w168457 (z l) ≤ w183004 N q d t c h' l * J
  weight : ∀ l, w183004 N q d t c h' l ≤ w898457 N q d t u
  w246440 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  w837950 : w403562 ≤ d
  w833129 : j₁ ≠ j₂
  w031609 : ∀ j ≤ d, w439130.v023688 (Algebra.norm ℤ (z (w248012 j))) ≤ (w898457 N q d t u :
          ℝ) * J ∧ 0 ≤ w311434 N q d t u h' j ∧
    w311434 N q d t u h' j + 1 / (w898457 N q d t u : ℝ) ≤ w765310 N q d t u j * (w439130.v023688 (Algebra.norm ℤ
        (z (w248012 j))) / J)
  ne : w031564 z B M M₀ ≠ 0
  small : w439130.v023688 (w031564 z B M M₀) ≤ (w898457 N q d t u : ℝ) * J
end Field

def w135572 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
        1) < v818239 ξ →
    ∃ (z : w549288 N q d (w818331 N t) → 𝓞 F) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), w930029 N q d t u B w546357 M M₀ w403562 j₁ j₂ c' h' ((cF N q d t u :
          ℝ) * w758976 B) J z

def w252514 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (w549288 N q d (w818331 N t)) ≤ w898457 N q d t u ∧ Fintype.card (w813276 N q d (w818331 N
        t)) ≤ w898457 N q d t u ∧
    d + 1 ≤ w898457 N q d t u ∧ w907265 N q t + 1 ≤ w898457 N q d t u ∧ (∀ j ≤ d, w765310 N q d t u j ≤ w898457 N q d
        t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ :
        ℤ) (w403562 : ℕ)
      (j₁ j₂ : Fin N) (x : w813276 N q d (w818331 N t)),
      (w313563 N q d t R B w546357 M M₀ w403562 j₁ j₂ x).totalDegree ≤ w898457 N q d t u

def w194353 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ w758976 B

end w403962.w560503
