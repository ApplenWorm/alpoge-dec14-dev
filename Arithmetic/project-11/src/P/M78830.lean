import P.M97191
import P.M54084
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130

def w046541 {N : ℕ} (q t : ℕ) (c : Fin N → ℝ) : ℝ := w852908 N q t * ∑ i, c i + N * w786239 N q

section Field
variable {F : Type} [Field F] [NumberField F]

structure w391704 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w254510 : InfinitePlace F
    → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ) (num : InfinitePlace
        F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  w467727 : ∀ b i, v896959.w168457 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  w382219 : ∀ ρ, v896959.w168457 (ε ρ) ≤ (2 * w493496 N q d t + 1 / (2 * w851471 N q d t)) * J
  w947658 : v896959.w168457 θ ≤ 2 * w493496 N q d t * J
  w507740 : ∀ w i b, v896959.w168457 (ε (num w) * ∑ j, B (w254510 w) i j * y b j) ≤
    (2 * w493496 N q d t + c w i + 1 / (2 * w851471 N q d t)) * J
  w685517 : ∀ w, v896959.w168457 (ε (num w) * θ) ≤ (3 * w493496 N q d t - w046541 q t (c w) + 1 / (2 * w851471 N q d
      t)) * J
  w166729 : v896959.w168457 ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) ≤
    ((2 * w493496 N q d t + 1 / (2 * w851471 N q d t)) * w851471 N q d t + 2 * w493496 N q d t) * J
  w500788 : (∑ ρ, ε ρ) ^ w851471 N q d t * θ ≠ 0
  w109655 : ((d : ℝ) * (2 * w493496 N q d t * w851471 N q d t + w493496 N q d t) -
      w852908 N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * w786239 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) : ℝ)|

structure w977125 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (T : Finset
    (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : w111218 N q (w818331 N t) → 𝓞 F) (y' : w111218 N q (w818331 N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : w111218 N q (w818331 N t) → 𝓞 F) (M : ℤ) : Prop where
  w905831 : M ≠ 0
  w721049 : w439130.v023688 M ≤ o
  w004220 : ∀ g, u g ≠ 0
  w624367 : ∀ g i b, (M : 𝓞 F) ^ w818331 N t * ∑ j, B g.1 i j * y b j = u g ^ (g.2 i : ℕ) * y' (g, i, b)
  w207501 : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ w598375 N q t g' = (M : 𝓞 F) ^ w710829 N q t
  w637182 : ∀ g, v896959.w168457 (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  w141714 : ∀ x, v896959.w168457 (y' x) ≤ w951485 N q d t * J
  w736049 : ∀ g, v896959.w168457 (A g) ≤ w951485 N q d t * J
  w464261 : w852908 N q t * w940780 T a - w852908 N q t * d * J / (4 * ((t : ℝ) +
      1)) - 6 * d * N * w786239 N q * J ≤
    ∑ g, (w598375 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure w470308 (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N) (w403562
    : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  w833129 : j₁ ≠ j₂
  w837950 : w403562 ≤ d
  w520187 : M₀ ≠ 0
  w048669 : w439130.v023688 M₀ ≤ o
  w839619 : (M₀ : 𝓞 F) * w267720 y j₁ = g * a
  w793289 : (M₀ : 𝓞 F) * (w267720 y j₂ + (w403562 : 𝓞 F) * w267720 y j₁) = g * cc
  w388209 : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  w637925 : g ≠ 0
  w007331 : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  w566705 : v896959.w168457 a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  w267250 : v896959.w168457 cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  w579190 : v896959.w168457 g ≤ N * J
  w202884 : v896959.w168457 s₀ ≤ w951485 N q d t * J
  w353940 : v896959.w168457 t₀ ≤ w951485 N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def w198262 (w151872 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (w254510 : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c
      w i) →
    (∀ w i b, w (w577833 B (w254510 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (w151872 N q d t u : ℝ) * w758976 B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F), w391704 N q d t B w254510 y c J
        num ε θ

def w683539 (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (w461042 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, w577833 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    w508213 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (w577833 B (w461042 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, v896959.w168457 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * w758976 B ≤ J →
    ∃ (w916375 : w111218 N q (w818331 N t) → 𝓞 F) (y' : w111218 N q (w818331 N t) × Fin N × Fin (N - 1) → 𝓞 F)
      (A : w111218 N q (w818331 N t) → 𝓞 F) (M : ℤ),
      w977125 N q d t B T a y ((cN N q d t u : ℝ) * w758976 B) J w916375 y' A M

def w287055 (w593578 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, v896959.w168457 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (w593578 N q d t u : ℝ) * w758976 B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
      1) < v818239 ξ →
    ∃ (j₁ j₂ : Fin N) (w403562 : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      w470308 N q d t u y ((w593578 N q d t u : ℝ) * w758976 B) J j₁ j₂ w403562 M₀ a cc g s₀ t₀ h'

def w704571 : Prop :=
  ∀ (N q d t u : ℕ) (S E w075134 w937499 x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * w493496 N q d t * w851471 N q d t + w493496 N q d t) - w852908 N q t * S - d * N * w786239 N q -
        d) * J ≤ w075134 →
    w852908 N q t * E - w852908 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * w786239 N q * J ≤ w937499 →
    w075134 + w937499 ≤ x →
    0 ≤ w311434 N q d t u 0 0 ∧ w311434 N q d t u 0 0 + 1 / (w898457 N q d t u :
        ℝ) ≤ w765310 N q d t u 0 * (x / J)

def w496522 : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) -
      1) * h' → h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ w311434 N q d t u h' j ∧ w311434 N q d t u h' j + 1 / (w898457 N q d t u :
          ℝ) ≤ w765310 N q d t u j * (x / J)

def w712664 (w151872 cN w593578 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (w710829 N q t + w818331 N t + w851471 N q d t * d + d + 4) * (w151872 N q d t u + cN N q d t u + w593578 N q d t u
      + 1)

def w894545 : Prop :=
  ∀ w151872 cN w593578 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, w198262 w151872 → w683539 cN → w287055 w593578 → w704571 →
      w496522 →
    w254997 → w135572 (w712664 w151872 cN w593578)

def w326709 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def w465163 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (w851471 N q d t + 1) * w326709 N d

def w248940 (N q d t _u : ℕ) : ℕ :=
  w087953 d * (2 + w823957 N q t * d + (d + 2) * w710829 N q t * w823957 N q t + w710829 N q t * w823957
      N q t * d +
    w823957 N q t + w818331 N t * w823957 N q t * d + w818331 N t * d) + N + 1

def w435140 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

end w403962.w560503
