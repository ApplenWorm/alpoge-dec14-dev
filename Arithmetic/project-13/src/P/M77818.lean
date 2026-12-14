import P.M65388

noncomputable section
namespace w439130.v861911
open NumberField Height MvPolynomial Module

section
variable {F : Type} [Field F]

open Classical in
def w743146 [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

def w913095 [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2

def v864413 {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F)
    (x y : τ → L) : Prop :=
  ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

open Classical in
structure v329938 (F : Type) [Field F] {τ : Type} (Λ : Set τ) where
  m : ℕ
  W : ℕ
  k : ℕ
  N : ℕ
  σ : Fin N × τ → MvPolynomial (τ ⊕ τ) F
  pos : 0 < m
  homogeneous : ∀ p, (σ p).IsWeightedHomogeneous
    (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun l => (if l ∈ Λ then 0 else 1, 1)) (W, m)

open Classical in
def v329938.v080867 {τ L : Type} {Λ : Set τ} (s : v329938 F Λ) [Field L] [Algebra F L]
    (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure v329938.w895947 {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : v329938 F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, v864413 ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.v080867 a b z y =
      z b ^ (s.W + s.k) * s.v080867 a c z y
  w049674 : ∀ y, v864413 ρ z y → ∀ a b (t : F), s.v080867 a b z (y + t • z) = s.v080867 a b z y
  free : ∀ y : τ → AlgebraicClosure F, v864413 ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.v080867 a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y =
        t • (algebraMap F _ ∘ z)

def w778724 (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧
      (c ∈ Λ → P c ≠ 0)
end

def w769028 (w045661 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
      (ρ : ι → MvPolynomial τ F)
    (s : v329938 F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → w045661 ∨ Λ = ∅ → Fintype.card ι ≤ n →
        Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.w895947 ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ w743146 (fun _ => ()) Λ z +
        A n * (w913095 ρ + w913095 s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def w323127 (w045661 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
      (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → w045661 ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → w778724 Λ G →
        (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤
          w743146 (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (w913095 (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

end w439130.v861911

end

namespace w439130.v861911

def w609506 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def w892801 (e : ℕ → ℕ) (n j : ℕ) : ℕ := (w609506 e)^[j] n
def w341072 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j => B (w892801 e n j) d
def w724329 (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def w297667 (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def w032286 (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def w929594 (q m : ℕ) : ℕ := (w032286 q m + 1) ^ (2 * q)
def v739766 (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * w724329 (w892801 e (w297667 n) (w297667 n)) + w297667 n + 1 + 8 *
      (n + 1) ^ 3 +
    w929594 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := w341072 e B (w297667 n) d

end w439130.v861911

noncomputable section
namespace w439130.v861911
open NumberField Height MvPolynomial Module w313156

open Classical in
def w544777 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F)
    (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t,
        if I t ∈ Λ then x (J t) / x (I t) else 1

def w017512 (w045661 : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L]
      [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), w045661 ∨ Λ = ∅ →
        Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, v721114 β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) →
          (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ v721114 (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 =
            β ∘ .inl} =>
          w544777 Λ x v p.1.1 p.1.2) ≤
          ∑ s, w485692 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b,
              w485692 β x b + w743146 β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

end State

end w439130.v861911

end
