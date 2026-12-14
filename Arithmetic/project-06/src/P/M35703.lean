import P.M78463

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

def v864413 {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F) (x y : τ → L) : Prop :=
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
def v329938.v080867 {τ L : Type} {Λ : Set τ} (s : v329938 F Λ) [Field L] [Algebra F L] (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure v329938.w895947 {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : v329938 F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, v864413 ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.v080867 a b z y = z b ^ (s.W + s.k) * s.v080867 a c z y
  w049674 : ∀ y, v864413 ρ z y → ∀ a b (t : F), s.v080867 a b z (y + t • z) = s.v080867 a b z y
  free : ∀ y : τ → AlgebraicClosure F, v864413 ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.v080867 a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y = t • (algebraMap F _ ∘ z)

def w778724 (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧ (c ∈ Λ → P c ≠ 0)
end

def w769028 (w045661 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : v329938 F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → w045661 ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.w895947 ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ w743146 (fun _ => ()) Λ z +
        A n * (w913095 ρ + w913095 s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def w323127 (w045661 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → w045661 ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → w778724 Λ G → (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤ w743146 (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (w913095 (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def v419420 : Prop := ∃ A C, w769028 True Set.univ A C C ∧ w323127 True Set.univ A C C

def w564828 : Prop := ∀ d, ∃ A C, w769028 True {d} A (fun _ _ => 1) C ∧ w323127 True {d} A (fun _ _ => 1) C

def w374723 : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧
  w769028 False Set.univ A C C ∧ w323127 False Set.univ A C C

def w906888 : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ),
  w769028 True Set.univ A (fun n _ => B n) C ∧ w323127 True Set.univ A (fun n _ => B n) C

end w439130.v861911
