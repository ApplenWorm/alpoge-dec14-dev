import P.M06603
import P.M94209

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module Height w408040.w064542

open Classical in
def w563317 {F τ : Type} [Field F] {Λ : Set τ} (s : v329938 F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (b : τ) (a : Fin s.N) : MvPolynomial (Fin q) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j) (s.σ (a, b))

def w319688 : Prop :=
  ∀ (F τ : Type) [Field F] (Λ : Set τ) (s : v329938 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N), (w563317 s z y b a).IsHomogeneous s.m

def w771896 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : v329938 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (G : Matrix (Fin q) (Fin q) F) (c : Fin q → F)
    (b : τ), s.w895947 ρ z → (∀ j, v864413 ρ z (y j)) →
    (∀ a, w563317 s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (w563317 s z y b a)) ∧
      ∀ p, w352313 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (w352313 z y p)

def w209464 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : v329938 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), s.w895947 ρ z → (∀ j, v864413 ρ z (y j)) →
    ∀ b b' a, C (z b') ^ (s.W + s.k) * w563317 s z y b a = C (z b) ^ (s.W + s.k) * w563317 s z y b' a

def w873072 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : v329938 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ), s.w895947 ρ z →
    (∀ j, v864413 ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b ≠ 0 →
    ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (w563317 s z y b a) = 0) → t = 0

open Classical in
def w453565 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (n : ℕ) (τ : Type) [Fintype τ] (Λ : Set τ) (s : v329938 F Λ)
    (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b b' : τ) (a : Fin s.N), Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n →
    (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → (∀ j l, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) →
    w681076 v (w563317 s z y b' a) ≤
        (2 * n + 1) ^ (2 * n) * q ^ s.m * (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W ∧
      (IsNonarchimedean v → w021005 v (w563317 s z y b' a) ≤
        (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W)

open Classical in
def w707857 : Prop :=
  ∀ (F τ : Type) [Field F] [NumberField F] [Fintype τ] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F),
    logHeight z ≤ w836256 Λ z y

end w439130.v861911.w063824
