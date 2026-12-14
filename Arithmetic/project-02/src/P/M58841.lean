import Mathlib

noncomputable section

open Polynomial Finset
open scoped Classical

namespace w439130.w440473

structure v921748 (K : Type) [Field K] where
  ord : K → ℤ
  π : K
  w200714 : π ≠ 0
  w016624 : ord π = 1
  zero : ord 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  nat : ∀ n : ℕ, n ≠ 0 → ord (n : K) = 0

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]

namespace v921748

variable (v : v921748 K)

def w961495 (n : ℤ) (a : K) : Prop := a = 0 ∨ n ≤ v.ord a

def v798554 (a : K) : ℤ := max 0 (-v.ord a)

def w945363 (c : K) (l n : ℤ) (h : K[X]) : Prop := ∀ j : ℕ, v.w961495 (n - j * l) ((taylor c h).coeff j)

def v500975 (I : Finset K) (c : K) (l : ℤ) : Finset K := I.filter fun x => v.w961495 l (x - c)

def w223642 (I : Finset K) (ρ σ : ℤ) : Prop := ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ρ ≤ v.ord (x - y) ∧ v.ord (x - y) ≤ σ

def v601940 (I : Finset K) (ρ σ : ℤ) : Finset (ℤ × Finset K) :=
  ((Ioc ρ σ ×ˢ I).image fun p => (p.1, v.v500975 I p.2 p.1)).filter fun E => 2 ≤ #E.2

def w562726 (I : Finset K) (ρ : ℤ) (c : K) (l : ℤ) : Prop := c ∈ I ∧ ρ ≤ l ∧ 2 ≤ #(v.v500975 I c l)

def up (I : Finset K) (ρ : ℤ) (μ : ℤ × Finset K → ℤ) (c : K) (l : ℤ) : ℤ := ∑ i ∈ Ioc ρ l, μ (i, v.v500975 I c i)

def v814383 (I : Finset K) : ℕ := (I ×ˢ I).sup fun p => (v.ord (p.1 - p.2)).natAbs

def T (k : Type) [Field k] [Algebra k K] : Set (Derivation k K K) := {e | ∀ a, v.w961495 0 a → v.w961495 0 (e a)}

def Over [Algebra K L] (V : ValuationSubring L) : Prop := ∀ a : K, algebraMap K L a ∈ V ↔ v.w961495 0 a

end v921748

def wt (c : ℝ) (n j : ℕ) : ℝ := if 2 ≤ j ∧ j < n then j * (n + 1 - j) / n - c else 0

def v921748.F (v : v921748 K) (c : ℝ) (I : Finset K) : ℝ := ∑ E ∈ v.v601940 I (-v.v814383 I) (v.v814383 I), wt c #I #E.2

inductive w662671 : ℕ → (Derivation k K K → K) → Prop
  | const (a : K) : w662671 0 fun _ => a
  | lin (x : K) : w662671 1 fun e => e x
  | zero (n : ℕ) : w662671 n fun _ => 0
  | add {n : ℕ} {f g : Derivation k K K → K} : w662671 n f → w662671 n g → w662671 n fun e => f e + g e
  | mul {m n : ℕ} {f g : Derivation k K K → K} : w662671 m f → w662671 n g → w662671 (m + n) fun e => f e * g e

def w435135 (k : Type) [Field k] [Algebra k L] (V : ValuationSubring L) : Submodule V Ω[L⁄k] :=
  Submodule.span V (Set.range fun a : L => a⁻¹ • KaehlerDifferential.D k L a)

def w420940 : Prop := ∀ (k L Λ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ w435135 k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

def v921748.w045661 (v : v921748 K) (Z : Finset K) : ℝ := ∑ z ∈ Z, (v.v798554 z : ℝ)

variable (k) in
structure Flat (Z : Finset K) (γ : v921748 K → ℕ) (𝒱 : Set (v921748 K)) : Prop where
  bdd : ∀ a : K, ∃ M : ℤ, ∀ v ∈ 𝒱, |v.ord a| ≤ M
  dual : ∀ v ∈ 𝒱, ∀ w : Ω[K⁄k], (∀ e ∈ v.T k, v.w961495 0 (e.liftKaehlerDifferential w)) →
    ∃ (n : ℕ) (a b : Fin n → K), (∀ i, v.w961495 0 (a i) ∧ v.w961495 0 (b i)) ∧ w = ∑ i, a i • KaehlerDifferential.D k K (b i)
  w401430 : ∀ (N : ℕ) (Δ : Derivation k K K → K), w662671 N Δ → (∃ e, Δ e ≠ 0) → ∀ η : ℝ, 0 < η → ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 1 ≤ M ∧
    ∀ v ∈ 𝒱, ∃ e ∈ v.T k, Δ e ≠ 0 ∧ (v.ord (Δ e) : ℝ) ≤ v.ord u / M + N * γ v + η * v.w045661 Z
  fib : ∀ S : Finset K, ∃ k' : IntermediateField k K, (∃ z ∈ Z, Transcendental k' z) ∧
    ∀ V : ValuationSubring K, (∀ a ∈ k', a ∈ V) → (∀ a ∈ S, a ∈ V) ∨ ∃ v ∈ 𝒱, v.Over V

end w439130.w440473
