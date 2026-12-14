module
public import P.M78959
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial

def w254265 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def w798334 (V : ℕ → ℕ) : Prop := ∀ g m : ℕ, m ≤ g → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ g) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ w254265 I x) →
      (T.card : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def w987627 (G : ℚ[X][X]) : MvPolynomial (Fin 2) ℚ :=
  G.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

def w292549 : Prop := ∀ (S : Type) [CommRing S] [Algebra ℚ S] (G : ℚ[X][X]) (s t : S),
  MvPolynomial.aeval ![s, t] (w987627 G) = G.eval₂ (eval₂RingHom (algebraMap ℚ S) s) t

def w251082 : Prop := ∀ (G : ℚ[X][X]) (r : ℕ), w384671 G r → (w987627 G).totalDegree ≤ r

def w336904 : Prop := ∀ G : ℚ[X][X], G ≠ 0 →
  ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {w987627 G}) ≤ 1

def w911250 : Prop := ∀ (G : ℚ[X][X]) (g : ℕ) (p q : ℚ[X]), w480661 G → w782387 G g → 1 ≤ g →
  G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def w856754 : Prop := ∀ (G : ℚ[X][X]) (r : ℕ) (p q : ℚ[X]), w384671 G r →
  w907444 G r → G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def w657744 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  w480661 G → w384671 G r → (∃ e, 1 ≤ e ∧ w782387 G e) → 1 ≤ N →
    ((w337788 G a b N).ncard : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ)

def w742185 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (X : ℝ), G ≠ 0 →
  w384671 G r → w907444 G r → 1 ≤ X → ((w856513 G X).ncard : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def w905655 : Prop := ∀ V : ℕ → ℕ, w798334 V → w252413 → w418830 → w060376 →
  w073015 → w292549 → w251082 → w336904 → w911250 → w657744 V

def w229267 : Prop := ∀ V : ℕ → ℕ, w798334 V → w292549 → w251082 → w336904 →
  w856754 → w742185 V

def w475232 : Prop := ∀ V : ℕ → ℕ, w657744 V → w252563

def w125493 : Prop := ∀ V : ℕ → ℕ, w742185 V → w065490

def w227225 : Prop := ∀ m r : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ r) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ w254265 I x) →
      (T.card : ℝ) ≤ C * X ^ ε

def w328049 : Prop := ∀ V : ℕ → ℕ, w798334 V → w227225

end w439130.w979832.w569116
