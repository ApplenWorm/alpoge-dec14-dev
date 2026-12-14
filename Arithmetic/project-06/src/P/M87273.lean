module
public import P.M81242

@[expose] public section

noncomputable section
namespace w439130.V.w121505.v126221
open MvPolynomial w439130.V.w618655
open w439130.w966260.w930355 (v721114 w526300)
open w439130.V.w214750.v126221 (subst w738751)
open Fintype (card)

def v538031 (a A L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => A * (v538031 a A L i + w353121 a 1) + 2

def w724437 (a A L m n : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 2 * (w724437 a A L m n k + 2) ^ size (A * (v538031 a A L (n - k) + w353121 a 1))

def v455516 (a A L m n i : ℕ) : ℕ := w724437 a A L m n (n - i)

def w603520 (N m : ℕ) (J : ℝ) {ι : Type} (y : ι → ℚ) : Prop :=
  ∀ H : MvPolynomial ι ℤ, H ≠ 0 → w439130.v665907 N m J H → aeval y H ≠ 0

def System (X L : ℕ) {σ τ : Type} [Fintype τ] (p : σ → ℚ) (ω : τ → ℚ) (U : Finset τ) : Prop :=
  ∃ ρ : τ → MvPolynomial (σ ⊕ τ) ℤ, (∀ i, v721114 X (size L) (ρ i)) ∧ w991101 U (fun i => subst p (ρ i)) ω

def w103790 : Prop := ∀ (σ υ : Type) (p : σ → ℚ) (H : MvPolynomial (σ ⊕ υ) ℤ), H ≠ 0 → subst p H = 0 →
  ∃ H' : MvPolynomial σ ℤ, H' ≠ 0 ∧ H'.totalDegree ≤ H.totalDegree ∧ (∀ b, ∃ e, H'.coeff b = H.coeff e) ∧
    aeval p H' = 0

def w025384 : Prop := ∀ (σ τ : Type) [Fintype τ] [DecidableEq τ] (p : σ → ℚ) (U : Finset τ)
  (ρ : τ → MvPolynomial (σ ⊕ τ) ℤ) (ω : τ → ℚ) (H : MvPolynomial (σ ⊕ U) ℤ),
  w991101 U (fun i => subst p (ρ i)) ω → subst p H ≠ 0 → aeval (Sum.elim p (ω ∘ Subtype.val)) H = 0 →
    ∃ j ∈ U, ∃ H' : MvPolynomial (σ ⊕ τ) ℤ, H'.totalDegree ≤ H.totalDegree ∧
      w526300 H' ≤ H.totalDegree ^ H.totalDegree * w526300 H ∧
      w991101 (U.erase j) (fun i => subst p (Function.update ρ j H' i)) ω

def w713424 : Prop := ∀ (ι : Type) [Fintype ι] (a ℓ m X : ℕ) (J : ℝ) (H : MvPolynomial ι ℤ), card ι ≤ a → a ≤ ℓ →
  0 < m → 2 ≤ X → w439130.v665907 (size ℓ) m J H →
    size ℓ ^ size ℓ * w526300 H ≤ max X ⌈Real.exp (J / m)⌉₊ ^ size (ℓ + 2)

def v155653 : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L ℓ m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ) (U : Finset τ), s + card τ ≤ a → a ≤ ℓ → L ≤ ℓ + 2 → 0 < m → 2 ≤ X → System X L p ω U →
  ¬ w603520 (size ℓ) m J (Sum.elim p (ω ∘ Subtype.val : U → ℚ)) →
    ¬ w603520 (size ℓ) m J p ∨ ∃ j ∈ U, System (max X ⌈Real.exp (J / m)⌉₊) (ℓ + 2) p ω (U.erase j)

def w625484 : Prop := ∀ a A L i : ℕ, w353121 a 3 ≤ A → 0 < L →
  L ≤ v538031 a A L i ∧ v538031 a A L i ≤ v538031 a A L (i + 1) ∧ v538031 a A L i + w353121 a 1 ≤ A ^ (2 * i + 1) * L

def w850638 : Prop := ∀ a A L n : ℕ, w353121 a 3 ≤ A → 0 < L → n ≤ a →
  A * (v538031 a A L n + w353121 a 1) + n + 1 ≤ A ^ (2 * n + 2) * L

def w902614 : Prop := ∀ (a A L m n X : ℕ) (J : ℝ), w353121 a 3 ≤ A → 0 < L → 2 ≤ X → n ≤ a →
  ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X ≤ J → ∀ i ≤ n,
    0 < v455516 a A L m n i ∧ m ≤ v455516 a A L m n i ∧
    4 * ((v455516 a A L m n i + 2) ^ size (A * (v538031 a A L i + w353121 a 1)) : ℕ) * Real.log X ≤ J ∧
    (i < n → v455516 a A L m n i = 2 * (v455516 a A L m n (i + 1) + 2) ^ size (A * (v538031 a A L (i + 1) + w353121 a 1)))

def w448512 : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L A m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ), s + card τ ≤ a → w353121 a 3 ≤ A → a ≤ L → 0 < L → 2 ≤ X →
  ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J →
  w603520 (size (A ^ (2 * card τ + 2) * L)) m J p →
    ∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + w353121 a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + w353121 a 1)) : ℕ) * Real.log X' ≤ J ∧
      w603520 (size (A * (L' + w353121 a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))

def v527048 : Prop := w311652 → w768274 → w448512 → v258121

def w933804 : Prop := w738751 → w025384
def w946554 : Prop := w103790 → w025384 → w713424 → v155653
def w735583 : Prop := w625484 → w850638 → w902614
def w263537 : Prop := v155653 → w625484 → w902614 → w448512

end w439130.V.w121505.v126221
