module
public import P.M46178

@[expose] public section

noncomputable section

namespace w387988.w533159

open NumberField IsDedekindDomain Module Polynomial w351061

def w826430 {F : Type} [Field F] (A B : F[X]) (z w : F) : F := z * A.eval w + B.eval w

def w300808 : Prop := w194214 → w043987 → w855023

open scoped Classical in
def w129652 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F) (A B : F[X])
      (v : HeightOneSpectrum (𝓞 F)) (z : F),
    (∀ ρ ∈ w558453 τ p, v.valuation F ρ ≤ 1) →
    (∀ ρ ∈ w558453 τ p, ∀ ρ' ∈ w558453 τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) →
    (∀ k, v.valuation F (A.coeff k) ≤ 1) → (∀ k, v.valuation F (B.coeff k) ≤ 1) →
    (∀ i, w826430 A B (p i) (τ (p i)) = 0) →
    (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) →
    z ∉ w558453 τ p → w826430 A B z (τ z) ≠ 0 →
    (1 < v.valuation F z ∨ ∃ ρ ∈ w558453 τ p, v.valuation F (z - ρ) < 1) →
    (1 : ℝ) ≤ (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
      ((∑ i, (w831729 v (z - p i) : ℝ)) + w831729 v (w826430 A B z (τ z))) / 2 +
      ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

open scoped Classical in
def w340693 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ (M : ℕ) (p : Fin M → F) (A B : F[X]),
      (∀ i, w826430 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ w558453 τ p →
          w826430 A B z (τ z) ≠ 0 →
          w372658 (w749971 p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (w826430 A B z (τ z))) / 2 +
              ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, ht (z - ρ) + C

def w855326 : Prop :=
  w129652 → w321280 → w024095 → w663904 → w251289 →
    w340693

def w452600 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]) (n : ℕ), A.natDegree ≤ n →
    B.natDegree ≤ n → ∃ c : ℝ, ∀ z w : F, ht (w826430 A B z w) ≤ ht z + n * ht w + c

open scoped Classical in
def w109427 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, w239507 τ T →
      ∀ (M n : ℕ) (p : Fin M → F) (A B : F[X]), Function.Injective p → (∀ i, p i ∈ T) →
        n + 8 ≤ M → A.natDegree ≤ n → B.natDegree ≤ n →
          (∀ i, w826430 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z ∈ T,
            z ∉ w558453 τ p → w826430 A B z (τ z) ≠ 0 → ht z ≤ C

def w467342 : Prop :=
  w513210 → w340693 → w452600 → w251289 → w239727 →
    w602345 → w977479 → w109427

def w411447 : Prop :=
  ∀ (K : Type) [Field K] (M n : ℕ) (w715738 : Fin M → K × K), M < 2 * (n + 1) →
    ∃ A B : K[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ n ∧ B.natDegree ≤ n ∧
      ∀ i, w826430 A B (w715738 i).1 (w715738 i).2 = 0

def w783404 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, w239507 τ T → T.Infinite →
      ∃ A B : F[X], A ≠ 0 ∧ IsCoprime A B ∧ {z ∈ T | w826430 A B z (τ z) = 0}.Infinite

def w484313 : Prop :=
  w411447 → w109427 → w783404

def w277532 : Prop :=
  ∀ (K : Type) [Field K] (A B : K[X]) (n : ℕ), IsCoprime A B → 1 ≤ n →
    max A.natDegree B.natDegree = n → ∃ u v : K[X], u * A + v * B = 1 ∧
      u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1

def w700690 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]), IsCoprime A B → ∃ c : ℝ, ∀ w : F,
    A.eval w ≠ 0 → (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + c

def w349473 : Prop := w277532 → w700690

def w903323 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (A B : F[X]), A ≠ 0 →
    IsCoprime A B → {z ∈ T | w826430 A B z (τ z) = 0}.Infinite →
      A.natDegree ≤ 1 ∧ B.natDegree ≤ 1

def w931685 : Prop := w700690 → w239727 → w903323

def w032555 : Prop :=
  ∀ (S : Set ℂ) (a b α β γ δ : ℂ), a ≠ 0 → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) →
    {z ∈ S | α * (a * z + b) * starRingEnd ℂ (a * z + b) + β * (a * z + b) +
      γ * starRingEnd ℂ (a * z + b) + δ = 0}.Infinite →
      (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ (S ∩ w900622 a' b' c').Infinite) ∨
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def w510293 : Prop :=
  ∀ S : Set ℂ, w209991 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ w900622 a b c).Infinite) ∨
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def w936767 : Prop :=
  v092584 → w783404 → w903323 → w032555 →
    w510293

def w692987 : Prop := w510293 → w769957

end w387988.w533159
