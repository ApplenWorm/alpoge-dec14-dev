module
public import P.M69270
public import P.M53298

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

structure v963597 (k : Type) [Field k] [NumberField k] (r : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  [algebra : Algebra k K]
  ξ : Fin (r + 1) → K
  o : Fin (r + 1)
  one : ξ o = 1
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation ℚ K K)
attribute [instance] v963597.field v963597.charZero v963597.algebra

namespace v963597
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : v963597 k r)
def w794513 (G : Finset Z.K) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w439130.V.v294081 Z.K F) : Prop :=
  z Z.o ≠ 0 ∧ (∀ g ∈ G, g ∈ φ.A) ∧ (∀ l, Z.ξ l ∈ φ.A ∧ φ.val (Z.ξ l) = z l / z Z.o) ∧
    ∀ c : k, algebraMap k Z.K c ∈ φ.A ∧ φ.val (algebraMap k Z.K c) = algebraMap k F c
def w667821 (b : Fin (r + 1)) : Subalgebra k Z.K := Algebra.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b)
def w466165 (u : Z.K) : Fin Z.n → Z.K := fun i => Z.D i u
def v110816 (b : Fin (r + 1)) : Submodule (Z.w667821 b) (Fin Z.n → Z.K) := Submodule.span _ (Z.w466165 '' Z.w667821 b)
def w224721 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Submodule (Z.w667821 b) (Fin Z.n → Z.K) :=
  Z.v110816 b ⊔ Submodule.span _ {(t / Z.ξ b ^ e)⁻¹ • Z.w466165 (t / Z.ξ b ^ e)}
def w017133 (t : Z.K) (e κ : ℕ) (f : Z.K) : Prop := ∀ b, Z.ξ b ≠ 0 → f / Z.ξ b ^ κ ∈ Submodule.span (Z.w667821 b)
  {y | ∃ M : Matrix (Fin Z.n) (Fin Z.n) Z.K, (∀ i, M i ∈ Z.w224721 t e b) ∧ y = M.det}
variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
def v489398 (ω : w352902 ρ) (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) : Z.K := ∑ l, aeval Z.ξ (ω.c a Z.o l) * δ (Z.ξ l)
def v015178 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (I : Fin Z.n → Fin g) : Z.K := (Matrix.of fun i => w (I i)).det
end v963597

def w085997 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ)
  (P : ℝ → ∀ (F : Type) [Field F] [Algebra k F], (Fin (r + 1) → F) → Prop),
  (∀ C C' (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), C ≤ C' → P C F z → P C' F z) →
  (∀ Z : v963597 k r, ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w439130.V.v294081 Z.K F), Z.w794513 G z φ → P C F z) →
  ∃ C, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → P C F z
def w302446 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : v963597 k r)
  (s : MvPolynomial (Fin (r + 1)) k) (e κ : ℕ), s.IsHomogeneous e → aeval Z.ξ s ≠ 0 → ∀ (τ : Type) [Fintype τ] (f : τ → Z.K),
  (∀ i, Z.w017133 (aeval Z.ξ s) e κ (f i)) → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : Finset Z.K) (C : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ (z : Fin (r + 1) → F) (φ : w439130.V.v294081 Z.K F), Z.w794513 G z φ →
      logHeight (fun i => φ.val (f i)) ≤ w166684 z (aeval z s) e + (κ + ε) * logHeight z + C * (1 + Real.log |(discr F : ℝ)|)
def w573820 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : w352902 ρ) (Z : v963597 k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  (∀ a b, Z.ξ b ≠ 0 → (fun i => Z.v489398 ω a (Z.D i)) ∈ Z.v110816 b) ∧
  Submodule.span Z.K (Set.range fun a i => Z.v489398 ω a (Z.D i)) = ⊤ ∧
  (ω.v556251 → ∀ a δ δ', δ (Z.v489398 ω a δ') - δ' (Z.v489398 ω a δ) = Z.v489398 ω a ⁅δ, δ'⁆)
def w102377 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : v963597 k r), 0 < Z.n →
  ∀ (g : ℕ) (w : Fin g → Fin Z.n → Z.K), (∀ a b, Z.ξ b ≠ 0 → w a ∈ Z.v110816 b) → Submodule.span Z.K (Set.range w) = ⊤ →
  ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), 0 < e → s.IsHomogeneous e → aeval Z.ξ s ≠ 0 →
  ∃ (N : ℕ) (f : Fin N → Z.K) (G : Finset Z.K) (c C : ℝ), 0 < c ∧ (∀ i, Z.w017133 (aeval Z.ξ s) e 1 (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w439130.V.v294081 Z.K F), Z.w794513 G z φ →
      (1 + c) * logHeight z ≤ logHeight (fun i => φ.val (f i)) + C * finrank ℚ F
def w049730 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : v963597 k r) (τ : Type) [Fintype τ]
  (f : τ → Z.K) (i₀ : τ), f i₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i => f i / f i₀)) (Z.ξ l)) →
  ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w439130.V.v294081 Z.K F), Z.w794513 G z φ →
    logHeight z ≤ C * (logHeight (fun i => φ.val (f i)) + finrank ℚ F)
def v579857 {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : w352902 ρ) (Z : v963597 k r) : Prop := ∃ E : IntermediateField k Z.K, 0 < finrank Z.K Ω[Z.K⁄E] ∧
  finrank E (Submodule.span E (Set.range fun a =>
    ∑ l, aeval Z.ξ (ω.c a Z.o l) • KaehlerDifferential.D E Z.K (Z.ξ l))) ≤ finrank Z.K Ω[Z.K⁄E]
def w664416 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : w352902 ρ), ω.v556251 → ∀ Z : v963597 k r,
  (∀ i, aeval Z.ξ (ρ i) = 0) → let f := Z.v015178 fun a i => Z.v489398 ω a (Z.D i); ∀ I₀, f I₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I => f I / f I₀)) (Z.ξ l)) ∨ v579857 ω Z
def w194943 : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : w352902 ρ) (Z : v963597 k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  v579857 ω Z → ∃ G : Finset Z.K, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : w439130.V.v294081 Z.K F), Z.w794513 G z φ →
    ω.w733592 fun l => algebraMap F (AlgebraicClosure F) (z l)
def w691335 : Prop := w085997 → w302446 → w573820 → w102377 → w049730 → w585372
def w026525 : Prop := w085997 → w302446 → w573820 → w049730 → w664416 →
  w194943 → w682861
end w387988.w607049
