module
public import P.M53298

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def w030724 : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def w097822 : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}

def w236986 : ℕ := finrank k (w097822 k K)

def v566686 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

variable {k K}

structure w887255 (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def w027929 (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def v319926 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, w351061.ht ((G.coeff i).coeff j)

def v998863 : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], w030724 F K → w236986 F K = g → (v566686 F K).encard ≤ B

def w306612 : Prop := ∀ g, 2 ≤ g → ∃ N n : ℕ, ∀ d, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], w030724 F K → w236986 F K = g → N < (v566686 F K).encard →
      ∃ (G : F[X][X]) (t y : K), w887255 G t y ∧ w027929 G n ∧ v319926 G ≤ C * (1 + Real.log |(discr F : ℝ)|)

def w919933 : Prop := ∀ g, 2 ≤ g → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Fin (B + 1) → Type) [∀ i, Field (K i)] [∀ i, Algebra F (K i)],
    (∀ i, w030724 F (K i) ∧ w236986 F (K i) = g ∧ N < (v566686 F (K i)).encard) →
      ∃ i j, i ≠ j ∧ Nonempty (K i ≃ₐ[F] K j)

def w301606 : Prop := ∀ g, 2 ≤ g → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K], w030724 F K → w236986 F K = g → (v566686 F K).encard ≤ B

def w944194 : Prop := ∀ n d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K), w030724 F K → 2 ≤ w236986 F K → w887255 G t y →
    w027929 G n → G.IsPrimitive → {p : F × F | G.evalEval p.1 p.2 = 0}.encard ≤ B

def w500844 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → w887255 (X ^ 2 - C f) t y → w030724 k K ∧ w236986 k K = (f.natDegree - 1) / 2

def w283900 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + w236986 k K = n * finrank k⟮t⟯ K + 1

open w439130.V in
def v918386 : Prop :=
  ((∀ d, w389554 {d} fun C L => C * (1 + L)) → v998863) ∧
  ((w389554 Set.univ fun C L => C * (1 + L)) → w306612 ∧ w919933) ∧
  ((∀ d, w389554 {d} fun C L => L + C) → w301606 ∧ w944194)

end w387988.w897473
