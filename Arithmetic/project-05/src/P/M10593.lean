module
public import P.M61995
public import P.M77372

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField MvPolynomial Pointwise

structure w192698 : Type 1 where
  k : Type
  [field : Field k]
  [numberField : NumberField k]
  r : ℕ
  ι : Type
  ρ : ι → MvPolynomial (Fin (r + 1)) k
  homogeneous : v178736 ρ
  ω : w473788 ρ
  G : ω.w606158
  spanning : ω.v862333
  closed : ω.v556251
  E : Type
  [w415729 : Field E]
  [algebra : Algebra k E]
  [closure : IsAlgClosure k E]

attribute [instance] w192698.field w192698.numberField w192698.w415729 w192698.algebra w192698.closure

def v140306 {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∀ s ∈ H, ∃ s' ∈ H, m • s' = s

def w284851 (F : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, j ≠ 0 → ∃ (a b : Polynomial ℤ) (R : ℤ), R ≠ 0 ∧ a * F + b * (Polynomial.X ^ j - 1) = Polynomial.C R

def w038048 {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (q : ℕ) (τ : E ≃ₐ[k] E) :
    Prop :=
  (∀ a, a ∈ O ↔ τ a ∈ O) ∧ ∀ a ∈ O, O.valuation (τ a - a ^ q) < 1

def w402338 {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (p : ℕ) (I : Set (E ≃ₐ[k] E)) :
    Prop :=
  {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ}.Finite

namespace w192698
variable (S : w192698) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def v089970 (τ : S.E ≃ₐ[S.k] S.E) : Module.End ℤ (S.G.v294081 S.E) :=
  (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E)).toIntLinearMap

def const (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] :
    S.G.v294081 S.E →+ S.G.v294081 K :=
  S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K)

def w911943 (D : Derivation S.E K K) (P : S.G.v294081 K) (a : Fin S.ω.g) : K :=
  S.G.v489398 S.homogeneous a (D.restrictScalars S.k) P

def v129616 (P : S.G.v294081 K) : Prop :=
  ∃ o ξ, S.ω.w402805 o ξ ∧ P.v753664 ξ ∧ IntermediateField.adjoin S.E (Set.range ξ) = ⊤

def w213036 (P : S.G.v294081 K) : Set (S.G.v294081 S.E) := {p | P.w440010 S.E p}

def w885065 (P : S.G.v294081 K) : AddSubgroup (S.G.v294081 S.E) := AddAction.stabilizer (S.G.v294081 S.E) (S.w213036 P)

def w785189 (A : Set (S.G.v294081 S.E)) (δ : S.G.v294081 K) : Prop :=
  ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → (∀ p ∈ A, aeval p.1.rep q = 0) →
    aeval δ.1.rep q = 0

def w486858 (P : S.G.v294081 K) (A : Set (S.G.v294081 S.E)) : Prop := A ⊆ S.w213036 P ∧ S.w785189 A P

def w788159 (P : S.G.v294081 K) (δ : S.G.v294081 L) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D, S.w911943 D P = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∀ D : Derivation S.E L L, ∑ a, lam a • S.w911943 D δ a = 0

def w448409 (H₀ H : AddSubgroup (S.G.v294081 S.E)) : Prop :=
  H₀ ≤ H ∧ (H₀.addSubgroupOf H).FiniteIndex ∧ v140306 H₀ ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.v294081 K₀), S.v129616 Z ∧ S.w213036 Z = H₀

def v661921 (O : ValuationSubring S.E) (x : Fin (S.r + 1) → S.E) : Prop :=
  (∀ l, x l ∈ O) ∧ ∃ o, S.ω.Λ o = ∅ ∧ O.valuation (x o) = 1

def Integral (O : ValuationSubring S.E) (p : S.G.v294081 S.E) : Prop := ∃ x, p.v753664 x ∧ S.v661921 O x

def v154270 (O : ValuationSubring S.E) (p q : S.G.v294081 S.E) : Prop :=
  ∃ x y, p.v753664 x ∧ q.v753664 y ∧ S.v661921 O x ∧ ∀ l, O.valuation (x l - y l) < 1

def w966096 (O : ValuationSubring S.E) : Prop :=
  (∀ j l α, algebraMap S.k S.E ((S.G.law j l).coeff α) ∈ O) ∧ S.Integral O 0 ∧
    ∀ (p q : S.G.v294081 S.E) x y, p.v753664 x → q.v753664 y → S.v661921 O x → S.v661921 O y →
      ∃ j, S.v661921 O fun l => aeval (Sum.elim x y) (S.G.law j l)

end w192698
end w387988.w430892
