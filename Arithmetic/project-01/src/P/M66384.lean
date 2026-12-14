import P.M61655
import P.M82492

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField w970999
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def w201609 {σ : Type} (P : MvPolynomial σ Ω) (A : Set Ω) : Prop := ∀ α, P.coeff α ∈ A
def w142557 (G : Finset (MvPolynomial ι Ω)) : Set Ω := {a | ∃ g ∈ G, ∃ α, a = g.coeff α}
def w230632 (G : Finset (MvPolynomial ι Ω)) (J : Set (MvPolynomial ι Ω)) : Prop := ∀ A : Subring Ω, w142557 G ⊆ A →
  ∀ P ∈ J, w201609 P A → ∃ a : MvPolynomial ι Ω → MvPolynomial ι Ω, (∀ g, w201609 (a g) A) ∧ P = ∑ g ∈ G, a g * g
def w468920 (τ : Ω ≃ₐ[k] Ω) (E : IntermediateField k Ω) : Prop := ∀ a, τ a ∈ E ↔ a ∈ E
def w098372 (k : Type) [Field k] [Algebra k Ω] (x : ι → Ω) (V O : ValuationSubring Ω) : Prop :=
  ∀ a, IsIntegral (w510753 k x) a → V.valuation a < 1 → O.valuation a < 1
def w043453 (E : IntermediateField k Ω) (O V : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) : Prop :=
  (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ j, x j ∈ V) ∧ ∃ w : Fin m → MvPolynomial ι k, w744024 V E fun a => aeval x (w a)
def w925012 (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) (h : MvPolynomial ι k) : Prop :=
  ∃ V, w043453 E O V x m ∧ V.valuation (aeval x h) = 1
def w293591 (E : IntermediateField k Ω) (a : Ω) : Prop := ∃ r : ℕ, a ^ ringExpChar k ^ r ∈ E
def w884758 (E : IntermediateField k Ω) : IntermediateField k Ω := (algebraicClosure E Ω).restrictScalars k
theorem w247931 {E : IntermediateField k Ω} {a : Ω} : a ∈ w884758 E ↔ IsAlgebraic E a := by
  unfold w884758; rw [mem_restrictScalars]; exact mem_algebraicClosure_iff

structure w119941 (R : Type) [CommRing R] where
  φ : R →+* R
  I : Ideal R
  ε : ℕ → Ideal R → ℕ
  dim : Ideal R → ℕ
  B : ℕ
  N : ℕ
  maps : I ≤ I.comap φ
  zero : ∀ D : Ideal R, D.IsPrime → I ≤ D → ε 0 D = 1
  add : ∀ (a b : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε (a + b) D = ε a D * ε b ((Ideal.comap φ)^[a] D)
  pos : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → 0 < ε a D
  le : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε a D ≤ B ^ a
  mono : ∀ (a : ℕ) (D D' : Ideal R), D.IsPrime → D'.IsPrime → I ≤ D → D ≤ D' → ε a D ≤ ε a D'
  w955998 : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D →
    ∃ ρ ∉ D, ∀ D' : Ideal R, D'.IsPrime → D ≤ D' → ρ ∉ D' → ε a D' = ε a D
  dim_le : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim D ≤ N
  w422055 : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim (D.comap φ) = dim D
  w487861 : ∀ D D' : Ideal R, D.IsPrime → D'.IsPrime → I ≤ D → D < D' → dim D' < dim D

namespace w593071
variable (S : w593071 k)
def w851393 (Ω : Type) [Field Ω] [Algebra k Ω] : Prop := ∀ x : S.ι → Ω, S.v893965 x → Algebra.IsAlgebraic (S.w397363 x) Ω
def v807956 (l : ℕ) (D : Ideal S.R) : ℕ := sInf {e | S.Loc l D e}
def w719490 : Set (Ideal S.R) := S.push '' {c | S.v445937 c ∧ S.w103285 c}
def v453603 (y : ℤ → S.ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) := Subgroup.closure {σ | S.v307400 y fun b => σ ∘ y b}
def w760293 (y : ℤ → S.ι → Ω) : IntermediateField k Ω := fixedField (S.v453603 y)
def w385834 (y : ℤ → S.ι → Ω) : IntermediateField k Ω := w884758 (S.w760293 y)
structure w328365 (y : ℤ → S.ι → Ω) (G : Finset (MvPolynomial S.ι Ω)) : Prop where
  mem : w142557 G ⊆ S.w760293 y
  zero : ∀ g ∈ G, eval (y 0) g = 0
  fix : ∀ τ : Ω ≃ₐ[k] Ω, ∀ g ∈ G, (∀ σ ∈ S.v453603 y, eval (σ ∘ y 0) (MvPolynomial.map (τ : Ω →+* Ω) g) = 0) →
    ∀ α, τ (g.coeff α) = g.coeff α
  div : w230632 G {P | w201609 P (S.w760293 y) ∧ eval (y 0) P = 0}
def w181940 (y : ℤ → S.ι → Ω) (D : Ideal S.R) : Prop := ∃ O : ValuationSubring Ω, w082618 O (y 0) D ∧ ∀ a ∈ S.w385834 y, a ∈ O
def w280006 (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : S.ι → Ω) : Set (S.ι → Ω) :=
  {x' | w001567 E x' = w001567 E x ∧ ∃ l, x' ∈ S.w305471 O l x}
end w593071

end
end w955610
