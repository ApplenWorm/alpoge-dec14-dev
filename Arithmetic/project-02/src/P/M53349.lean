module
public import P.M96793

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial IsDedekindDomain w439130.w408040
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def v178736 {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def w728480 (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def w398704 (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure w473788 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → w728480 Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  w049674 : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → w728480 Λ x →
    ∀ a b, x b ≠ 0 → w398704 M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), v732650 ρ x y → w728480 Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → w398704 M (c a b) (Λ b) b x y = w398704 M (c a b') (Λ b') b' x y

namespace w473788
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ)

def w402805 (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def v080867 (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def v862333 : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.w402805 o x →
    ∀ D : Derivation k L L, (∀ a, ω.v080867 a o x D = 0) → ∀ l, D (x l) = 0

def v556251 : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.w402805 o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.v080867 a o x D') - D' (ω.v080867 a o x D) = ω.v080867 a o x (⁅D, D'⁆ : Derivation k L L)

def w733592 {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) : Prop :=
  ∃ (o : Fin (r + 1)) (K : Type) (_ : Field K) (_ : Algebra E K) (ξ : Fin (r + 1) → K), ω.Λ o = ∅ ∧ z o ≠ 0 ∧
    ξ o = 1 ∧ IntermediateField.adjoin E (Set.range ξ) = ⊤ ∧ (∀ i, aeval ξ (map (algebraMap k E) (ρ i)) = 0) ∧
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → eval (fun l => z l / z o) q = 0) ∧
    0 < finrank K (KaehlerDifferential E K) ∧
    finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)

def w166049 {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def v294081 (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ w728480 ω.Λ P.rep}

def v294081.v753664 {ω : w473788 ρ} {L : Type} [Field L] [Algebra k L] (P : ω.v294081 L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def v294081.w662836 {ω : w473788 ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.v294081 L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure w606158 where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.v294081 L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.v294081 L) x y, P.v753664 x → Q.v753664 y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.v294081 L) x y, P.v753664 x → Q.v753664 y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).v753664 fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.v294081 L) x y z o o' w696705, P.v753664 x → Q.v753664 y →
    ((group L).sub P Q).v753664 z → ω.w402805 o x → ω.w402805 o' y → ω.w402805 w696705 z →
      ∀ a (D : Derivation k L L), ω.v080867 a w696705 z D = ω.v080867 a o x D - ω.v080867 a o' y D

def w606158.v294081 {ω : w473788 ρ} (_ : ω.w606158) (L : Type) [Field L] [Algebra k L] : Type := ω.v294081 L

instance {ω : w473788 ρ} (G : ω.w606158) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.v294081 L) :=
  G.group L

end w473788

def v686540 (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, w439130.V.w618655.v992012 g q ∧ w607049.w809924 θ q = p

def w605312 (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : w473788 ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ w439130.V.w618655.v992012 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, v686540 g θ (ρ i)) ∧ ∀ a b l, v686540 g θ (ω.c a b l)

def w089930 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ ω : w473788 ρ, ω.v862333 → ω.v556251 →
    w605312 g θ ρ ω → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → w728480 ω.Λ z → ¬ ω.w733592 (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ A g * ω.w166049 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w245423 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → w605312 g θ ρ ω → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, v178736 σ →
    Fintype.card ι + Fintype.card ι' ≤ g → (∀ i, v686540 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.v294081 E),
      P.v753664 (fun l => algebraMap F E (z l)) → P.w662836 σ →
      (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 σ) ∨
        logHeight z ≤ A g * ω.w166049 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w568470 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) [Finite ι] [Finite ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, v178736 σ → ∃ (A : ℝ) (B : ℕ → ℝ),
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.v294081 E),
      P.v753664 (fun l => algebraMap F E (z l)) → P.w662836 σ →
      (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 σ) ∨
        logHeight z ≤ A * ω.w166049 z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w717716 (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 → ω.v556251 → p ω.Λ →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), v178736 σ →
    ∀ Γ : AddSubgroup (G.v294081 E), Γ.FG →
      ∃ s : Finset (G.v294081 E × AddSubgroup (G.v294081 E)), ∀ P, (P ∈ Γ ∧ P.w662836 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

def w808848 : Prop := w717716 fun Λ => ∀ b, Λ b = ∅

def w741157 : Prop := w717716 fun _ => True

end w387988.w430892
