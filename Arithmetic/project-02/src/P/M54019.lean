module
public import P.M04861
public import P.M33429

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial

section Defs
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g : ℕ}

def w243684 (w : Derivation E K K → Fin g → K) (D : Derivation E K K) : Prop :=
  ∀ u, ∃ s, (fun a => D (w u a)) = w s

def w405644 (w : Derivation E K K → Fin g → K) (p : Derivation E K K → Prop) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin g → E), ∀ t : Fin g → K,
    (∃ D, p D ∧ w D = t) ↔ t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a))

def w499953 {k : Type} [Field k] [Algebra k E] (F : IntermediateField k E) {n : Type} (ξ : n → K) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q ≠ 0 → ∃ x : n → E, (∀ l, x l ∈ F) ∧ eval x q ≠ 0 ∧
    ∀ q' : MvPolynomial n E, aeval ξ q' = 0 → eval x q' = 0
end Defs

def w210560 : Prop :=
  ∀ G G' : ℕ → ℕ, w439130.V.w618655.v383889 4 G G' → w439130.V.w618655.w855058 G w439130.V.w618655.v074912.v602443 →
    w439130.V.w618655.Field.w955944 → w439130.V.w618655.w811703 G (w439130.V.w618655.w300917 G) →
    w089930 G' (w439130.V.w618655.w300917 G')

def w883088 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
  ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.v294081 K), ω.w402805 o ξ → P.v753664 ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    w405644 (fun (D : Derivation E K K) a => ω.v080867 a o ξ D) (fun _ => True) →
    ∀ p q s : G.v294081 E, P.w440010 E p → P.w440010 E q → P.w440010 E s → P.w440010 E (p - q + s)

def w328444 : Prop := w883088 → ∀ A B, w089930 A B → w245423 A B

def w080126 : Prop := ∀ A B, w245423 A B → w568470

def w126703 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
  ∀ (ω : w473788 ρ) (E K : Type) [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.w402805 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ (s : K) (μ : Fin ω.g → E), (∀ v : Derivation E K K, v s = ∑ a, μ a • ω.v080867 a o ξ v) →
    ∀ v : Derivation E K K, v s = 0

def w626593 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
  ∀ ω : w473788 ρ, ω.v862333 → ω.v556251 →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.w402805 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    let w := fun (D : Derivation E K K) a => ω.v080867 a o ξ D
    w405644 w (w243684 w) ∧ ∃ C : IntermediateField E K,
      (∀ D, w243684 w D ↔ ∀ f ∈ C, D f = 0) ∧ ∀ f, (∀ D, w243684 w D → D f = 0) → f ∈ C

def w196361 : Prop := w126703 → w626593

def w178686 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
  ∀ (ω : w473788 ρ) (_ : ω.w606158), ω.v556251 →
  ∀ (E C K : Type) [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.w402805 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E), (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.v080867 a o ξ v = 0) →
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.w402805 o' y ∧
      ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.v080867 a o' y D') = n • ∑ a, lam i a • ω.v080867 a o ξ D

def w807813 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
  ∀ ω : w473788 ρ, (∀ b, ω.Λ b = ∅) →
  ∀ (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] (o : Fin (r + 1)) (y : Fin (r + 1) → C), ω.w402805 o y →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E),
    let w := fun (D : Derivation E C C) i => ∑ a, lam i a • ω.v080867 a o y D
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, w243684 w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ¬ w499953 F y

def w630122 : Prop := w351061.w610495 → w807813

def w427205 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
  ∀ (ω : w473788 ρ) (_ : ω.w606158), ω.v862333 → ω.v556251 → (∀ b, ω.Λ b = ∅) →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.w402805 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ F : IntermediateField k E, FiniteDimensional k F → w499953 F ξ →
    w405644 (fun (D : Derivation E K K) a => ω.v080867 a o ξ D) fun _ => True

def w711204 : Prop := w626593 → w178686 → w807813 → w427205

def w027323 : Prop := w427205 → w883088 → w808848

end w387988.w430892
