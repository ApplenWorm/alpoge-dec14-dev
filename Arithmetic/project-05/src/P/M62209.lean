module
public import P.M26525
public import P.M04861

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial

def w473788.w606158.w635951 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} (G : ω.w606158) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.v294081 E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.v294081 L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.v753664 b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, w439130.V.w618655.w854558 g (fun t : T => b t) (b l)) ∧
    ∀ p : G.v294081 E, p ∈ H ↔ δ.w440010 E p

def w473788.w606158.w984725 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} (G : ω.w606158) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, w439130.V.w618655.v992012 g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def w517497 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → w605312 g θ ρ ω → G.w984725 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.v079265 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, v178736 σ → (∀ i, v686540 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.v294081 E),
      P.v753664 (fun l => algebraMap F E (z l)) → P.w662836 σ →
      ∃ (H : AddSubgroup (G.v294081 E)) (Q : G.v294081 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.w635951 (A g) H ∧ Q.v753664 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).w662836 σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.w166049 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w343288 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : w473788 ρ)
    (G : ω.w606158) (g : ℕ) (E : Type) [Field E] [Algebra k E], {H : AddSubgroup (G.v294081 E) | G.w635951 g H}.Finite

end w387988.w430892
