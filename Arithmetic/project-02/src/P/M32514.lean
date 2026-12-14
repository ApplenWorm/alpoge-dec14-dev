module
public import P.M29544
public import P.M11172

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655 w439130.w408040

def w192698.w431533 (S : w192698) {ι : Type} (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ (f : MvPolynomial (Fin (S.r + 1)) S.k) (e : ℕ), f.IsHomogeneous e →
    ((∀ P : S.G.v294081 S.E, aeval P.1.rep f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ₁))

def w259350 : Prop :=
  ∀ (S : w192698), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.v079265 o ζ → ∀ (ι : Type) (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k),
    v178736 ρ₁ → S.w431533 ρ₁ → ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b,
      v732650 ρ₁ x y → x b = 1 → y b = 0 → ∀ c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k,
      (∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0) →
        ∑ l, aeval x (c l) * y l = 0

variable (G : ℕ → ℕ)

def w716762 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ), IntermediateField.adjoin ℚ {θ} = ⊤ →
    w536890 g (fun _ : Unit => θ) → r ≤ g → ∃ N : ℕ, N ≠ 0 ∧ ∀ p : MvPolynomial (Fin (r + 1)) k,
      p.totalDegree ≤ g → w913095 p ≤ g → v686540 (G g) θ (C (N : k) * p)

def w582226 : Prop :=
  ∀ (S : w192698), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.v079265 o ζ → ∀ (g m n : ℕ) (θ : S.k)
    (ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
    IntermediateField.adjoin ℚ {θ} = ⊤ → w536890 g (fun _ : Unit => θ) → m + n + S.r ≤ g → v178736 ρ₁ →
    S.w431533 ρ₁ → (∀ i, v686540 g θ (ρ₁ i)) → (∀ j l, ∃ q, v992012 g q ∧
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = law j l) →
    (∀ (P Q : S.G.v294081 S.E) x y, P.v753664 x → Q.v753664 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).v753664 fun l => aeval (Sum.elim x y) (law j l)) →
    ∃ (ω₁ : w473788 ρ₁) (G₁ : ω₁.w606158) (e : S.G.v294081 S.E ≃+ G₁.v294081 S.E), ω₁.v862333 ∧ ω₁.v556251 ∧
      (∀ b, ω₁.Λ b = ∅) ∧ w605312 (G g) θ ρ₁ ω₁ ∧ G₁.w984725 g θ ∧ ω₁.v079265 o ζ ∧
      ∀ P x, (e P).v753664 x ↔ P.v753664 x

def w986079 : Prop := w366495 → w623583 → w259350
def w907770 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w716762 G'
def w121596 : Prop := w623583 → w259350 → ∀ G G', v383889 1 G G' → v483322 G → w142503 G →
  w716762 G → w582226 G'

end w387988.w430892
