module
public import P.M68380

@[expose] public section

noncomputable section
namespace w439130.w056610.w142954
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828

def w198646 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    w198150 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

structure v686540 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (g₁ m k : ℕ) {t N : ℕ} (u : Fin t → P.K)
    (f : Fin N → P.K) : Prop where
  card : P.n + P.M + 2 * t + t ^ P.n + 2 ≤ g₁
  coord : ∀ b, w854558 g₁ (P.x ∘ T) (P.x b) ∧ w854558 g₁ (P.x ∘ T) (P.x b)⁻¹
  ratio : ∀ i b, w854558 g₁ (P.x ∘ T) (P.x i / P.x b)
  unit : ∀ l, w854558 g₁ (P.x ∘ T) (u l) ∧ w854558 g₁ (P.x ∘ T) (u l)⁻¹
  jac : ∀ I I' : Fin P.n → Fin t, w854558 g₁ (P.x ∘ T) (P.w965591 (u ∘ I)) ∧
    w854558 g₁ (P.x ∘ T) (P.w965591 (u ∘ I))⁻¹ ∧
    w854558 g₁ (P.x ∘ T) (P.w965591 (u ∘ I') / P.w965591 (u ∘ I))
  form : ∀ j b, w854558 g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
    w854558 g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹
  sec : ∀ i, w854558 g₁ (P.x ∘ T) (f i) ∧ w854558 g₁ (P.x ∘ T) (f i)⁻¹
  quot : ∀ (I : Fin P.n → Fin t) b i,
    w854558 g₁ (P.x ∘ T) (P.x b ^ k * P.w965591 (u ∘ I) ^ m / f i)

end w439130.w056610.w142954
