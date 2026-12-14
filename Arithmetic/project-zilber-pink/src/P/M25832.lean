import P.M64548

set_option autoImplicit false
noncomputable section
namespace w299695
open w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w731930 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ w731930 k x

def w042895 {κ : Type} (K : Set ℂ) (δ : ℕ) (P : MvPolynomial κ ℂ) : Prop :=
  (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, P.coeff m ∈ K

def w350593 (K : Set ℂ) (M δ : ℕ) (V : Set (w300491 g)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (w529675 g M) ℂ), (∀ P ∈ 𝒢, w042895 K δ P) ∧
    V = {τ ∈ w499241 g | ∀ P ∈ 𝒢, eval (w814753 M τ) P = 0}

def w239815 (K : Set ℂ) (M w : ℕ) (ω : ℝ) (W : Set (w300491 g)) : Prop :=
  ∀ c : Fin (w + 2) → w529675 g M, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ w042895 K e P ∧
    ∀ τ ∈ W, eval (w814753 M τ ∘ c) P = 0

def v715206 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def w571007 (Γ : Subgroup (w467740 g)) (ω : ℝ) (S : Set (w300491 g)) : Prop :=
  ∃ (γ : w467740 g) (𝔥 : Lie g), S = w059429 Γ (v089970 γ.1 '' v232593 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : v460876 g ℤ, B = v886128 Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}

def w133511 (Γ : Subgroup (w467740 g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (w300491 g)) : Prop :=
  {W | w061664 (w382262 Γ) Γ V W}.Finite ∧ ({W | w061664 (w382262 Γ) Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, w061664 (w382262 Γ) Γ V W → w239815 K M (dim (w382262 Γ) W) ω W ∧
      ∃ S, IsLeast {S | w733592 Γ S ∧ W ⊆ S} S ∧ w571007 Γ ω' S

def v475981 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (w467740 g), (∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ) → ∀ V, v556251 (w382262 Γ) V →
    (∃ δ D K, v715206 D K ∧ w350593 K M δ V) ∧
    ∀ δ D e K, 0 < e → v715206 D K → w350593 K M δ V →
      w133511 Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def v419420 : Prop := ∀ g, w143928 fun M => ∃ C κ, v475981 g M C κ

def w499190 (g : ℕ) : ℕ := (ack 5 (g + 99)).factorial
def w927159 (M : ℕ) : ℕ := ack 5 (M + 999)
def w131897 (g M δ e : ℕ) : ℕ := w731930 (16 * g ^ 4 + 40) (δ + e + w927159 M)

def w374723 : Prop := ∀ g M, 0 < M → w499190 g ∣ M → v475981 g M (w131897 g M) (w927159 M)

theorem w374723.v656763 (h : w374723) : v419420 := fun g =>
  ⟨w499190 g, Nat.factorial_pos _, fun M h₀ h₁ => ⟨_, _, h g M h₀ h₁⟩⟩

end w299695
