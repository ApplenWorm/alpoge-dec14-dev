import P.M88588

set_option autoImplicit false
noncomputable section
namespace w056784
open w810138 w228282 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w596062 (M : ℕ) (T : w300491 (g + r)) : w247873 g r M → ℂ :=
  let t : Fin (g + r) → ℂ := Fin.addCases (fun _ => 1) fun _ => (M : ℂ)⁻¹
  co M (Matrix.of fun i j => t i * t j * T i j)
def w890507 (M δ D : ℕ) (H : ℝ) (V : Set (w300491 (g + r))) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (w247873 g r M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    V = {T ∈ w982834 g r | ∀ P ∈ 𝒢, aeval (w596062 M T) P = 0}
def w943908 (M w : ℕ) (ω : ℝ) (W : Set (w300491 (g + r))) : Prop := ∀ c : Fin (w + 2) → w247873 g r M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ T ∈ W, eval (w596062 M T ∘ c) P = 0
def w571007 (Γ : Subgroup (w467740 (g + r))) (ω : ℝ) (S : Set (w300491 (g + r))) : Prop :=
  ∃ (γ : w467740 (g + r)) (𝔥 : Lie (g + r)), w419489 γ ∧ S = v954721 (w166590 Γ) (v089970 γ.1 '' w224530 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : v460876 (g + r) ℤ, B = v886128 Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}
def w133511 (Γ : Subgroup (w467740 (g + r))) (M : ℕ) (ω : ℝ) (V : Set (w300491 (g + r))) : Prop :=
  {W | w061664 (w982834 g r) (w575016 Γ) (w699632 Γ) V W}.Finite ∧
    ({W | w061664 (w982834 g r) (w575016 Γ) (w699632 Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, w061664 (w982834 g r) (w575016 Γ) (w699632 Γ) V W → w943908 M (dim (w982834 g r) (w575016 Γ) W) ω W ∧
      ∃ S, IsLeast {S | w699632 Γ S ∧ W ⊆ S} S ∧ w571007 Γ ω S
def w499190 (g : ℕ) : ℕ := (ack 5 (g + 66000)).factorial
def w986759 (g r M δ : ℕ) : ℕ := ack 5 (M + δ + 1500 * (g + r + 2) ^ 2)

def w217556 : Prop := ∀ g r M, 0 < M → w499190 g ∣ M → ∀ Γ : Subgroup (w467740 (g + r)), (∀ γ ∈ Γ, w419489 γ) →
  (∀ γ : w467740 (g + r), w419489 γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, v556251 (w982834 g r) (w575016 Γ) V →
    (∃ 𝒢 : Set (MvPolynomial (w247873 g r M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      V = {T ∈ w982834 g r | ∀ P ∈ 𝒢, eval (w596062 M T) P = 0}) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → w890507 M δ D H V → w133511 Γ M ((D + H + 2) ^ w986759 g r M δ) V

variable {n : ℕ}
def w242912 (p : w167165 g n) (t : ℂ) : w300491 (g + (n + 1)) :=
  let z : Matrix (Fin g) (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (p.2.1 i) 0
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 z z.transpose
    (Matrix.diagonal (Fin.cons t fun j => Complex.log (p.2.2 j) / (Real.pi * Complex.I))))
def w775451 (M δ D : ℕ) (H : ℝ) (V : Set (w167165 g n)) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (w247873 g (n + 1) M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    ∀ p ∈ v003294 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, aeval (co M (w242912 p t)) P = 0
def w142894 (M w : ℕ) (ω : ℝ) (W : Set (w167165 g n)) : Prop := ∀ c : Fin (w + 3) → w247873 g (n + 1) M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 3)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧
    ∀ p ∈ W, ∀ t, eval (co M (w242912 p t) ∘ c) P = 0
def w048724 (Γ : Subgroup (w467740 g)) (M : ℕ) (ω : ℝ) (S : Set (w167165 g n)) : Prop :=
  ∃ (𝔥 : Lie (g + (n + 1))) (N : ℕ), (N : ℝ) ≤ ω ∧ w117227 𝔥 N ∧
    S = v954721 (w842419 Γ) {p ∈ v003294 g n | ∃ T ∈ w224530 𝔥, w478944 (co M T) (co M (w242912 p 0))}
def w750689 (Γ : Subgroup (w467740 g)) (M : ℕ) (ω : ℝ) (V : Set (w167165 g n)) : Prop :=
  {W | w061664 (v003294 g n) (w702185 Γ n) (w010729 Γ) V W}.Finite ∧
    ({W | w061664 (v003294 g n) (w702185 Γ n) (w010729 Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, w061664 (v003294 g n) (w702185 Γ n) (w010729 Γ) V W → w142894 M (dim (v003294 g n) (w702185 Γ n) W) ω W ∧
      ∃ S, IsLeast {S | w010729 Γ S ∧ W ⊆ S} S ∧ w048724 Γ M ω S

def w366806 : Prop := ∀ g n M, 0 < M → w499190 g ∣ M → ∀ Γ : Subgroup (w467740 g),
  (∀ γ : w467740 g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, v556251 (v003294 g n) (w702185 Γ n) V →
    (∃ 𝒢 : Set (MvPolynomial (w247873 g (n + 1) M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ v003294 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (w242912 p t)) P = 0) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → w775451 M δ D H V → w750689 Γ M ((D + H + 2) ^ w986759 g (n + 1) M (δ + n + 1)) V
end w056784
