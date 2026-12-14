import Mathlib
import P.M04243

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (w060384 : Set A → Prop)

def v556251 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def w989219 (W : Set A) : Prop :=
  v556251 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, v556251 X 𝓕 Y → v556251 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def v043199 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, w989219 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (v043199 X 𝓕 W)
def w316019 (W : Set A) : ℤ := (sInf {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def w061664 (V W : Set A) : Prop := w989219 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', w989219 X 𝓕 W' → W ⊂ W' → W' ⊆ V → w316019 X 𝓕 w060384 W < w316019 X 𝓕 w060384 W'
def w018698 (S V W : Set A) : Prop :=
  ∃ T, w060384 T ∧ T ⊆ S ∧ Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def w485932 : Prop := ∀ V, w989219 X 𝓕 V → {W | w061664 X 𝓕 w060384 V W}.Finite
def w912452 : Prop :=
  ∀ S V, w060384 S → w989219 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, w018698 X 𝓕 w060384 S V Q) ∧ ∀ W, w018698 X 𝓕 w060384 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def v954721 (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def w924622 (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, w989219 X 𝓕 (v954721 R {p})) ∧ (∀ W, v556251 X 𝓕 W → v954721 R W = W) ∧
    (∀ S, w060384 S → w989219 X 𝓕 S) ∧ IsGreatest (v043199 X 𝓕 X) N ∧
    ∀ W, w989219 X 𝓕 W → ∃ S, IsLeast {S | w060384 S ∧ W ⊆ S} S) ∧
  w485932 X 𝓕 w060384 ∧ w912452 X 𝓕 w060384
end

def w221971 (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)
variable {g n r : ℕ}

abbrev w167165 (g n : ℕ) := w300491 g × (Fin g → ℂ) × (Fin n → ℂ)
def v003294 (g n : ℕ) : Set (w167165 g n) := {p | p.1 ∈ w499241 g ∧ ∀ j, p.2.2 j ≠ 0}
def w443008 (τ : w300491 g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : w300491 g) (-τ) *ᵥ fun i => (v i : ℂ)
def w275704 (γ : v460876 g ℤ) (τ : w300491 g) (z : Fin g → ℂ) : Fin g → ℂ := ((den γ τ)⁻¹)ᵀ *ᵥ z
def w842419 (Γ : Subgroup (w467740 g)) (p q : w167165 g n) : Prop :=
  ∃ γ ∈ Γ, ∃ l : Fin g ⊕ Fin g → ℤ,
    q = (v089970 γ.1 p.1, w275704 γ.1 p.1 (p.2.1 + w443008 p.1 fun i => (l i : ℝ)), p.2.2)

structure w155963 (Γ : Subgroup (w467740 g)) (k m : ℕ) (f : w300491 g → (Fin g → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
    {p | Matrix.of p.1 ∈ w499241 g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ w499241 g, ∀ z, f (v089970 γ.1 τ) (w275704 γ.1 τ z) = (den γ.1 τ).det ^ k *
    w221971 (m * (z ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ z)) * f τ z
  w282760 : ∀ τ ∈ w499241 g, ∀ z, ∀ a b : Fin g → ℤ,
    f τ (z + τ *ᵥ (fun i => (a i : ℂ)) + fun i => (b i : ℂ)) =
      w221971 (-(m * ((fun i => (a i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a i : ℂ)) + (2 : ℂ) • z)))) * f τ z
  bdd : ∀ (γ : w467740 g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ w499241 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ z : Fin g → ℂ,
      ‖f (v089970 γ.1 τ) z‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m *
        ((fun i => (z i).im) ⬝ᵥ ((v089970 γ.1 τ).map im)⁻¹ *ᵥ fun i => (z i).im))

def w702185 (Γ : Subgroup (w467740 g)) (n : ℕ) : Set (w167165 g n → ℂ) :=
  {F | ∃ (k m : ℕ) (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → w300491 g → (Fin g → ℂ) → ℂ),
    (∀ α ∈ s, w155963 Γ k m (f α)) ∧ F = fun p => ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j}

def w534672 (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def w010729 (Γ : Subgroup (w467740 g)) (S : Set (w167165 g n)) : Prop :=
  ∃ (𝔥 : LieSubalgebra ℚ (v460876 g ℚ)) (B : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) (v₀ : Fin g ⊕ Fin g → ℚ)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (v232593 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
      S = v954721 (w842419 Γ) {p | p.1 ∈ v232593 𝔥 ∧
        (∃ v ∈ w534672 ℝ (B : Set (Fin g ⊕ Fin g → ℚ)), p.2.1 = w443008 p.1 fun i => (v₀ i : ℝ) + v i) ∧
        ∃ w ∈ w534672 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => w221971 ((w₀ j : ℂ) + w j)}

def w191911 : Prop :=
  ∀ (g n : ℕ) (Γ : Subgroup (w467740 g)), v567216 Γ →
    w924622 (v003294 g n) (w702185 Γ n) (w010729 Γ) (w842419 Γ) (g * (g + 1) / 2 + g + n)

def w982834 (g r : ℕ) : Set (w300491 (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ w499241 g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def w419489 (γ : w467740 (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def v394629 (g : ℕ) (S : w300491 r) : w300491 (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

structure w266102 (Γ : Subgroup (w467740 (g + r))) (k : ℕ) (μ : Matrix (Fin r) (Fin r) ℚ)
    (f : w300491 (g + r) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T))
    {T | Matrix.of T ∈ w982834 g r}
  inv : ∀ γ ∈ Γ, ∀ T ∈ w982834 g r, f (v089970 γ.1 T) = (den γ.1 T).det ^ k * f T
  index : ∀ T ∈ w982834 g r, ∀ S : w300491 r, S.IsSymm →
    f (T + v394629 g S) = w221971 (μ.map (Rat.cast : ℚ → ℂ) * S).trace * f T
  bdd : ∀ γ : w467740 (g + r), w419489 γ → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ T ∈ w982834 g r,
    (T.map im - c • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
      ‖f (v089970 γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k

def w575016 (Γ : Subgroup (w467740 (g + r))) : Set (w300491 (g + r) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Matrix (Fin r) (Fin r) ℚ)) (f : Matrix (Fin r) (Fin r) ℚ → w300491 (g + r) → ℂ),
    (∀ μ ∈ s, w266102 Γ k μ (f μ)) ∧ F = ∑ μ ∈ s, f μ}

def w576305 (T : w300491 (g + r)) (J : v460876 (g + r) ℂ) : Prop :=
  J * fromRows T (1 : w300491 (g + r)) = I • fromRows T (1 : w300491 (g + r)) ∧
  (∀ i : Fin g, J *ᵥ star (fun a => fromRows T (1 : w300491 (g + r)) a (Fin.castAdd r i)) =
    -I • star (fun a => fromRows T (1 : w300491 (g + r)) a (Fin.castAdd r i))) ∧
  ∀ j, J *ᵥ low ℂ g j = -I • low ℂ g j

def w224530 (𝔥 : LieSubalgebra ℚ (v460876 (g + r) ℚ)) : Set (w300491 (g + r)) :=
  {T ∈ w982834 g r | ∃ J ∈ Submodule.span ℂ ((fun A : v460876 (g + r) ℚ => A.map (Rat.cast : ℚ → ℂ)) ''
    (𝔥 : Set (v460876 (g + r) ℚ))), w576305 T J}

def w166590 (Γ : Subgroup (w467740 (g + r))) (T T' : w300491 (g + r)) : Prop := ∃ γ ∈ Γ, T' = v089970 γ.1 T
def w699632 (Γ : Subgroup (w467740 (g + r))) (S : Set (w300491 (g + r))) : Prop :=
  ∃ 𝔥, (w224530 𝔥).Nonempty ∧ S = v954721 (w166590 Γ) (w224530 𝔥)
def w071406 (Γ : Subgroup (w467740 (g + r))) : Prop :=
  (∀ γ ∈ Γ, w419489 γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ : w467740 (g + r), w419489 γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def w631412 : Prop :=
  ∀ (g r : ℕ) (Γ : Subgroup (w467740 (g + r))), w071406 Γ →
    w924622 (w982834 g r) (w575016 Γ) (w699632 Γ) (w166590 Γ) ((g + r) * (g + r + 1) / 2)

end w228282
