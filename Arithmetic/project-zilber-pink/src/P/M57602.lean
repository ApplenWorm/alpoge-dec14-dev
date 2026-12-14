import Mathlib

noncomputable section
namespace w581521
open Matrix Complex

structure w148367 (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : w148367 n)

def ad (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def w825663 (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def w715738 : Set (Fin n → ℝ) :=
  {J | ad L ℝ J ^ 3 = - ad L ℝ J ∧ (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def v202846 : Set (Fin n → ℝ) := connectedComponentIn (w715738 L) J₀

def w293545 : ℕ := (ad L ℝ J₀).rank / 2

abbrev w196953 := Fin n → Fin (w293545 L J₀) → ℂ

def w012146 (J : Fin n → ℝ) (B : w196953 L J₀) : Prop :=
  J ∈ v202846 L J₀ ∧ (ad L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = w293545 L J₀

def v089970 (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def w323984 (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * ad L ℤ x = ad L ℤ (γ.1 *ᵥ x) * γ.1) ∧ v089970 γ '' v202846 L J₀ = v202846 L J₀

def v724242 (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, w323984 L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, w323984 L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure w232148 (k : ℕ) (f : w196953 L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, w012146 L J₀ J B}
  wt : ∀ J B, w012146 L J₀ J B → ∀ g : Matrix (Fin (w293545 L J₀)) (Fin (w293545 L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, w012146 L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, w012146 L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * w825663 L ℂ * Matrix.of B).det‖ ^ k ≤ C

def v556251 (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (w196953 L J₀ → ℂ), (∀ f ∈ T, ∃ k, w232148 L J₀ Γ k f) ∧
    W = {J ∈ v202846 L J₀ | ∀ f ∈ T, ∀ B, w012146 L J₀ J B → f B = 0}

def w989219 (W : Set (Fin n → ℝ)) : Prop :=
  v556251 L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, v556251 L J₀ Γ A → v556251 L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def v043199 (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, w989219 L J₀ Γ (c i) ∧ c i ⊆ W}

def dim (W : Set (Fin n → ℝ)) : ℕ := sSup (v043199 L J₀ Γ W)

def v232593 (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ v202846 L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def w733592 (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    (v232593 L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ v232593 L J₀ U, J = v089970 γ J'}

def w316019 (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, w733592 L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def w061664 (V W : Set (Fin n → ℝ)) : Prop :=
  w989219 L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', w989219 L J₀ Γ W' → W ⊂ W' → W' ⊆ V → w316019 L J₀ Γ W < w316019 L J₀ Γ W'

def w018698 (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, w733592 L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => w989219 L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ W + dim L J₀ Γ S

def w912452 : Prop :=
  ∀ S V, w733592 L J₀ Γ S → w989219 L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, w018698 L J₀ Γ S V Q) ∧ ∀ W, w018698 L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def v006856 : Prop :=
  (∀ J ∈ v202846 L J₀, w989219 L J₀ Γ {J' | ∃ γ ∈ Γ, J' = v089970 γ J}) ∧
  (∀ S, w733592 L J₀ Γ S → w989219 L J₀ Γ S) ∧
  IsGreatest (v043199 L J₀ Γ (v202846 L J₀)) (w293545 L J₀) ∧
  ∀ W, w989219 L J₀ Γ W → ∃ S, IsLeast {S | w733592 L J₀ Γ S ∧ W ⊆ S} S

def w789668 : Prop :=
  ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ w715738 L → v724242 L J₀ Γ →
      v006856 L J₀ Γ ∧ (∀ V, w989219 L J₀ Γ V → {W | w061664 L J₀ Γ V W}.Finite) ∧ w912452 L J₀ Γ

end w581521
