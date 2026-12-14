import P.M06732
import P.M00909
import P.M21610

set_option autoImplicit false
noncomputable section
namespace v805736.w305071
open Matrix Complex w810138
open v805736.w693728 (w747341 v439092 v481252 w290682 w787870 v501848 w924622)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}

abbrev w599178 (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
structure w704127 (Q : w599178 m ℤ) (g : ℕ) where
  c : Fin m → v460876 g ℚ
  sp : ∀ i, w238469 (c i)
  cl : ∀ i j, c i * c j + c j * c i = (-2 * Q i j : ℚ) • 1
  pos : 0 < g
  sig : v501848 Q
section
variable (R : Type) [Field R] (K : w704127 Q g)
def v385319 (Q : w599178 m ℤ) : w599178 m R := Q.map (Int.cast : ℤ → R)
def w234605 {R : Type} [Field R] (Q : w599178 m ℤ) (A : w599178 m R) : Prop := Aᵀ * v385319 R Q + v385319 R Q * A = 0
def w704127.w321856 : (Fin m → R) →ₗ[R] v460876 g R := Fintype.linearCombination R fun i => (K.c i).map (Rat.cast : ℚ → R)
def w704127.w687699 (A : w599178 m R) : v460876 g R := (-4 : R)⁻¹ • ∑ j, K.w321856 R ((A * (v385319 R Q)⁻¹)ᵀ j) * K.w321856 R (Pi.single j 1)
def w704127.v674267 : Lie g := LieSubalgebra.lieSpan ℚ _ {Y | ∃ A, w234605 Q A ∧ Y = K.w687699 ℚ A}
def w704127.w399938 (z : Fin m → ℂ) : v460876 g ℝ :=
  (-2 / (w747341 Q z (star z)).re) • (K.w321856 ℝ (fun i => (z i).re) * K.w321856 ℝ fun i => (z i).im)
def w704127.lo (z : Fin m → ℂ) : w300491 g := (K.w321856 ℂ z).toBlocks₂₁
def w704127.w076561 (z : Fin m → ℂ) : w300491 g := (K.w321856 ℂ z).toBlocks₁₁ * (K.lo z)⁻¹
def w704127.v010796 : Set (Fin m → ℂ) := {z ∈ v439092 Q | ∃ τ ∈ w499241 g, w040329 τ = K.w399938 z}
def w704127.Lift (x : v460876 g ℚ) (h : w599178 m ℤ) (ε : ℚ) : Prop :=
  ∀ v, x * K.w321856 ℚ v = ε • K.w321856 ℚ (v385319 ℚ h *ᵥ v) * x
def w704127.w380327 (σ : w300491 g → Fin m → ℂ) : Prop := (∀ i, v805736.w750543 (w499241 g) fun τ => σ τ i) ∧
  ∀ z ∈ K.v010796, ∃ t : ℂ, t ≠ 0 ∧ σ (K.w076561 z) = t • z
def w704127.w141433 (σ : w300491 g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : w300491 g) : w300491 g := K.w076561 (v481252 γ.1 (σ τ))
def w704127.w403562 (σ : w300491 g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : w300491 g) : ℂ :=
  (K.lo (v481252 γ.1 (σ τ))).det / (K.lo (σ τ)).det
end

def w655437 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g), Q.IsSymm ∧ Q.det ≠ 0 ∧ (∀ (R : Type) [Field R] [CharZero R],
    Function.Injective (K.w321856 R) ∧ (∀ v, w238469 (K.w321856 R v) ∧ ∀ w,
      K.w321856 R v * K.w321856 R w + K.w321856 R w * K.w321856 R v = (-2 * v ⬝ᵥ v385319 R Q *ᵥ w) • 1 ∧
      (K.w321856 R v * K.w321856 R w).trace = -2 * g * v ⬝ᵥ v385319 R Q *ᵥ w ∧ w234605 Q ((vecMulVec v w - vecMulVec w v) * v385319 R Q) ∧
      K.w321856 R v * K.w321856 R w - K.w321856 R w * K.w321856 R v = (-4 : R) • K.w687699 R ((vecMulVec v w - vecMulVec w v) * v385319 R Q)) ∧
    IsLinearMap R (K.w687699 R) ∧ ∀ A, w234605 Q A → w238469 (K.w687699 R A) ∧
      (∀ v, K.w687699 R A * K.w321856 R v - K.w321856 R v * K.w687699 R A = K.w321856 R (A *ᵥ v)) ∧
      K.w687699 R A ∈ Submodule.span R {Y | ∃ v w, Y = K.w321856 R v * K.w321856 R w - K.w321856 R w * K.w321856 R v} ∧
      ∀ B, w234605 Q B → w234605 Q (A * B - B * A) ∧
        K.w687699 R (A * B - B * A) = K.w687699 R A * K.w687699 R B - K.w687699 R B * K.w687699 R A) ∧
  (∀ Y, Y ∈ K.v674267 ↔ ∃ A, w234605 Q A ∧ Y = K.w687699 ℚ A) ∧ (∀ Y, Y ∈ w398963 K.v674267 ↔ ∃ A, w234605 Q A ∧ Y = K.w687699 ℝ A) ∧
  ∀ (𝔨 : LieSubalgebra ℚ (w599178 m ℚ)) (𝔩 : Lie g), (∀ A, w234605 Q A → (A ∈ 𝔨 ↔ K.w687699 ℚ A ∈ 𝔩)) → ∀ A : w599178 m ℝ, w234605 Q A →
    (A ∈ Submodule.span ℝ ((fun A : w599178 m ℚ => A.map (Rat.cast : ℚ → ℝ)) '' (𝔨 : Set (w599178 m ℚ))) ↔ K.w687699 ℝ A ∈ w398963 𝔩)
def w009565 : Prop := ∀ n (Q : w599178 (n + 2) ℤ), v501848 Q → ∀ z₀ ∈ v439092 Q, ∃ (g : ℕ) (K : w704127 Q g),
  ∃ z₁ ∈ connectedComponentIn (v439092 Q) z₀, ∃ τ ∈ w499241 g, w040329 τ = K.w399938 z₁ ∧ w457948 K.v674267 τ = n
def w453472 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g),
  (∀ z ∈ v439092 Q, K.w399938 z * K.w399938 z = -1 ∧ w238469 (K.w399938 z) ∧ (∀ t : ℂ, t ≠ 0 → t • z ∈ v439092 Q ∧ K.w399938 (t • z) = K.w399938 z) ∧
    ∃ A, w234605 Q A ∧ K.w399938 z = (2 : ℝ) • K.w687699 ℝ A ∧ (∀ B, w787870 Q z B ↔ B = A) ∧
      ∀ v, K.w399938 z * K.w321856 ℝ v * K.w399938 z = -K.w321856 ℝ (v + (2 : ℝ) • A *ᵥ A *ᵥ v)) ∧
  (∀ z ∈ K.v010796, K.w076561 z ∈ w499241 g ∧ w040329 (K.w076561 z) = K.w399938 z ∧ (K.lo z).det ≠ 0 ∧
    2 ^ g * (‖(K.lo z).det‖ * ((K.w076561 z).map im).det) ^ 2 = (-(w747341 Q z (star z)).re) ^ g ∧
    ∀ (δ : w467740 g) (h : GL (Fin m) ℤ), K.Lift (v886128 δ.1) h.1 1 → v481252 h z ∈ K.v010796 ∧ K.w076561 (v481252 h z) = v089970 δ.1 (K.w076561 z) ∧
      (K.lo (v481252 h z)).det = (den δ.1 (K.w076561 z)).det ^ 2 * (K.lo z).det) ∧ ∃ σ, K.w380327 σ
def w659161 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g), ∃ C : ℝ, ∀ z ∈ v439092 Q, w747341 Q z (star z) = -1 →
  1 + ((K.w399938 z)ᵀ * K.w399938 z).trace ≤ C * ‖z‖ ^ 4 ∧ ‖z‖ ^ 2 ≤ C * (1 + ((K.w399938 z)ᵀ * K.w399938 z).trace)
def w140953 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g), K.w076561 '' K.v010796 = v232593 K.v674267 ∧
  ∀ z ∈ K.v010796, connectedComponentIn (v439092 Q) z = K.v010796
def w359147 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g) (h : GL (Fin m) ℤ), h.1ᵀ * Q * h.1 = Q →
  ∃ (x : v460876 g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧ K.Lift x h.1 ε ∧
    (∀ z, K.w399938 (v481252 h z) = toR x * K.w399938 z * (toR x)⁻¹) ∧ ∃ φ : K.v674267 ≃ₗ⁅ℚ⁆ K.v674267, ∀ A, (φ A).1 = x * A.1 * x⁻¹
def w335341 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g), K.v010796.Nonempty → ∃ F : Finset (GL (Fin m) ℤ), ∀ h, w290682 Q K.v010796 h →
  ∃ h' ∈ F, w290682 Q K.v010796 h' ∧ ∃ δ : w467740 g, K.Lift (v886128 δ.1) (h * h'⁻¹).1 1
def w112108 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g) (N : ℕ), 0 < N → ∀ z ∈ K.v010796, ∃ N' : ℕ, 0 < N' ∧ ∀ δ : w467740 g,
  w217070 N' δ.1 1 → v089970 δ.1 (K.w076561 z) ∈ K.w076561 '' K.v010796 → ∃ h : GL (Fin m) ℤ, w290682 Q K.v010796 h ∧
    (∀ i j, (N : ℤ) ∣ (h.1 - 1) i j) ∧ K.Lift (v886128 δ.1) h.1 1
def w837616 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g) G, w693728.v567216 Q K.v010796 G → ∀ z ∈ K.v010796,
  ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ : w467740 g, K.Lift (v886128 δ.1) γ.1.1 1) ∧
    ∀ δ : w467740 g, w217070 N δ.1 1 → v089970 δ.1 (K.w076561 z) ∈ K.w076561 '' K.v010796 → ∃ γ ∈ G₀, K.Lift (v886128 δ.1) γ.1.1 1
def w604155 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g) G σ, w693728.v567216 Q K.v010796 G → K.v010796.Nonempty → K.w380327 σ →
  w194980 K.v674267 (K.w141433 σ G) (K.w403562 σ G) 2
def w868753 : Prop := ∀ m g (Q : w599178 m ℤ) (K : w704127 Q g) (G : Subgroup (GL (Fin m) ℤ)) σ (Λ : Subgroup G) (n : ℕ), (∀ γ ∈ G, w290682 Q K.v010796 γ) → K.w380327 σ →
  w924622 (v232593 K.v674267) (v805736.w382262 K.v674267 (K.w141433 σ G) (K.w403562 σ G) 2 Λ) (v805736.w733592 K.v674267 (K.w141433 σ G) Λ)
    (fun τ τ' => ∃ γ ∈ Λ, τ' = K.w141433 σ G γ τ) n →
  w924622 K.v010796 (w693728.w382262 Q K.v010796 (Λ.map G.subtype)) (w693728.w733592 Q K.v010796 (Λ.map G.subtype)) (w693728.Eqv (Λ.map G.subtype)) n
def w924645 : Prop := ∀ (A B : Type) (X : Set A) (Y : Set B) (φ : A → B) 𝓕 𝓖 (S : Set A → Prop) (T : Set B → Prop)
  (R : A → A → Prop) (R' : B → B → Prop) (n : ℕ), φ '' X = Y →
  (∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) → (∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) →
  (∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') → (∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) →
  w924622 Y 𝓖 T R' n → w924622 X 𝓕 S R n

end v805736.w305071
