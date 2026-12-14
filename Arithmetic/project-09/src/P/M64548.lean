import P.M04243

noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev w613553 (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (v460876 g ℚ)
abbrev w529675 (g M : ℕ) := w613553 g → Fin M
abbrev w662671 (g : ℕ) (R : Type) := Matrix (w613553 g × w613553 g) (w613553 g × w613553 g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def w456816 (τ : w300491 g) (y : w613553 g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def w814753 (M : ℕ) (τ : w300491 g) (c : w529675 g M) : ℂ := w456816 τ fun i => ((c i : ℕ) : ℚ) / M
def w056401 (K : Set ℂ) (M : ℕ) : Set (w300491 g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (w529675 g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (w814753 M τ) P}
def w500648 (M : ℕ) : Set (w300491 g → ℂ) := w056401 Set.univ M
def w478944 {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def w006465 (g M : ℕ) : Subgroup (w467740 g) :=
  Subgroup.closure {γ | ∀ τ ∈ w499241 g, w478944 (w814753 M τ) (w814753 M (v089970 γ.1 τ))}
def w059429 (Γ : Subgroup (w467740 g)) (X : Set (w300491 g)) : Set (w300491 g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = v089970 γ.1 τ'}
def w143928 (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def v455516 (M : ℕ) (c₀ : w529675 g M) (τ : w300491 g) (c : w529675 g M) : ℂ := w814753 M τ c / w814753 M τ c₀
def w047238 (F : Subfield ℂ) (M d : ℕ) (τ : w300491 g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, v455516 M c₀ τ c ∈ L
def w913766 (α : v460876 g ℚ) (τ : w300491 g) : w300491 g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def v354052 (c : ℝ) (τ : w300491 g) : Prop :=
  τ ∈ w499241 g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def w040329 (τ : w300491 g) : v460876 g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : v460876 g ℚ) : v460876 g ℝ := A.map (Rat.cast : ℚ → ℝ)
def v886128 (A : v460876 g ℤ) : v460876 g ℚ := A.map (Int.cast : ℤ → ℚ)
def w238469 {R : Type} [CommRing R] (A : v460876 g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def w522554 (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, w238469 A
abbrev w398963 (𝔩 : Lie g) : Submodule ℝ (v460876 g ℝ) := w600514 (𝔩 : Set (v460876 g ℚ))
def w496948 (𝔩 : Lie g) (τ : w300491 g) : Prop :=
  τ ∈ w499241 g ∧ w522554 𝔩 ∧ ∀ A ∈ 𝔩, w040329 τ * toR A - toR A * w040329 τ ∈ w398963 𝔩
def v034485 (τ : w300491 g) : Submodule ℝ (v460876 g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (w040329 τ) + LinearMap.mulRight ℝ (w040329 τ))
def v460018 (𝔩 : Lie g) (τ₀ : w300491 g) : Set (w300491 g) := {τ ∈ w499241 g | w040329 τ - w040329 τ₀ ∈ w398963 𝔩}
def w457948 (𝔩 : Lie g) (τ : w300491 g) : ℕ := Module.finrank ℝ ↥(w398963 𝔩 ⊓ v034485 τ) / 2
def v970510 (𝔩 : Lie g) (τ : w300491 g) : Prop := w496948 𝔩 τ ∧ ∀ w431854 : Lie g, w398963 𝔩 ⊓ v034485 τ ≤ w398963 w431854 → 𝔩 ≤ w431854
def w668408 (𝔥 : Lie g) (τ : w300491 g) : Prop := τ ∈ w499241 g ∧ w522554 𝔥 ∧ w040329 τ ∈ w398963 𝔥
def v804134 (τ : w300491 g) : Lie g := sInf {𝔥 | w040329 τ ∈ w398963 𝔥}
def sd (τ : w300491 g) : ℕ := w457948 (v804134 τ) τ
def v699124 (U : Set (v460876 g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : v460876 g ℤ, ∃ B : v460876 g ℤ, v886128 B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • v886128 A - v886128 B) * Y).trace = 0
def w296332 (τ : w300491 g) : Prop := τ ∈ w499241 g ∧ ∃ t : v460876 g ℚ, w238469 t ∧
  ∀ A : v460876 g ℚ, w238469 A → A * t = t * A → w040329 τ * toR A = toR A * w040329 τ

def w217070 (N : ℕ) (A B : v460876 g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure w180751 (σ : ℂ ≃+* ℂ) (τ τ' : w300491 g) (u : ℕ → v460876 g ℤ) : Prop where
  src : τ ∈ w499241 g
  tgt : τ' ∈ w499241 g
  w555095 : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    w217070 N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : w613553 g → ℤ,
    σ (w456816 τ fun i => (y i : ℚ) / N) = κ * w456816 τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def w502244 (u₁ w188269 : ℕ → v460876 g ℤ) (α β : v460876 g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : v460876 g ℤ), 0 < D ∧ v886128 A = (D : ℚ) • α ∧ v886128 B = (D : ℚ) • β ∧
    ∀ N, 0 < N → w217070 N (w188269 N * A) (B * u₁ N)
def v743419 (u : ℕ → v460876 g ℤ) (U U' : Set (v460876 g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : v460876 g ℤ, v886128 A ∈ U → ∃ B : v460876 g ℤ, v886128 B ∈ U' ∧ w217070 N (u N * A) (B * u N)

def w750543 {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def w890648 {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def w536605 {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def w676963 (τ : ℂ → w300491 g) : Prop :=
  w750543 (w536605 τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ w499241 g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def v987712 {R : Type} [CommRing R] (v : w662671 g R) (Y : v460876 g R) : v460876 g R :=
  Matrix.of fun i j => ∑ q : w613553 g × w613553 g, v (i, j) q * Y q.1 q.2
def w805591 (τ : w300491 g) : Matrix (Fin g) (w613553 g) ℂ := fromCols (1 : w300491 g) (-τ)
def w073643 (τ : w300491 g) : Matrix (w613553 g) (Fin g) ℂ := fromRows τ (1 : w300491 g)
def w746031 (v : w662671 g ℂ) (τ : w300491 g) : Prop := ∀ Y : v460876 g ℂ,
  (w805591 τ * Y * w073643 τ = 0 → w805591 τ * v987712 v Y * w073643 τ = 0) ∧
  (w805591 τ * Y = 0 ∧ Y * w073643 τ = 0 → w805591 τ * v987712 v Y = 0 ∧ v987712 v Y * w073643 τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (w529675 g M))) : Prop where
  w499379 : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => w814753 M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ w499241 g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : w467740 g, ∃ (π : w529675 g M ≃ w529675 g M) (ζ : w529675 g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ w499241 g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, w814753 M (v089970 γ.1 τ) (π i) = s * ζ i * w814753 M τ i
  w344779 : ∀ τ ∈ w499241 g, ∃ T ∈ 𝒯, ∏ i ∈ T, w814753 M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, v354052 c τ → (∃ i, δ ≤ ‖w814753 M τ i‖) ∧ (∀ i, ‖w814753 M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, w814753 M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : w529675 g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (w529675 g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ w499241 g, eval (w814753 M τ) P = 0) → eval x P = 0) → ∃ τ ∈ w499241 g, w478944 (w814753 M τ) x
  sep : ∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, w478944 (w814753 M τ) (w814753 M τ') → ∃ γ ∈ w006465 g M, τ' = v089970 γ.1 τ
  w602365 : ∀ γ ∈ w006465 g M, w217070 (2 * M) γ.1 1 ∨ w217070 (2 * M) γ.1 (-1)
  w729444 : ∀ τ ∈ w499241 g, ∀ (Δ : w300491 g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => w814753 M (τ + t • Δ) i) 0 = s * w814753 M τ i) → Δ = 0
def w006228 : Prop := ∀ g (c : ℝ), 0 < c → w143928 fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def w883958 : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)
def w666576 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def w468798 : Prop := ∀ g, w143928 fun M => ∀ (τ : ℂ → w300491 g) (c₀ : w529675 g M), w676963 τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, w814753 M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, w496948 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ v460018 𝔩 (τ 0)) ∧
    ∀ a b, w890648 a (w536605 τ) → w890648 b (fun t => v455516 M c₀ (τ t)) → w457948 𝔩 (τ 0) + 1 ≤ a + b
def v286093 : Prop := ∀ g, w143928 fun M => ∀ W : Set (w300491 g), w989219 (w500648 M) W →
  ∃ (B : Set (w300491 g)) (h : w300491 g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ w500648 M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ w059429 (w006465 g M) B) ∧
    (∀ M', ∀ f ∈ w500648 M', ∀ f' ∈ w500648 M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, v970510 𝔩 τ ∧ B ⊆ v460018 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → w467740 g),
      (∀ i, γ i ∈ w006465 g M ∧ ∀ τ ∈ B, v089970 (γ i).1 τ ∈ B) ∧ ∀ Y : v460876 g ℚ, w238469 Y →
        A * Y - Y * A = ∑ i, c i • (v886128 (γ i).1 * Y * v886128 (γ i)⁻¹.1 - Y)
def w859593 : Prop := ∀ g, w143928 fun M => ∀ (V : Set (w300491 g)) (c ε : ℝ), v556251 (w500648 M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (w300491 g)) (v : w300491 g → w662671 g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ v354052 c p ∧ w746031 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → w300491 g) (w : ℂ → w662671 g ℂ),
      w676963 τ ∧ w750543 (w536605 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ w890648 1 (w536605 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ w746031 (w t) (τ t)
def w881073 (F : Subfield ℂ) (M : ℕ) (V : Set (w300491 g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, w047238 F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), w668408 𝔥 τ ∧ w457948 𝔥 τ = sd τ ∧ v699124 (𝔥 : Set (v460876 g ℚ)) N ∧ N ≤ c * d ^ κ
def w650551 : Prop := ∀ g, w143928 fun M => w881073 ⊥ M (w499241 g)

def w496287 : Prop := ∀ g, w143928 fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ w499241 g, ∃ τ' u, w180751 σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def w353010 : Prop := ∀ g σ (τ τ' τ'' : w300491 g) u u'' (α : v460876 g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  w180751 σ τ τ' u → w180751 σ (w913766 α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, w502244 u u'' α β ∧ τ'' = w913766 β τ'
def w035968 : Prop := ∀ g σ (τ τ' : w300491 g) u, w180751 σ τ τ' u →
  (∃ u', w180751 σ.symm τ' τ u' ∧ ∀ N, 0 < N → w217070 N (u' N * u N) 1) ∧
  ∀ φ : v460876 g ℚ, w040329 τ * toR φ = toR φ * w040329 τ → ∃ φ', w502244 u u φ φ' ∧ w040329 τ' * toR φ' = toR φ' * w040329 τ'
def w347176 : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : w300491 g) u u', w180751 σ τ τ' u → w180751 σ' τ' τ'' u' →
    w180751 (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : w467740 g, ∀ τ ∈ w499241 g, w217070 4 γ.1 1 ∨ w217070 4 γ.1 (-1) → w180751 (RingEquiv.refl ℂ) τ (v089970 γ.1 τ) fun _ => γ.1
def w655437 : Prop := ∀ g, w143928 fun M => ∀ (𝔩 : Lie g) τ, w496948 𝔩 τ →
  w989219 (w500648 M) (w059429 (w006465 g M) (v460018 𝔩 τ)) ∧ dim (w500648 M) (w059429 (w006465 g M) (v460018 𝔩 τ)) = w457948 𝔩 τ
def w573373 : Prop := ∀ g σ (τ τ' : w300491 g) u, w180751 σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, v970510 𝔩 τ → ∃ w431854 : Lie g, v970510 w431854 τ' ∧ v743419 u 𝔩 w431854 ∧
    Module.finrank ℚ w431854 = Module.finrank ℚ 𝔩 ∧ w457948 w431854 τ' = w457948 𝔩 τ ∧ (𝔩 ≤ v804134 τ → w431854 ≤ v804134 τ') ∧
    ∀ τ₁ ∈ v460018 𝔩 τ, ∃ τ₁' ∈ v460018 w431854 τ', ∃ u₁, w180751 σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : w467740 g,
      w217070 4 γ.1 1 ∧ v089970 γ.1 '' v460018 w431854 τ' = v460018 w431854 τ' ∧ w217070 N (u₁ N) (γ.1 * u N)
def w112019 : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, v354052 c τ → w496948 𝔩 τ →
  v699124 (𝔩 : Set (v460876 g ℚ)) N → ∃ v : w662671 g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : v460876 g ℤ, v886128 (v987712 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • v886128 A - v886128 (v987712 v A)) * Y).trace = 0
def w668875 : Prop := ∀ g, w143928 fun M => v006856 (w500648 M) (w006465 g M) ∧ w485932 (w500648 M) (w006465 g M)

end w810138
