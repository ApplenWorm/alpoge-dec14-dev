import P.M51324
import P.M07053
import P.M48400

set_option autoImplicit false
noncomputable section
namespace w581521.w643685
open Matrix Complex MvPolynomial
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w569026 (w417289 w534867)
open w810138 (w300491 v460876 w613553 w499241 w040329 w814753 w805591 toR v886128 w238469 w143928)

def w794137 : Prop := ∀ g, w143928 fun M => ∀ τ ∈ w499241 g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → w810138.w478944 (w814753 M τ) (σ ∘ w814753 M τ) → ∀ i j,
    σ (w814753 (M * N) τ i / w814753 (M * N) τ j) ∈ T
def v441415 {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := W.v441415 X B k a b ∧
  ∀ y ∈ X, ∀ (l : ℂ) (β : ℝ), (∀ i, w134706 β (l * b y i)) → w134706 (B + k * β) (l ^ k * a y)
section
variable {A κ : Type} (X : Set A)
structure w943200 (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  w403806 : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  w715738 : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, w134706 B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
end
def w243048 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → w943200 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, v658437 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    w134706 ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ v441415 X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
def w015360 : Prop := ∀ g, w810138.w143928 fun M => ∃ c : ℕ, ∀ τ ∈ w810138.w499241 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → v413262 B (w810138.w814753 M τ) →
  v413262 ((B + N + 2) ^ c) (w810138.w814753 (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    v413262 ((B + N + 2) ^ c) (Sum.elim (fun i => w810138.w814753 M (w810138.w913766 α τ) i ^ 2)
      fun i => ((w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂).det * w810138.w814753 M τ i ^ 2)
def w433464 : Prop := ∀ g, w810138.w143928 fun M => ∃ c : ℕ, ∀ τ ∈ w810138.w499241 g, ∀ (N : ℕ) (U : Set (w810138.v460876 g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ w810138.w040329 τ * A.map Int.cast = A.map Int.cast * w810138.w040329 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  w810138.w040329 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → v413262 ((N + 2) ^ c) (w810138.w814753 M τ)
def w007594 : Prop := ∀ g, w143928 fun M => ∃ c : ℕ, ∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : w300491 g), 0 ≤ B → w367322 N τ τ' φ →
  w805591 τ' * w871141 φ = Λ * w805591 τ → v413262 B (w814753 M τ) →
    v413262 ((B + N + 2) ^ c) (Sum.elim (fun i => w814753 M τ i ^ 2) fun i => Λ.det * w814753 M τ' i ^ 2)
def w194740 : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : w427199 m ℝ) (U : Set (w427199 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (w810138.w163463 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (w810138.w163463 u)ᵀ * Q = -(Q * w810138.w163463 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, w134706 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
section
variable {g : ℕ} (D : w063846) (τ : w295602 D.n ℝ → w300491 g)
def w809348 (B₀ : w196953 D.L D.y₀) (p b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := v413262 B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (v426578 D)) ℤ // ∀ j, w770535 D y (w283547 (Sᵀ j)) ≤ T} => 𝒥 y * w794211 D B₀ y S ^ p)
  fun S : {S : Matrix (w613553 g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * w040329 (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    w603763 (τ y) S ^ b)
variable (M p b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) (Γ : Subgroup (w473129 D.n)) (B c : ℕ)
def v514832 : Prop := ∀ γ ∈ Γ, ∀ T y, w467740 D T y →
  v413262 ((B + T + 2) ^ c) (Sum.elim (w514042 D τ M b 𝒥 (v089970 γ y)) (D.w825404 (v930430 D γ) y ^ p • w514042 D τ M b 𝒥 y))
def w328365 (l : w427199 D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : w295602 D.n ℝ → Fin m → ℂ,
  Span D (w409063 D (w093127 l)) (w380327 D Γ l (p * k)) φ ∧ ∀ T y, w039537 l y = y → w467740 D T y →
    v413262 ((B + T + k + 2) ^ c) (Sum.elim (fun i => w514042 D τ M b 𝒥 y i ^ k) (φ y))
end
def w457180 : Prop := ∀ p b, w572055 fun c _ D _ l _ τ B => ∀ 𝒥 B₀, w012146 D.L D.y₀ D.y₀ B₀ → w385834 D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, w039537 l y = y → w467740 D T y → ∀ T' ≥ (B + T + 2) ^ c, w809348 D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def w852311 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  w943200 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → w167650 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, w134706 ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def w600750 : Prop := ∀ g, w143928 fun M => ∀ q p b c₁, 0 < b → w801339 g M b → w189009 fun c D B _ t => ∀ r τ 𝒥 Γ k,
  w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → v514832 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, w925012 D B' (t i) l → w328365 D τ M p b 𝒥 Γ (B + B') c₁ l k) → w328365 D τ M p b 𝒥 Γ B c 1 k
def w449764 : Prop := ∀ g, w810138.w143928 fun M => ∀ D₀ n q p b c₁, v699051 D₀ → w524132 D₀ → 0 < b → 0 < p → w801339 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, v699051 D → D.n ≤ n → w748115 D₀ D ι B B → w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → d ≤ B →
    v405171 D 1 τ (fun _ => Γ) D.X d → v514832 D τ M p b 𝒥 Γ B c₁ → w328365 D τ M p b 𝒥 Γ B c 1 k
section
variable (D : w063846) (y₀ : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) (η : ℝ) (Γ : Subgroup (w473129 D.n)) (B T k : ℕ)
def w889322 (β : ℝ) (F : w417289 D) : Prop := (∀ l x, (∀ i, w925012 D B (t i) (l i)) → w783655 D y₀ t η T l x → v413262 β fun i => F i (l i) x) ∧
  ∀ i l, w925012 D B (t i) l → ∃ (m : ℕ) (φ : w295602 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (w409063 D (w093127 l)) (w380327 D Γ l k) φ ∧
    ∀ y, w039537 l y = y → w467740 D T y → F i l y ≠ 0 ∧ (v413262 β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, v413262 β ![F i (w277309 γ * l * w277309 γ⁻¹) (v089970 γ y), D.w825404 (v930430 D γ) y ^ k * F i l y]
end
def w056619 : Prop := ∀ η > 0, w189009 fun c D X y₀ t => ∀ Γ Y B k β F, w816164 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  w889322 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (w380327 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ w534867 D Γ w v ∧ ∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → v y ≠ 0 →
      v413262 ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def w212028 : Prop := ∀ g, w143928 fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : w063846) l l' r r' τ τ' B B₀ 𝒥 w864376 γ φ y, D.n ≤ n → v699051 D →
  |(w825663 D.L ℤ).det| ≤ (B : ℕ) → w012146 D.L D.y₀ D.y₀ B₀ → w775528 (g := g) D l r τ B q → w775528 D l' r' τ' B q → γ ∈ D.w499190 3 → w039537 l y = y →
  w039537 l' (v089970 γ y) = v089970 γ y → w467740 D B y → w367322 B (τ y) (τ' (v089970 γ y)) φ → 𝒥 y ≠ 0 → w864376 (v089970 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    w809348 D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ w809348 D τ' B₀ p b w864376 (v089970 γ y) T ((T + 2) ^ c₁)) →
  v413262 ((B + 2) ^ c) (Sum.elim (w514042 D τ' M b w864376 (v089970 γ y)) (D.w825404 (v930430 D γ) y ^ p • w514042 D τ M b 𝒥 y))
def w867876 : Prop := w671555 w230289 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, w889322 D y₀ t τ.2 (D.w499190 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def w873392 : Prop := w671555 w230289 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.w387038 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ w534867 D (D.w499190 M) w' v ∧ ∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → v y ≠ 0 → z y ≠ 0 →
      v413262 ((X + M + w + B + 2) ^ c) (z y)

end w581521.w643685
