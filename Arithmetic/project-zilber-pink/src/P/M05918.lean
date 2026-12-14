import P.M06423

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w810138 (w300491 v460876 w613553 w499241 w040329 w814753 w805591 toR v886128 w238469 w143928)
open MvPolynomial

section
variable {g : ℕ}
def w576462 {R : Type} [CommRing R] (A : v460876 g R) : R := -(J (Fin g) R * Aᵀ * J (Fin g) R * A).trace
def w806956 {a b : Type} (N : ℕ) (A : Matrix a b ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
def w367322 (N : ℕ) (τ τ' : w300491 g) (φ : v460876 g ℚ) : Prop := φ.det ≠ 0 ∧ w806956 N φ ∧ w576462 φ ≤ N ∧ toR φ * w040329 τ = w040329 τ' * toR φ
variable (D : w063846) (l : w427199 D.n ℚ) (r : Fin D.n → v460876 g ℚ) (τ : w295602 D.n ℝ → w300491 g)
def v153280 (x : w295602 D.n ℝ) : v460876 g ℝ := ∑ k, x k • toR (r k)
structure w775528 (B : ℕ) (q : ℚ) : Prop where
  inv : D.v463352 D l ∧ l * l = 1 ∧ w921278 B l ∧ (∀ k, w806956 B (r k)) ∧ 0 < q
  lie : ∀ x x', w039537 l x = x → w039537 l x' = x' → w238469 (v153280 D r x) ∧
    v153280 D r x * v153280 D r x' - v153280 D r x' * v153280 D r x = v153280 D r (ad D.L ℝ x *ᵥ x')
  w481399 : ∃ (ζ : v460876 g ℝ) (Z : Set (v460876 g ℤ)), ζ ∈ Submodule.span ℝ (w810138.w163463 '' Z) ∧ (∀ A ∈ Z, w576462 A ≤ B ∧ w238469 A ∧
    (∀ A' ∈ Z, A * A' = A' * A) ∧ ∀ x, w039537 l x = x → w810138.w163463 A * v153280 D r x = v153280 D r x * w810138.w163463 A) ∧
      ∀ y ∈ w409063 D (w093127 l), τ y ∈ w499241 g ∧ w040329 (τ y) = (2 : ℝ) • v153280 D r y + ζ
  w033404 : ∀ y ∈ w409063 D (w093127 l), ∀ v, w039537 l v = v → (v ∈ D.pp y → (v153280 D r v ^ 2).trace = q * w770535 D y v) ∧
    (ad D.L ℝ y *ᵥ v = 0 → -(v153280 D r v ^ 2).trace ≤ B * w770535 D y v)
structure w385834 (p b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) : Prop where
  w499379 : D.w750543 𝒥 ∧ ∀ i j, ∃ f, D.w750543 f ∧ ∀ y ∈ w409063 D (w093127 l), τ y i j = f y
  w225675 : ∃ C > 0, ∀ y ∈ w409063 D (w093127 l), ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = C * ((τ y).map im).det ^ b
  eqv : ∀ γ ∈ D.w499190 3, ∀ δ : w810138.w467740 g, w810138.w217070 3 δ.1 1 → w277309 γ * l = l * w277309 γ → (∀ y ∈ w409063 D (w093127 l), τ (v089970 γ y) = w810138.v089970 δ.1 (τ y)) →
    ∀ y ∈ w409063 D (w093127 l), 𝒥 (v089970 γ y) * (w810138.den δ.1 (τ y)).det ^ b = D.w825404 (v930430 D γ) y ^ p * 𝒥 y
def w794211 (B₀ : w196953 D.L D.y₀) (y : w295602 D.n ℝ) (S : Matrix (Fin D.n) (Fin (v426578 D)) ℤ) : ℂ :=
  Matrix.det ((S.map (Int.cast : ℤ → ℂ))ᵀ * w825663 D.L ℂ * v568754.v795964 D B₀ y :)
def w603763 (σ : w300491 g) (S : Matrix (w613553 g) (Fin g) ℤ) : ℂ := Matrix.det (w805591 σ * S.map (Int.cast : ℤ → ℂ) :)
def w809348 (B₀ : w196953 D.L D.y₀) (p b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := v413262 B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (v426578 D)) ℤ // ∀ j, w770535 D y (w283547 (Sᵀ j)) ≤ T} => 𝒥 y * w794211 D B₀ y S ^ p)
  fun S : {S : Matrix (w613553 g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * w040329 (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    w603763 (τ y) S ^ b)
def v405171 (Γ : ℕ → Subgroup (w473129 D.n)) (A : Set (w295602 D.n ℝ)) (d : ℕ) : Prop := 0 < d ∧ ∀ N, 0 < N → 3 ∣ N → ∀ x ∈ A, ∀ x' ∈ A,
  ∀ δ : w810138.w467740 g, w810138.w217070 (d * N) δ.1 1 → τ x' = w810138.v089970 δ.1 (τ x) → ∃ γ ∈ Γ N, w277309 γ * l = l * w277309 γ ∧ v089970 γ '' A = A ∧
    v089970 γ x = x' ∧ ∀ y ∈ w409063 D (w093127 l), τ (v089970 γ y) = w810138.v089970 δ.1 (τ y)
def w514042 (M b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) (i : w810138.w529675 g M) : ℂ := 𝒥 y * w814753 M (τ y) i ^ (2 * b)
end
def w801339 (g M b : ℕ) : Prop := ∀ (δ : w810138.w467740 g) (s : ℂ), ∀ τ ∈ w499241 g, δ ∈ w810138.w006465 g M → w814753 M (w810138.v089970 δ.1 τ) = s • w814753 M τ →
  s ^ (2 * b) = (w810138.den δ.1 τ).det ^ b
def w572055 (P : ℕ → ℚ → ∀ (D : w063846) {g : ℕ}, w427199 D.n ℚ → (Fin D.n → v460876 g ℚ) → (w295602 D.n ℝ → w300491 g) → ℕ → Prop) : Prop :=
  ∀ n g q, ∃ c : ℕ, ∀ (D : w063846) l r τ B, D.n ≤ n → v699051 D → |(w825663 D.L ℤ).det| ≤ (B : ℕ) → w775528 (g := g) D l r τ B q → P c q D l r τ B

def w224452 : Prop := ∀ g, w143928 fun M => (∃ b > 0, w801339 g M b) ∧ ∀ δ : w810138.w467740 g, w810138.w217070 (2 * M ^ 2) δ.1 1 → δ ∈ w810138.w006465 g M
def w790886 : Prop := ∀ g, w143928 fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
  ∃ (A : Matrix (w810138.w529675 g M) (w810138.w529675 g (M * N ^ c)) ℂ) (d : ℂ), d ≠ 0 ∧ w134706 ((N + 2) ^ c) d ∧ (∀ i j, w134706 ((N + 2) ^ c) (A i j)) ∧
    ∀ τ ∈ w499241 g, ∀ i, d * w814753 M (w810138.w913766 α τ) i ^ 2 =
      ((w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂).det * (A *ᵥ w814753 (M * N ^ c) τ) i ^ 2
def w477656 : Prop := ∀ g, w143928 fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ w134706 ((N + 2) ^ c) d ∧
  ∀ i, v441415 (w499241 g) ((N + 2) ^ c) 1 (fun τ => d * w814753 (M * N) τ i) (w814753 M)
def w890286 : Prop := w810138.w006228 → w790886 → w477656 → w015360
def w007594 : Prop := ∀ g, w143928 fun M => ∃ c : ℕ, ∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : w300491 g), 0 ≤ B → w367322 N τ τ' φ →
  w805591 τ' * w871141 φ = Λ * w805591 τ → v413262 B (w814753 M τ) →
    v413262 ((B + N + 2) ^ c) (Sum.elim (fun i => w814753 M τ i ^ 2) fun i => Λ.det * w814753 M τ' i ^ 2)
def w869455 : Prop := w015360 → w507837 → w007594
def w190434 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ e : w427199 m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → w921278 B ψ → w921278 B ψ⁻¹ → w921278 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (w613553 g) (Fin m) ℚ) (σ' : Matrix (Fin m) (w613553 g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ w806956 ((B + 2) ^ c) σ ∧ w806956 ((B + 2) ^ c) σ'
def w194740 : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : w427199 m ℝ) (U : Set (w427199 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (w810138.w163463 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (w810138.w163463 u)ᵀ * Q = -(Q * w810138.w163463 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, w134706 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0

def w381774 : Prop := w572055 fun c _ D g l r τ B => (∀ i j, ∃ f, D.w750543 f ∧ ∀ y ∈ w409063 D (w093127 l), τ y i j = f y) ∧
  Set.InjOn τ (w409063 D (w093127 l)) ∧ ∀ y ∈ w409063 D (w093127 l), (∀ x ∈ w409063 D (w093127 l), ∃ Λ : w300491 g, Λ.det ≠ 0 ∧
    w805591 (τ x) * (1 + ∑ k, D.co y x k • w871141 (r k)) = Λ * w805591 (τ y)) ∧ ∀ Z, w739545 D Z y → (∃ δ : w810138.w467740 g, ∀ i j,
      |w040329 (w810138.v089970 δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (w467740 D Z y → ∃ U : Set (v460876 g ℤ), w040329 (τ y) ∈ Submodule.span ℝ (w810138.w163463 '' U) ∧
        ∀ A ∈ U, w238469 A ∧ w576462 A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
def w973420 : Prop := w810138.w883958 → w181703 → w264673 → w047011 → w381774
def w193751 : Prop := ∀ n g q, ∃ p b : ℕ, 0 < p ∧ 0 < b ∧ ∀ (D : w063846) l r τ B, D.n ≤ n → v699051 D → w775528 (g := g) D l r τ B q →
  ∃ 𝒥, D.w750543 𝒥 ∧ ∀ y ∈ w409063 D (w093127 l), ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = ((τ y).map im).det ^ b
def w457180 : Prop := ∀ p b, w572055 fun c _ D _ l _ τ B => ∀ 𝒥 B₀, w012146 D.L D.y₀ D.y₀ B₀ → w385834 D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, w039537 l y = y → w467740 D T y → ∀ T' ≥ (B + T + 2) ^ c, w809348 D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def w535580 : Prop := w181703 → w264673 → w047011 → w335350 → w797037 → w194740 → w381774 → w457180
def w662510 : Prop := w572055 fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, w816164 D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : w810138.w467740 g,
  w810138.w217070 N δ.1 1 ∧ ∀ y ∈ D.X, τ (v089970 γ y) = w810138.v089970 δ.1 (τ y)
def w848936 : Prop := w181703 → w264673 → w335350 → w381774 → w662510
def w675701 : Prop := ∀ g, w143928 fun M => ∀ (D : w063846) r τ B q p b 𝒥, v699051 D → w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (w814753 (M * N) (τ y)) P) ∈ D.w414667) ∧
    ∀ Γ Y k f, w816164 D Γ Y → w380327 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖w514042 D τ M b 𝒥 y‖ ^ k
def w158587 : Prop := w810138.w006228 → w810138.w883958 → w905967 → w767859 → w944365 → w381774 → w675701

def w167650 {A κ : Type} [Fintype κ] (X : Set A) (z : A → κ → ℂ) (e : ℕ) : Prop := ∀ y ∈ X, ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ,
  AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧ Filter.map Φ (nhds 0) = nhdsWithin (z y)
    {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (z y) P = 0) → eval x P = 0}
def w852311 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  w943200 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → w167650 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, w134706 ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def w850665 : Prop := w577144 → w243048 → w852311
def w448447 : Prop := ∀ g, w143928 fun M => ∀ (D : w063846) r τ B q p b 𝒥 Γ Y d, v699051 D → w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 →
  w801339 g M b → w816164 D Γ Y → v405171 D 1 τ (fun _ => Γ) D.X d → let z := fun y => w814753 (M * (3 * d)) (τ y)
  w167650 D.X z (v426578 D) ∧ ∀ k f, w380327 D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧ ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ),
    P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
def w823892 : Prop := w810138.w006228 → w224452 → w810138.w655437 → w810138.w410663 → w381774 → w662510 → w675701 → w766569 → w448447
section
variable {g : ℕ} (D : w063846) (τ : w295602 D.n ℝ → w300491 g) (M p b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) (Γ : Subgroup (w473129 D.n)) (B c : ℕ)
def v514832 : Prop := ∀ γ ∈ Γ, ∀ T y, w467740 D T y →
  v413262 ((B + T + 2) ^ c) (Sum.elim (w514042 D τ M b 𝒥 (v089970 γ y)) (D.w825404 (v930430 D γ) y ^ p • w514042 D τ M b 𝒥 y))
def w328365 (l : w427199 D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : w295602 D.n ℝ → Fin m → ℂ,
  Span D (w409063 D (w093127 l)) (w380327 D Γ l (p * k)) φ ∧ ∀ T y, w039537 l y = y → w467740 D T y →
    v413262 ((B + T + k + 2) ^ c) (Sum.elim (fun i => w514042 D τ M b 𝒥 y i ^ k) (φ y))
end
def w811516 : Prop := ∀ g, w143928 fun M => ∀ D₀ n q p b c₁, v699051 D₀ → w524132 D₀ → 0 < b → w801339 g M b → ∃ c : ℕ, ∀ D ι r τ B 𝒥 Γ d k,
  v699051 D → D.n ≤ n → w748115 D₀ D ι B B → w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → d ≤ B →
  v405171 D 1 τ (fun _ => Γ) D.X d → v514832 D τ M p b 𝒥 Γ B c₁ → w328365 D τ M p b 𝒥 Γ B c 1 k
def w071707 : Prop := w810138.w006228 → w224452 → w015360 → w433464 → w381774 → w662510 → w675701 → w448447 → w852311 → w711017 → w558388 → w117873 → w577144 → w811516
def w600750 : Prop := ∀ g, w143928 fun M => ∀ q p b c₁, 0 < b → w801339 g M b → w189009 fun c D B _ t => ∀ r τ 𝒥 Γ k,
  w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → v514832 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, w925012 D B' (t i) l → w328365 D τ M p b 𝒥 Γ (B + B') c₁ l k) → w328365 D τ M p b 𝒥 Γ B c 1 k

end w581521.w926680
