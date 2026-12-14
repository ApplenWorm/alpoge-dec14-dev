import P.M39453
import P.M89270
import P.M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w643685
open Matrix Complex MvPolynomial
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w569026 (w417289 w534867)
open w810138 (w300491 v460876 w613553 w499241 w040329 w814753 w805591 toR v886128 w238469 w143928)
def w864212 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 8) (w399838.w930260.w943200 g) fun M => ∀ τ ∈ w499241 g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → w810138.w478944 (w814753 M τ) (σ ∘ w814753 M τ) → ∀ i j,
    σ (w814753 (M * N) τ i / w814753 (M * N) τ j) ∈ T
theorem w864212.w570199 : w864212  → w794137  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w864212.coe : Coe (w864212 ) (w794137 ) := ⟨w864212.w570199⟩
section
variable {A κ : Type} (X : Set A)
end
def w077852 : Prop := ∀ e, w399838.w930260.w213904 (w399838.w930260.w943200 e) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (c : ℕ) => ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → w943200 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, v658437 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    w134706 ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ v441415 X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
theorem w077852.w570199 : w077852  → w243048  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w077852.coe : Coe (w077852 ) (w243048 ) := ⟨w077852.w570199⟩
def w404767 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 12) (w399838.w930260.w943200 g) fun M => w399838.w930260.w213904 ((w399838.w930260.w943200 g).v873474 (w399838.w930260.w943200 M)) (w399838.w930260.v836415 12) w399838.w930260.w943200 fun (c : ℕ) => ∀ τ ∈ w810138.w499241 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → v413262 B (w810138.w814753 M τ) →
  v413262 ((B + N + 2) ^ c) (w810138.w814753 (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    v413262 ((B + N + 2) ^ c) (Sum.elim (fun i => w810138.w814753 M (w810138.w913766 α τ) i ^ 2)
      fun i => ((w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂).det * w810138.w814753 M τ i ^ 2)
theorem w404767.w570199 : w404767  → w015360  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w404767.coe : Coe (w404767 ) (w015360 ) := ⟨w404767.w570199⟩
def w562594 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 16) (w399838.w930260.w943200 g) fun M => w399838.w930260.w213904 ((w399838.w930260.w943200 g).v873474 (w399838.w930260.w943200 M)) (w399838.w930260.v836415 16) w399838.w930260.w943200 fun (c : ℕ) => ∀ τ ∈ w810138.w499241 g, ∀ (N : ℕ) (U : Set (w810138.v460876 g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ w810138.w040329 τ * A.map Int.cast = A.map Int.cast * w810138.w040329 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  w810138.w040329 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → v413262 ((N + 2) ^ c) (w810138.w814753 M τ)
theorem w562594.w570199 : w562594  → w433464  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w562594.coe : Coe (w562594 ) (w433464 ) := ⟨w562594.w570199⟩
def w063611 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 20) (w399838.w930260.w943200 g) fun M => w399838.w930260.w213904 ((w399838.w930260.w943200 g).v873474 (w399838.w930260.w943200 M)) (w399838.w930260.v836415 20) w399838.w930260.w943200 fun (c : ℕ) => ∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : w300491 g), 0 ≤ B → w367322 N τ τ' φ →
  w805591 τ' * w871141 φ = Λ * w805591 τ → v413262 B (w814753 M τ) →
    v413262 ((B + N + 2) ^ c) (Sum.elim (fun i => w814753 M τ i ^ 2) fun i => Λ.det * w814753 M τ' i ^ 2)
theorem w063611.w570199 : w063611  → w007594  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w063611.coe : Coe (w063611 ) (w007594 ) := ⟨w063611.w570199⟩
def w239772 : Prop := ∀ m, w399838.w930260.w213904 (w399838.w930260.w943200 m) (w399838.w930260.v836415 12) w399838.w930260.w943200 fun (c : ℕ) => ∀ (Q A : w427199 m ℝ) (U : Set (w427199 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (w810138.w163463 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (w810138.w163463 u)ᵀ * Q = -(Q * w810138.w163463 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, w134706 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem w239772.w570199 : w239772  → w194740  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w239772.coe : Coe (w239772 ) (w194740 ) := ⟨w239772.w570199⟩
section
variable {g : ℕ} (D : w063846) (τ : w295602 D.n ℝ → w300491 g)
variable (M p b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) (Γ : Subgroup (w473129 D.n)) (B c : ℕ)
end
def w475350 : Prop := ∀ p b, w938699 (w185926 := (w399838.w930260.v836415 48)) (Sₜ := (w399838.w930260.w943200 p).v873474 (w399838.w930260.w943200 b)) fun c _ D _ l _ τ B => ∀ 𝒥 B₀, w012146 D.L D.y₀ D.y₀ B₀ → w385834 D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, w039537 l y = y → w467740 D T y → ∀ T' ≥ (B + T + 2) ^ c, w809348 D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
theorem w475350.w570199 : w475350  → w457180  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w475350.coe : Coe (w475350 ) (w457180 ) := ⟨w475350.w570199⟩
def w652957 : Prop := ∀ e, w399838.w930260.w213904 (w399838.w930260.w943200 e) (w399838.w930260.v836415 16) w399838.w930260.w943200 fun (c : ℕ) => ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  w943200 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → w167650 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, w134706 ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
theorem w652957.w570199 : w652957  → w852311  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w652957.coe : Coe (w652957 ) (w852311 ) := ⟨w652957.w570199⟩
def w899377 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 88) (w399838.w930260.w943200 g) fun M => ∀ q p b c₁, 0 < b → w801339 g M b → w246695 (w185926 := (w399838.w930260.v836415 88)) (Sₜ := (w399838.w930260.w943200 g).v873474 ((w399838.w930260.w943200 M).v873474 ((w399838.w930260.w943200 q).v873474 ((w399838.w930260.w943200 p).v873474 ((w399838.w930260.w943200 b).v873474 (w399838.w930260.w943200 c₁)))))) fun c D B _ t => ∀ r τ 𝒥 Γ k,
  w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → v514832 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, w925012 D B' (t i) l → w328365 D τ M p b 𝒥 Γ (B + B') c₁ l k) → w328365 D τ M p b 𝒥 Γ B c 1 k
theorem w899377.w570199 : w899377  → w600750  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w899377.coe : Coe (w899377 ) (w600750 ) := ⟨w899377.w570199⟩
def w940216 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 64) (w399838.w930260.w943200 g) fun M => ∀ D₀ n q p b c₁, v699051 D₀ → w524132 D₀ → 0 < b → 0 < p → w801339 g M b → w399838.w930260.w213904 ((w399838.w930260.w943200 g).v873474 ((w399838.w930260.w943200 M).v873474 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 q).v873474 ((w399838.w930260.w943200 p).v873474 ((w399838.w930260.w943200 b).v873474 (w399838.w930260.w943200 c₁)))))))) (w399838.w930260.v836415 64) w399838.w930260.w943200 fun (c : ℕ) =>
  ∀ D ι r τ B 𝒥 Γ d k, v699051 D → D.n ≤ n → w748115 D₀ D ι B B → w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → d ≤ B →
    v405171 D 1 τ (fun _ => Γ) D.X d → v514832 D τ M p b 𝒥 Γ B c₁ → w328365 D τ M p b 𝒥 Γ B c 1 k
theorem w940216.w570199 : w940216  → w449764  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w940216.coe : Coe (w940216 ) (w449764 ) := ⟨w940216.w570199⟩
section
variable (D : w063846) (y₀ : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) (η : ℝ) (Γ : Subgroup (w473129 D.n)) (B T k : ℕ)
end
def w060332 : Prop := ∀ η > 0, w246695 (w185926 := (w399838.w930260.v836415 80)) (Sₜ := w399838.w930260.w856118 η) fun c D X y₀ t => ∀ Γ Y B k β F, w816164 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  w889322 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (w380327 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ w534867 D Γ w v ∧ ∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → v y ≠ 0 →
      v413262 ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
theorem w060332.w570199 : w060332  → w056619  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w060332.coe : Coe (w060332 ) (w056619 ) := ⟨w060332.w570199⟩
def w123821 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 32) (w399838.w930260.w943200 g) fun M => ∀ n q p b c₁, w399838.w930260.w213904 ((w399838.w930260.w943200 g).v873474 ((w399838.w930260.w943200 M).v873474 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 q).v873474 ((w399838.w930260.w943200 p).v873474 ((w399838.w930260.w943200 b).v873474 (w399838.w930260.w943200 c₁))))))) (w399838.w930260.v836415 32) w399838.w930260.w943200 fun (c : ℕ) => ∀ (D : w063846) l l' r r' τ τ' B B₀ 𝒥 w864376 γ φ y, D.n ≤ n → v699051 D →
  |(w825663 D.L ℤ).det| ≤ (B : ℕ) → w012146 D.L D.y₀ D.y₀ B₀ → w775528 (g := g) D l r τ B q → w775528 D l' r' τ' B q → γ ∈ D.w499190 3 → w039537 l y = y →
  w039537 l' (v089970 γ y) = v089970 γ y → w467740 D B y → w367322 B (τ y) (τ' (v089970 γ y)) φ → 𝒥 y ≠ 0 → w864376 (v089970 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    w809348 D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ w809348 D τ' B₀ p b w864376 (v089970 γ y) T ((T + 2) ^ c₁)) →
  v413262 ((B + 2) ^ c) (Sum.elim (w514042 D τ' M b w864376 (v089970 γ y)) (D.w825404 (v930430 D γ) y ^ p • w514042 D τ M b 𝒥 y))
theorem w123821.w570199 : w123821  → w212028  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w123821.coe : Coe (w123821 ) (w212028 ) := ⟨w123821.w570199⟩
def w296111 : Prop := w051063 (w185926 := (w399838.w930260.v836415 96)) (Sₜ := w399838.w930260.w632472.top) w230289 w399838.w930260.w430761 (fun τ => (w399838.w930260.w943200 τ.1).v873474 (w399838.w930260.w856118 τ.2)) (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, w889322 D y₀ t τ.2 (D.w499190 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
theorem w296111.w570199 : w296111  → w867876  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w296111.coe : Coe (w296111 ) (w867876 ) := ⟨w296111.w570199⟩
def w451561 : Prop := w051063 (w185926 := (w399838.w930260.v836415 104)) (Sₜ := w399838.w930260.w632472.top) w230289 w399838.w930260.w430761 w399838.w930260.w943200 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.w387038 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ w534867 D (D.w499190 M) w' v ∧ ∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → v y ≠ 0 → z y ≠ 0 →
      v413262 ((X + M + w + B + 2) ^ c) (z y)
theorem w451561.w570199 : w451561  → w873392  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w451561.coe : Coe (w451561 ) (w873392 ) := ⟨w451561.w570199⟩
end w581521.w643685
