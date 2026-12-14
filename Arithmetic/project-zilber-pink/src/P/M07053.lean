import P.M05918

set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w810138 (w300491 v460876 w143928)

def v010796 {D : w063846} {m : ℕ} (ρ : Fin D.n → w427199 m ℚ) (ψ : w427199 m ℚ) (z : w427199 m ℝ) (y : w295602 D.n ℝ) : Prop :=
  (w093127 ψ * NormedSpace.exp ((Real.pi / 2) • ((2 : ℝ) • ∑ k, y k • w093127 (ρ k) + z))).PosDef
def w184742 : Prop := ∀ D m ρ ψ a y z t e, w704127 (D := D) (m := m) ρ ψ a y z t e → v010796 ρ ψ z y
def w260610 : Prop := ∀ (D : w063846) (α : w427199 D.n ℚ) (q : ℕ), v699051 D → D.v463352 D α → q.Coprime 3 →
  IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → w093127 α ∈ w997872 D
def w641763 : Prop := ∀ D, v699051 D → ∃ (J : _) (m : ℕ) (A : w427199 m ℤ) (e f : _), w892023 D J A e f
def w753555 : Prop := Lie.w763747 → w641763
def w851091 : Prop := w641763 → w355281 → w538605 → w260610 ∧ w926680.w260610

section
variable (D : w063846) (y₀ : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) (η : ℝ) (Γ : Subgroup (w473129 D.n)) (B T k : ℕ)
abbrev w417289 := Fin 2 → w427199 D.n ℚ → w295602 D.n ℝ → ℂ
def v783589 (P : Fin 2 → w427199 D.n ℚ → w295602 D.n ℝ → Prop) : Prop := ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), P i l y
def w457959 (f : w417289 D) : Prop := v783589 D t B (fun i l y => v974137 D l (f i l) ∧ ∀ γ ∈ Γ,
  f i (w277309 γ * l * w277309 γ⁻¹) (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f i l y) ∧
  ∀ l x, (∀ i, w925012 D B (t i) (l i)) → w783655 D y₀ t η T l x → f 0 (l 0) x = f 1 (l 1) x
def w334057 (f : w417289 D) (C : ℝ) : Prop := v783589 D t B fun i l y => w225675 D k (f i l) y ≤ C
def w534867 (v : w295602 D.n ℝ → ℂ) : Prop := w380327 D Γ 1 k v ∧ ∃ y ∈ D.X, v y ≠ 0
def w889322 (β : ℝ) (F : w417289 D) : Prop := (∀ l x, (∀ i, w925012 D B (t i) (l i)) → w783655 D y₀ t η T l x → v413262 β fun i => F i (l i) x) ∧
  ∀ i l, w925012 D B (t i) l → ∃ (m : ℕ) (φ : w295602 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (w409063 D (w093127 l)) (w380327 D Γ l k) φ ∧
    ∀ y, w039537 l y = y → w467740 D T y → F i l y ≠ 0 ∧ (v413262 β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, v413262 β ![F i (w277309 γ * l * w277309 γ⁻¹) (v089970 γ y), D.w825404 (v930430 D γ) y ^ k * F i l y]
end
def w625077 (P : ℕ → ∀ D : w063846, ℕ → (Fin 2 → w427199 D.n ℚ) → Subgroup (w473129 D.n) → ℕ → (ℕ → w417289 D → Prop) → Prop) : Prop :=
  ∀ η > 0, w189009 fun c D X y₀ t => ∀ Γ Y B, w816164 D Γ Y → P c D (X + Y) t Γ B (w457959 D y₀ t η Γ B (B ^ c))
def w080545 : Prop := w625077 fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → w334057 D t B k f 1 → ∃ u, w380327 D Γ 1 k u ∧
  (∀ y ∈ D.X, w225675 D k u y ≤ c) ∧ v783589 D t B fun i l y => w739545 D Z y → w225675 D k (u - f i l) y ≤ 1 / 2
def w107531 : Prop := w975152 → v508713 → w181703 → w584338 → w260610 → w158966 → w797037 → w710748 → w080545
def w015983 : Prop := w625077 fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → w334057 D t B k f 1 →
  w380327 D Γ 1 k₀ u₀ → (∀ y ∈ D.X, w225675 D k₀ u₀ y ≤ 1) → ∃ v, w380327 D Γ 1 (k₀ + k) v ∧
    w334057 D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
def w569370 : Prop := w080545 → w024916 → w015983
def w937025 : Prop := w189009 fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.w750543 f → v783589 D t B fun _ l x => (∀ y ∈ w409063 D (w093127 l), w225675 D k f y ≤ 1) →
  w739545 D Z x → ∃ y ∈ w409063 D (w093127 l), w739545 D ((X + 2) ^ c) y ∧ w225675 D k f x ≤ (X + Z + 2) ^ (c * k) * w225675 D k f y
def w407413 : Prop := w975152 → w584338 → w278384 → w937025
def w687506 : Prop := w189009 fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, w534867 D (D.w499190 3) k₀ u₀ ∧ (∀ y ∈ D.X, w225675 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, w816164 D Γ Y → w925012 D B (t i) l → w380327 D Γ l k f → (∃ C', ∀ y ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (w225675 D k f '' w409063 D (w093127 l)) C → ∃ y ∈ w409063 D (w093127 l),
      C ≤ (B + Y + k₀ + k + 2) ^ (c * (k₀ + k)) * w225675 D (k₀ + k) (u₀ * f) y)
def w190331 : Prop := w738794 → w181703 → w786125 → w008321 → w335350 → w024916 → w937025 → w642604 → w548262 → w687506
def w056784 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U V : Submodule ℂ E) (N : ℕ), Module.rank ℂ V ≤ N →
  (∀ u ∈ U, ∃ v ∈ V, (N + 2) * ‖u - v‖ ≤ ‖u‖) → Module.rank ℂ U ≤ N
def w811203 : Prop := w625077 fun c D X t Γ B T => ∀ k k₀ N (z : w295602 D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → w417289 D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (w380327 D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ w334057 D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ v783589 D t B fun i l y => ∑ j, a j * f j i l y = 0
def w226968 : Prop := w711017 → w015983 → w687506 → w056784 → w811203
def w624149 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) f g, IsOpen Ω → IsPreconnected Ω → DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω →
  (∃ x ∈ Ω, g x ≠ (0 : ℂ)) → (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x
def w635875 : Prop := w625077 fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, w380327 D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  w534867 D Γ w v ∧ v783589 D t B fun i l y => v y ≠ 0 → u y = f i l y
def w839908 : Prop := w260610 → w008321 → w335350 → w412839 → w766569 → w711017 → w176990 → w687506 → w811203 → w896348 → w624149 → w635875
def w056619 : Prop := ∀ η > 0, w189009 fun c D X y₀ t => ∀ Γ Y B k β F, w816164 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  w889322 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (w380327 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ w534867 D Γ w v ∧ ∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → v y ≠ 0 →
      v413262 ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def w738517 : Prop := w260610 → w008321 → w335350 → w176990 → w635875 → w577144 → w056619
def w324615 : Prop := w810138.w006228 → w224452 → w433464 → w381774 → w662510 → w675701 → w766569 → w711017 → w176990 → w056619 → w243048 → w600750

structure w534253 (D : w063846) (t : Fin 2 → w427199 D.n ℚ) where
  H : Fin 2 → w063846
  φ : ∀ i, Matrix (Fin D.n) (Fin (H i).n) ℚ
  c : Fin 2 → w295602 D.n ℝ
  y : ∀ i, w295602 (H i).n ℝ
  s : ∀ i, Fin 2 → w427199 (H i).n ℚ
  ok : ∀ i, w651324 D (t i) (H i) (φ i) (c i) ∧ v468098 (H i) (y i) (s i) ∧ ∀ j, ∃ H' φ' c', w651324 (H i) (s i j) H' φ' c'
def w637927 : Prop := ∀ D₀ y₀ t₀, w230289 D₀ y₀ t₀ → ∃ W : w534253 D₀ t₀, ∀ n, ∃ (c : ℕ) (q : ℚ) (η : ℝ), 0 < η ∧ ∀ D ι X t B, v699051 D → D.n ≤ n →
  w748115 D₀ D ι X X → w213904 D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → w427199 D.n ℚ → w427199 D.n ℚ)
    (r : Fin 2 → w427199 D.n ℚ → Fin D.n → v460876 g ℚ) (τ : Fin 2 → w427199 D.n ℚ → w295602 D.n ℝ → w300491 g),
    (∀ l T x, (∀ i, w925012 D B (t i) (l i)) → w783655 D (w039537 ι y₀) t η T l x →
      ∃ φ, w367322 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, w925012 D B (t i) l → w300119 D B (α i l) ∧
      l * α i l = α i l * t i ∧ w775528 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.w499190 3, ∀ T y, w039537 l y = y → w739545 D T y →
        ∃ φ, w367322 ((X + B + T + 2) ^ c) (τ i l y) (τ i (w277309 γ * l * w277309 γ⁻¹) (v089970 γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        w651324 D l H φ (w039537 (α i l * ι) (W.c i)) → w921278 1 φ → φ * ι' = α i l * ι * W.φ i → w748115 (W.H i) H ι' B' B' → w213904 H ι' (W.s i) s →
        w925012 H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          v405171 D l (τ i l) D.w499190 ((fun x => w039537 φ x + w039537 (α i l * ι) (W.c i)) '' w409063 H (w093127 l')) d
def w212028 : Prop := ∀ g, w143928 fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : w063846) l l' r r' τ τ' B B₀ 𝒥 w864376 γ φ y, D.n ≤ n → v699051 D →
  |(w825663 D.L ℤ).det| ≤ (B : ℕ) → w012146 D.L D.y₀ D.y₀ B₀ → w775528 (g := g) D l r τ B q → w775528 D l' r' τ' B q → γ ∈ D.w499190 3 → w039537 l y = y →
  w039537 l' (v089970 γ y) = v089970 γ y → w467740 D B y → w367322 B (τ y) (τ' (v089970 γ y)) φ → 𝒥 y ≠ 0 → w864376 (v089970 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    w809348 D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ w809348 D τ' B₀ p b w864376 (v089970 γ y) T ((T + 2) ^ c₁)) →
  v413262 ((B + 2) ^ c) (Sum.elim (w514042 D τ' M b w864376 (v089970 γ y)) (D.w825404 (v930430 D γ) y ^ p • w514042 D τ M b 𝒥 y))
def w513077 : Prop := w264673 → w381774 → w433464 → w007594 → w212028
def w086133 : Prop := ∀ q' : ℚ, w572055 fun c q D g l r τ B => ∀ l' (H : w063846) φ z, w409063 D (w093127 l') ⊆ w409063 D (w093127 l) → D.v463352 D l' → l' * l' = 1 →
  w921278 B l' → w651324 D l' H φ z → w921278 1 φ → φᵀ * w825663 D.L ℚ * φ = q' • w825663 H.L ℚ →
    w775528 (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (w039537 φ x + z)) ((B + 2) ^ c) (q * q')
def w775104 : Prop := ∀ n g, ∃ N > 0, ∀ (D : w063846) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → v699051 D → w775528 (g := g) D l r τ B q → D.w750543 𝒥 →
  (∃ H φ z, w651324 D l H φ z) → 0 < C → (∀ y ∈ w409063 D (w093127 l), ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = C * ((τ y).map im).det ^ b) → w385834 D l τ (N * p) (N * b) (𝒥 ^ N)
def w570388 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, v699051 D₀ → D₀.v463352 D₀ t₀ → t₀ * t₀ = 1 → w651324 D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ (c : ℕ) (q' : ℚ),
  ∀ D ι X t B α l, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι (fun _ => t₀) (fun _ => t) → w300119 D B α → l * α = α * t → ∃ H φ ι',
    w651324 D l H φ (w039537 (α * ι) c₀) ∧ w921278 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ w748115 H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * w825663 D.L ℚ * φ = q' • w825663 H.L ℚ ∧ D.v463352 D l ∧ l * l = 1 ∧ w921278 ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, w816164 D Γ Y → ∃ Γ', w816164 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, w277309 γ * l = l * w277309 γ → ∃ γ', w277309 γ * φ = φ * w277309 γ' ∧
      v089970 γ (w039537 (α * ι) c₀) = w039537 (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, w277309 γ * φ = φ * w277309 γ' ∧ w277309 γ * l = l * w277309 γ) ∧
    ∀ y ∈ H.X, ∀ T, (w467740 H T y → w467740 D ((X + B + T + 2) ^ c) (w039537 φ y + w039537 (α * ι) c₀)) ∧
      (w467740 D T (w039537 φ y + w039537 (α * ι) c₀) → w467740 H ((X + B + T + 2) ^ c) y)
def w894958 : Prop := ∀ n (q' : ℚ), ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ (D H : w063846) l φ z, D.n ≤ n → v699051 D → D.v463352 D l → l * l = 1 →
  w651324 D l H φ z → φᵀ * w825663 D.L ℚ * φ = q' • w825663 H.L ℚ → (∀ f', H.w750543 f' ↔ ∃ f, D.w750543 f ∧ ∀ y ∈ H.X, f' y = f (w039537 φ y + z)) ∧
    ∃ j ∈ H.w414667, (fun y => (j y)⁻¹) ∈ H.w414667 ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * v376252 H y ^ q = v376252 D (w039537 φ y + z) ^ p ∧
      ∀ γ ∈ D.w499190 3, ∀ γ', w277309 γ * φ = φ * w277309 γ' → w277309 γ * l = l * w277309 γ →
        j (v089970 γ' y) * D.w825404 (v930430 D γ) (w039537 φ y + z) ^ p = H.w825404 (v930430 H γ') y ^ q * j y
def w669985 : Prop := w975152 → w738794 → v508713 → w181703 → w264673 → w047011 → w175548 → w008321 → w335350 → w260610 → w570388 ∧ w894958
def w867876 : Prop := w671555 w230289 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, w889322 D y₀ t τ.2 (D.w499190 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def w917507 : Prop := w810138.w006228 → w224452 → w260610 → w637927 → w193751 → w775104 → w457180 → w433464 → w381774 → w212028 → w570388 → w894958 → w086133 → w811516 → w600750 → w867876
def w873392 : Prop := w671555 w230289 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.w387038 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ w534867 D (D.w499190 M) w' v ∧ ∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → v y ≠ 0 → z y ≠ 0 →
      v413262 ((X + M + w + B + 2) ^ c) (z y)
def w529196 : Prop := w867876 → w056619 → w873392
def w799556 : Prop := w189009 fun c D X y₀ _ => ∀ Γ Y k v, w816164 D Γ Y → w534867 D Γ k v → ∃ α, w300119 D ((X + Y + k + 2) ^ c) α ∧ v (w039537 α y₀) ≠ 0
def w557881 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : w063846) p (N : ℕ), D.n ≤ n → v699051 D → v699051 D' → w748115 D' D p N N → |(w825663 D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : w295602 D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.w750543 j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.w387038 M w f →
    D'.w387038 (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (w039537 p y)) ∧ ∀ M w r (z : w295602 D.n ℝ → Fin r → ℂ) Δ M' k f, v200799 D M w z Δ →
      0 < M' → D'.w387038 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (w039537 p y)
def w424917 : Prop := ∀ S, w926680.w303248 → w176990 → w873392 → w486546 S → w275580 S → w926680.w727806 → w111948 → w831040 → w957857 → w411425 → w926680.w999565 → w799556 → w557881 → w926680.w926431 S

end w581521.w569026
