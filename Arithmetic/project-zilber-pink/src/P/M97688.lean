import P.M07053
import P.M89270
import P.M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w810138 (w300491 v460876 w143928)
section
variable (D : w063846) (y₀ : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) (η : ℝ) (Γ : Subgroup (w473129 D.n)) (B T k : ℕ)
end
def w043148 (w185926 : ℕ) (Sₜ : w399838.w930260.w632472) (P : ℕ → ∀ D : w063846, ℕ → (Fin 2 → w427199 D.n ℚ) → Subgroup (w473129 D.n) → ℕ → (ℕ → w417289 D → Prop) → Prop) : Prop :=
  ∀ η > 0, w246695 (w185926 := w185926) (Sₜ := (w399838.w930260.w856118 η).v873474 (Sₜ)) fun c D X y₀ t => ∀ Γ Y B, w816164 D Γ Y → P c D (X + Y) t Γ B (w457959 D y₀ t η Γ B (B ^ c))
def w518817 : Prop := w043148 (w185926 := (w399838.w930260.v836415 48)) (Sₜ := w399838.w930260.w632472.top) fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → w334057 D t B k f 1 → ∃ u, w380327 D Γ 1 k u ∧
  (∀ y ∈ D.X, w225675 D k u y ≤ c) ∧ v783589 D t B fun i l y => w739545 D Z y → w225675 D k (u - f i l) y ≤ 1 / 2
theorem w518817.w570199 : w518817  → w080545  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w518817.coe : Coe (w518817 ) (w080545 ) := ⟨w518817.w570199⟩
def w870705 : Prop := w043148 (w185926 := (w399838.w930260.v836415 56)) (Sₜ := w399838.w930260.w632472.top) fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → w334057 D t B k f 1 →
  w380327 D Γ 1 k₀ u₀ → (∀ y ∈ D.X, w225675 D k₀ u₀ y ≤ 1) → ∃ v, w380327 D Γ 1 (k₀ + k) v ∧
    w334057 D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
theorem w870705.w570199 : w870705  → w015983  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w870705.coe : Coe (w870705 ) (w015983 ) := ⟨w870705.w570199⟩
def w698331 : Prop := w518817 → w731156 → w870705
def w960210 : Prop := w246695 (w185926 := (w399838.w930260.v836415 24)) (Sₜ := w399838.w930260.w632472.top) fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.w750543 f → v783589 D t B fun _ l x => (∀ y ∈ w409063 D (w093127 l), w225675 D k f y ≤ 1) →
  w739545 D Z x → ∃ y ∈ w409063 D (w093127 l), w739545 D ((X + 2) ^ c) y ∧ w225675 D k f x ≤ (X + Z + 2) ^ (c * k) * w225675 D k f y
theorem w960210.w570199 : w960210  → w937025  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w960210.coe : Coe (w960210 ) (w937025 ) := ⟨w960210.w570199⟩
def w573523 : Prop := w043148 (w185926 := (w399838.w930260.v836415 64)) (Sₜ := w399838.w930260.w632472.top) fun c D X t Γ B T => ∀ k k₀ N (z : w295602 D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → w417289 D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (w380327 D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ w334057 D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ v783589 D t B fun i l y => ∑ j, a j * f j i l y = 0
theorem w573523.w570199 : w573523  → w811203  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w573523.coe : Coe (w573523 ) (w811203 ) := ⟨w573523.w570199⟩
def w729009 : Prop := w043148 (w185926 := (w399838.w930260.v836415 72)) (Sₜ := w399838.w930260.w632472.top) fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, w380327 D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  w534867 D Γ w v ∧ v783589 D t B fun i l y => v y ≠ 0 → u y = f i l y
theorem w729009.w570199 : w729009  → w635875  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w729009.coe : Coe (w729009 ) (w635875 ) := ⟨w729009.w570199⟩
def w360771 : Prop := ∀ D₀ y₀ t₀, w230289 D₀ y₀ t₀ → w399838.w930260.w213904 (w399838.w930260.w430761 D₀ y₀ t₀) (w399838.w930260.v836415 80) w399838.w930260.w943200 fun (W : w534253 D₀ t₀) => ∀ n, w399838.w930260.w213904 ((w399838.w930260.w430761 D₀ y₀ t₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 80) w399838.w930260.w943200 fun (c : ℕ) => w399838.w930260.w213904 ((w399838.w930260.w430761 D₀ y₀ t₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 80) w399838.w930260.w943200 fun (q : ℚ) => w399838.w930260.w213904 ((w399838.w930260.w430761 D₀ y₀ t₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 80) w399838.w930260.w856118 fun (η : ℝ) => 0 < η ∧ ∀ D ι X t B, v699051 D → D.n ≤ n →
  w748115 D₀ D ι X X → w213904 D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → w427199 D.n ℚ → w427199 D.n ℚ)
    (r : Fin 2 → w427199 D.n ℚ → Fin D.n → v460876 g ℚ) (τ : Fin 2 → w427199 D.n ℚ → w295602 D.n ℝ → w300491 g),
    (∀ l T x, (∀ i, w925012 D B (t i) (l i)) → w783655 D (w039537 ι y₀) t η T l x →
      ∃ φ, w367322 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, w925012 D B (t i) l → w300119 D B (α i l) ∧
      l * α i l = α i l * t i ∧ w775528 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.w499190 3, ∀ T y, w039537 l y = y → w739545 D T y →
        ∃ φ, w367322 ((X + B + T + 2) ^ c) (τ i l y) (τ i (w277309 γ * l * w277309 γ⁻¹) (v089970 γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        w651324 D l H φ (w039537 (α i l * ι) (W.c i)) → w921278 1 φ → φ * ι' = α i l * ι * W.φ i → w748115 (W.H i) H ι' B' B' → w213904 H ι' (W.s i) s →
        w925012 H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          v405171 D l (τ i l) D.w499190 ((fun x => w039537 φ x + w039537 (α i l * ι) (W.c i)) '' w409063 H (w093127 l')) d
theorem w360771.w570199 : w360771  → w637927  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w360771.coe : Coe (w360771 ) (w637927 ) := ⟨w360771.w570199⟩
def w574274 : Prop := ∀ q' : ℚ, w938699 (w185926 := (w399838.w930260.v836415 40)) (Sₜ := w399838.w930260.w943200 q') fun c q D g l r τ B => ∀ l' (H : w063846) φ z, w409063 D (w093127 l') ⊆ w409063 D (w093127 l) → D.v463352 D l' → l' * l' = 1 →
  w921278 B l' → w651324 D l' H φ z → w921278 1 φ → φᵀ * w825663 D.L ℚ * φ = q' • w825663 H.L ℚ →
    w775528 (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (w039537 φ x + z)) ((B + 2) ^ c) (q * q')
theorem w574274.w570199 : w574274  → w086133  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w574274.coe : Coe (w574274 ) (w086133 ) := ⟨w574274.w570199⟩
def w055031 : Prop := ∀ n g, w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 (w399838.w930260.w943200 g)) (w399838.w930260.v836415 48) w399838.w930260.w943200 fun N => N > 0 ∧ ∀ (D : w063846) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → v699051 D → w775528 (g := g) D l r τ B q → D.w750543 𝒥 →
  (∃ H φ z, w651324 D l H φ z) → 0 < C → (∀ y ∈ w409063 D (w093127 l), ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = C * ((τ y).map im).det ^ b) → w385834 D l τ (N * p) (N * b) (𝒥 ^ N)
theorem w055031.w570199 : w055031  → w775104  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w055031.coe : Coe (w055031 ) (w775104 ) := ⟨w055031.w570199⟩
def w678076 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, v699051 D₀ → D₀.v463352 D₀ t₀ → t₀ * t₀ = 1 → w651324 D₀ t₀ H₀ φ₀ c₀ → ∀ n, w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 (w399838.w930260.w943200 n))))) (w399838.w930260.v836415 64) w399838.w930260.w943200 fun (c : ℕ) => w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 (w399838.w930260.w943200 n))))) (w399838.w930260.v836415 64) w399838.w930260.w943200 fun (q' : ℚ) =>
  ∀ D ι X t B α l, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι (fun _ => t₀) (fun _ => t) → w300119 D B α → l * α = α * t → ∃ H φ ι',
    w651324 D l H φ (w039537 (α * ι) c₀) ∧ w921278 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ w748115 H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * w825663 D.L ℚ * φ = q' • w825663 H.L ℚ ∧ D.v463352 D l ∧ l * l = 1 ∧ w921278 ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, w816164 D Γ Y → ∃ Γ', w816164 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, w277309 γ * l = l * w277309 γ → ∃ γ', w277309 γ * φ = φ * w277309 γ' ∧
      v089970 γ (w039537 (α * ι) c₀) = w039537 (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, w277309 γ * φ = φ * w277309 γ' ∧ w277309 γ * l = l * w277309 γ) ∧
    ∀ y ∈ H.X, ∀ T, (w467740 H T y → w467740 D ((X + B + T + 2) ^ c) (w039537 φ y + w039537 (α * ι) c₀)) ∧
      (w467740 D T (w039537 φ y + w039537 (α * ι) c₀) → w467740 H ((X + B + T + 2) ^ c) y)
theorem w678076.w570199 : w678076  → w570388  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w678076.coe : Coe (w678076 ) (w570388 ) := ⟨w678076.w570199⟩
def w594621 : Prop := ∀ n (q' : ℚ), w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 (w399838.w930260.w943200 q')) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (p : ℕ) => w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 (w399838.w930260.w943200 q')) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (q : ℕ) => 0 < p ∧ 0 < q ∧ ∀ (D H : w063846) l φ z, D.n ≤ n → v699051 D → D.v463352 D l → l * l = 1 →
  w651324 D l H φ z → φᵀ * w825663 D.L ℚ * φ = q' • w825663 H.L ℚ → (∀ f', H.w750543 f' ↔ ∃ f, D.w750543 f ∧ ∀ y ∈ H.X, f' y = f (w039537 φ y + z)) ∧
    ∃ j ∈ H.w414667, (fun y => (j y)⁻¹) ∈ H.w414667 ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * v376252 H y ^ q = v376252 D (w039537 φ y + z) ^ p ∧
      ∀ γ ∈ D.w499190 3, ∀ γ', w277309 γ * φ = φ * w277309 γ' → w277309 γ * l = l * w277309 γ →
        j (v089970 γ' y) * D.w825404 (v930430 D γ) (w039537 φ y + z) ^ p = H.w825404 (v930430 H γ') y ^ q * j y
theorem w594621.w570199 : w594621  → w894958  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w594621.coe : Coe (w594621 ) (w894958 ) := ⟨w594621.w570199⟩
def w451561 : Prop := w051063 (w185926 := (w399838.w930260.v836415 104)) (Sₜ := w399838.w930260.w632472.top) w230289 w399838.w930260.w430761 w399838.w930260.w943200 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.w387038 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ w534867 D (D.w499190 M) w' v ∧ ∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → v y ≠ 0 → z y ≠ 0 →
      v413262 ((X + M + w + B + 2) ^ c) (z y)
theorem w451561.w570199 : w451561  → w873392  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w451561.coe : Coe (w451561 ) (w873392 ) := ⟨w451561.w570199⟩
def w407491 : Prop := w246695 (w185926 := (w399838.w930260.v836415 56)) (Sₜ := w399838.w930260.w632472.top) fun c D X y₀ _ => ∀ Γ Y k v, w816164 D Γ Y → w534867 D Γ k v → ∃ α, w300119 D ((X + Y + k + 2) ^ c) α ∧ v (w039537 α y₀) ≠ 0
theorem w407491.w570199 : w407491  → w799556  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w407491.coe : Coe (w407491 ) (w799556 ) := ⟨w407491.w570199⟩
def w318649 : Prop := ∀ n, w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 24) w399838.w930260.w943200 fun (c : ℕ) => ∀ (D D' : w063846) p (N : ℕ), D.n ≤ n → v699051 D → v699051 D' → w748115 D' D p N N → |(w825663 D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : w295602 D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.w750543 j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.w387038 M w f →
    D'.w387038 (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (w039537 p y)) ∧ ∀ M w r (z : w295602 D.n ℝ → Fin r → ℂ) Δ M' k f, v200799 D M w z Δ →
      0 < M' → D'.w387038 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (w039537 p y)
theorem w318649.w570199 : w318649  → w557881  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w318649.coe : Coe (w318649 ) (w557881 ) := ⟨w318649.w570199⟩
end w581521.w569026
