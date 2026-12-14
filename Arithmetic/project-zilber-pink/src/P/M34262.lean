import P.M61201
import P.M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex MvPolynomial
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430)
section
variable (D : w063846)
variable {D} {m k : ℕ} (ρ : Fin D.n → w427199 m ℚ) (ψ a : w427199 m ℚ)
end
section
variable (D : w063846)
end
def w051063 (w185926 : ℕ) (Sₜ : w399838.w930260.w632472) (R : ∀ D : w063846, w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) → Prop) (Z : ∀ D : w063846, w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) → w399838.w930260.w632472) {T : Type} (μ : T → w399838.w930260.w632472) (Q : T → Prop)
    (P : ℕ → T → ∀ D : w063846, ℕ → w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, w399838.w930260.w213904 ((Z D₀ y₀ t₀).v873474 ((w399838.w930260.w943200 n).v873474 (Sₜ))) w185926 w399838.w930260.w943200 fun c => w399838.w930260.w213904 ((Z D₀ y₀ t₀).v873474 ((w399838.w930260.w943200 n).v873474 (Sₜ))) w185926 μ fun τ => Q τ ∧
  ∀ D ι X t, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι t₀ t → P c τ D X (w039537 ι y₀) t
abbrev w246695 (w185926 : ℕ) (Sₜ : w399838.w930260.w632472) (P : ℕ → ∀ D : w063846, ℕ → w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) → Prop) : Prop :=
  w051063 (w185926 := w185926) (Sₜ := Sₜ) v468098 w399838.w930260.w065886 (fun _ => .top) (fun _ : Unit => True) fun c _ => P c
def w278842 (w185926 : ℕ) (Sₜ : w399838.w930260.w632472) (P : ℕ → w063846 → ℕ → Prop) : Prop := ∀ n, w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 (Sₜ)) w185926 w399838.w930260.w943200 fun (c : ℕ) => ∀ (D : w063846) (X : ℕ), D.n ≤ n → v699051 D → |(w825663 D.L ℤ).det| ≤ X → P c D X
def w727830 : Prop := w246695 (w185926 := (w399838.w930260.v836415 40)) (Sₜ := w399838.w930260.w632472.top) fun c D X y₀ _ => ∀ Z, ∀ h ∈ w997872 D, w739545 D Z (h *ᵥ y₀) → ∃ α, w300119 D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * w770535 D (h *ᵥ y₀) ((w093127 α - h) *ᵥ v) ≤ w770535 D y₀ v
theorem w727830.w570199 : w727830  → w158966  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w727830.coe : Coe (w727830 ) (w158966 ) := ⟨w727830.w570199⟩
def w190459 : Prop := w278842 (w185926 := (w399838.w930260.v836415 32)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ (B : ℕ) (l : Fin 2 → w427199 D.n ℚ) x, 0 < B → (∀ i, D.v463352 D (l i) ∧ w921278 B (l i) ∧
  w039537 (l i) x = x) → w739545 D B x → ∃ x', w467740 D ((X + B + 2) ^ c) x' ∧ w056596 D (1 / B) x' x ∧ ∀ i, w039537 (l i) x' = x'
theorem w190459.w570199 : w190459  → w797037  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w190459.coe : Coe (w190459 ) (w797037 ) := ⟨w190459.w570199⟩
def w537372 : Prop := w278842 (w185926 := (w399838.w930260.v836415 24)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ Γ Y B, w816164 D Γ Y → ∃ s : Finset (w427199 D.n ℚ × w295602 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.v463352 D l → w921278 B l → w039537 l x = x → w739545 D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * w277309 γ = w277309 γ * l ∧ w039537 p.1 p.2 = p.2 ∧
    w056596 D (1 / B) p.2 (v089970 γ x)
theorem w537372.w570199 : w537372  → w008321  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w537372.coe : Coe (w537372 ) (w008321 ) := ⟨w537372.w570199⟩
def w731156 : Prop := w278842 (w185926 := (w399838.w930260.v836415 32)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ Γ Y l (B k κ : ℕ) f, w816164 D Γ Y → D.v463352 D l → l * l = 1 → w921278 B l → 0 < k → w380327 D Γ l k f →
  (∀ y ∈ w409063 D (w093127 l), w225675 D k f y ≤ 1) → ∀ y ∈ w409063 D (w093127 l), ¬ w739545 D ((X + Y + B + k + κ + 2) ^ c) y → w225675 D k f y ≤ Real.exp (-κ)
theorem w731156.w570199 : w731156  → w024916  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w731156.coe : Coe (w731156 ) (w024916 ) := ⟨w731156.w570199⟩
def w294860 : Prop := w278842 (w185926 := (w399838.w930260.v836415 32)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : w295602 D.n ℂ →L[ℂ] ℂ), w739545 D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.w569409 y).map ofReal *ᵥ v‖) → ∃ f, D.w387038 3 k f ∧ (∀ x ∈ D.X, w225675 D k f x ≤ c) ∧
    ∀ x, w056596 D (1 / k) x y → ‖f x * D.w825404 (w964983.w595371 D y) x ^ k / √(w964983.v376252 D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
theorem w294860.w570199 : w294860  → w642604  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w294860.coe : Coe (w294860 ) (w642604 ) := ⟨w294860.w570199⟩
def w052711 : Prop := w278842 (w185926 := (w399838.w930260.v836415 40)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : w295602 D.n ℝ → Fin r → ℂ,
  (∀ i, D.w387038 M w (z · i)) ∧ ∀ k f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
theorem w052711.w570199 : w052711  → w412839  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w052711.coe : Coe (w052711 ) (w412839 ) := ⟨w052711.w570199⟩
def w150510 : Prop := w278842 (w185926 := (w399838.w930260.v836415 16)) (Sₜ := w399838.w930260.w632472.top) fun c D _ => ∀ M w (s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.w387038 M w (s · i)) →
  (∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.w750543 g → ∃ f, D.w387038 M k f ∧ w488775 D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → v592540 D v f y = v592540 D v g y) ∧
    ∀ x ∈ D.X, w810138.w478944 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.w499190 M, x = v089970 γ y
theorem w150510.w570199 : w150510  → w078078  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w150510.coe : Coe (w150510 ) (w078078 ) := ⟨w150510.w570199⟩
def w902960 : Prop := ∀ D₀, v699051 D₀ → ∀ n, w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 48) w399838.w930260.w943200 fun (c : ℕ) => ∀ D ι X Γ Y k j (f : Fin j → w295602 D.n ℝ → ℂ), v699051 D → D.n ≤ n → w748115 D₀ D ι X X →
  w816164 D Γ Y → (∀ i, w380327 D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ v426578 D
theorem w902960.w570199 : w902960  → w711017  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w902960.coe : Coe (w902960 ) (w711017 ) := ⟨w902960.w570199⟩
def w878285 : Prop := ∀ w₀, 0 < w₀ → w246695 (w185926 := (w399838.w930260.v836415 56)) (Sₜ := w399838.w930260.w943200 w₀) fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : w295602 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.w387038 M w) z → v200799 D M w z ((X + M + 2) ^ c)
theorem w878285.w570199 : w878285  → w303248  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w878285.coe : Coe (w878285 ) (w303248 ) := ⟨w878285.w570199⟩
def w416958 : Prop := w246695 (w185926 := (w399838.w930260.v836415 56)) (Sₜ := w399838.w930260.w632472.top) fun c D X _ t => ∀ Γ Y k B f, w816164 D Γ Y → (X + Y + k + 2) ^ c ≤ B → w380327 D Γ 1 k f →
  (∀ l y, w925012 D B (t 0) l → w039537 l y = y → w467740 D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
theorem w416958.w570199 : w416958  → w176990  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w416958.coe : Coe (w416958 ) (w176990 ) := ⟨w416958.w570199⟩
def w156051 : Prop := w278842 (w185926 := (w399838.w930260.v836415 56)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ Γ Y k f, w816164 D Γ Y → w380327 D Γ 1 k f → (∀ y, w467740 D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
theorem w156051.w570199 : w156051  → w117873  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w156051.coe : Coe (w156051 ) (w117873 ) := ⟨w156051.w570199⟩
def w276104 : Prop := ∀ m, w399838.w930260.w213904 (w399838.w930260.w943200 m) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (c : ℕ) => w399838.w930260.w213904 (w399838.w930260.w943200 m) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (r : ℕ) => 0 < r ∧ ∀ (β : w427199 m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : w427199 r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
theorem w276104.w570199 : w276104  → w507837  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w276104.coe : Coe (w276104 ) (w507837 ) := ⟨w276104.w570199⟩
def w432946 : Prop := ∀ n, w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 48) w399838.w930260.w943200 fun (c : ℕ) => ∀ (D D' : w063846) (X : ℕ), D.n ≤ n → v699051 D → v699051 D' → |(w825663 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : w063846, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.v463352 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, v699051 p.1 ∧ p.1.n = D.n ∧ w748115 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, w213904 p.1 p.2 t' t → w925012 D' B (t' 0) l' →
      w039537 l' y = y → w467740 D' B y → ∃ l, w925012 p.1 ((X + B + 2) ^ c) (t 0) l ∧ w039537 l (w039537 p.2 y) = w039537 p.2 y ∧
        w467740 p.1 ((X + B + 2) ^ c) (w039537 p.2 y)) ∧ ∃ j, D'.w750543 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, v200799 p.1 M w z Δ →
        (∀ i, D'.w387038 M (e * w) fun y => j y ^ w * z (w039537 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.w387038 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (w039537 p.2 y)
theorem w432946.w570199 : w432946  → w999565  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w432946.coe : Coe (w432946 ) (w999565 ) := ⟨w432946.w570199⟩
end w581521.w926680
