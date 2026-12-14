import P.M73067

set_option autoImplicit false
noncomputable section
namespace w581521.w612598
open Matrix Complex Filter Topology Asymptotics
open w692049 (w793557 w277309 w962158 Eqv v080436 v166931 v155653)
open W (w039537 w748115 v699051 v441415 w134706 v413262 Le v033979 v200799 w381933 w289150)
open w926680 (v782114)
open E (w870640 v419327)
open w209888 (w271790 w212964 w816164 w518530 w169845)
open w810138 (w478944)
open w810138.F (w340002)

def w682469 : Prop := ∀ p (v : w793557 p) (k : w870640) (ι κ : Type) [Fintype κ] (s : Finset ι) (a : ι → ℂ) (b : ι → κ → ℂ) (w : ℕ)
  (B H T : ℝ), FiniteDimensional ℚ k → 0 ≤ B → 0 ≤ H → (∀ i ∈ s, a i ≠ 0 ∧ Le B w (a i) (b i) ∧ v413262 H (b i)) →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ k, σ z = z) → ∃ i ∈ s, v.ν (σ (a i)) ≤ (⨆ j, v.ν (σ (b i j))) ^ w * (p : ℝ) ^ (-T)) →
    T ≤ 2 * Module.finrank ℚ k * s.card * (B + w * H)
def w292516 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ), W.Int X Set.univ k a b →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ w340002, σ z = z) → ∀ x ∈ X, ∃ x' ∈ X, ∃ s : ℂ, σ ∘ b x = s • b x' ∧ σ (a x) = s ^ k * a x') →
    ∃ (d : ℕ) (B : ℝ), 0 < d ∧ v441415 X B k (fun x => d * a x) b
def w888352 : Prop := (∀ (D : w063846) (c : v783488.w122178 D) f, ∀ v ∈ c.Ω, ∀ m,
    v166931 D f (c.pt v) m ↔ (fun w => f (c.pt w)) =O[𝓝 v] fun w => ‖w - v‖ ^ m) ∧
  ∀ N (φ : (Fin N → ℂ) → ℂ) v m, AnalyticAt ℂ φ v → (φ =O[𝓝 v] (fun w => ‖w - v‖ ^ (m + 1)) ↔
    φ v = 0 ∧ ∀ a, (fun w => fderiv ℂ φ w (Pi.single a 1)) =O[𝓝 v] fun w => ‖w - v‖ ^ m)

def w722469 : Prop := ∀ (D : w063846) (C : D.v410370) σ y y' u (N m w : ℕ) (ι : Type) (F F' : ι → w295602 D.n ℝ → ℂ), 0 < N → 3 ∣ N →
  σ (C.ζ 3) = C.ζ 3 → C.w180751 σ y y' u → (∀ i, D.w387038 N w (F i) ∧ D.w387038 N w (F' i)) → (∀ x ∈ D.X, ∃ i, F i x ≠ 0) →
  (∀ x x', C.w202300 σ u N x x' → w478944 (fun i => σ (F i x)) fun i => F' i x') → ∀ i, v166931 D (F i) y m → v166931 D (F' i) y' m
def w844203 : Prop := ∀ (D : w063846) (C : D.v410370) N k, 0 < N → 3 ∣ N → v568754.w654877 D 3 (C.θ 3) k → ∃ r, 0 < r ∧ ∀ σ y y' u κ B f,
  σ (C.ζ 3) = C.ζ 3 → C.w180751 σ y y' u → D.w387038 N (k * (r * κ)) f → (∀ x ∈ D.X, Le B (r * κ) (f x) (C.θ 3 x)) →
    ∃ f', D.w387038 N (k * (r * κ)) f' ∧ ∀ x x', C.w202300 σ u N x x' →
      ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ f' x' = s ^ (r * κ) * σ (f x)
def w715576 : Prop := ∀ (D : w063846) (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) N k w n B (ψ : Fin n → w295602 D.n ℝ → ℂ),
  (∀ i, D.w387038 N k fun x => θ x i) → (∀ i, D.w750543 (ψ i) ∧ v441415 D.X B w (ψ i) θ) → ∀ r, 0 < r → ∃ (e : ℕ) (f : w295602 D.n ℝ → ℂ), 0 < e ∧
    D.w387038 N (k * (r * (e * n * w))) f ∧ ∀ x ∈ D.X, Le (r * (e * n * B)) (r * (e * n * w)) (f x) (θ x) ∧
      (f x = 0 → ∃ γ ∈ D.w499190 N, ∃ i, ψ i (v089970 γ x) = 0) ∧
      ∀ m, (∀ γ ∈ D.w499190 N, ∃ i, v166931 D (ψ i) (v089970 γ x) m) → v166931 D f x (r * (e * m))
def w056596 (D : w063846) (p E N : ℕ) : Set (w427199 D.n ℚ) := {g | D.Hom D g ∧ (∃ j, p ^ j ≤ E ∧ w962158 (p ^ j) g) ∧ Eqv p N g 1}
def w447711 : Prop := ∀ (D : w063846) (p E N : ℕ), p.Prime → N.Coprime p →
  (∀ g ∈ w056596 D p E N, ∀ γ ∈ D.w499190 3, w277309 γ.1 * g * w277309 γ⁻¹.1 ∈ w056596 D p E N ∧ (γ ∈ D.w499190 N → w277309 γ.1 * g ∈ w056596 D p E N)) ∧
  ∃ s : Finset (w427199 D.n ℚ), s.card ≤ E ^ (2 * D.n ^ 2) ∧ ↑s ⊆ w056596 D p E N ∧
    ∀ g ∈ w056596 D p E N, ∃ γ ∈ D.w499190 N, ∃ g₀ ∈ s, g = w277309 γ.1 * g₀
def w397094 : Prop := ∀ (D : w063846) (C : D.v410370) σ y u (p E N : ℕ), p.Prime → v080436 p N → C.w180751 σ y y u →
  ∀ g' ∈ w056596 D p E N, ∃ g ∈ w056596 D p E N, C.w202300 σ u N (w039537 g y) (w039537 g' y)

variable (S : w911996)
def w404823 : Prop := ∀ D, v782114 D → ∃ c : ℕ, ∀ (X B : ℝ) N k x y p (v : w793557 p) (E n w m : ℕ) (ψ : Fin n → w295602 D.n ℝ → ℂ), v080436 p N →
  (S.C D).w231743 k x → (S.C D).w231743 k y → (S.C D).v489348 k y X → (Module.finrank ℚ k + E : ℝ) ≤ X → 0 ≤ B →
  v155653 (S.C D) v E N x y → (∀ i, D.w750543 (ψ i) ∧ v441415 D.X B w (ψ i) ((S.C D).θ 3)) →
  (∀ γ ∈ D.w499190 3, ∀ u u₀, v419327 (S.C D) k y u → v419327 (S.C D) k x u₀ → w217210 N (u N * γ.1) (u₀ N) →
    ∃ i, v166931 D (ψ i) (v089970 γ x) m) → n * (w + B) * (X + 2) ^ c < m → ∃ g ∈ w056596 D p E N, ∃ i, ψ i (w039537 g y) = 0
def w610965 : Prop := w682469 → w722469 → w844203 → w715576 → w447711 → w397094 → w169845 S → w404823 S

def w497977 {D₀ D : w063846} {w568087 κ : Type} [Fintype w568087] (θ : w295602 D₀.n ℝ → w568087 → ℂ) (z : w295602 D.n ℝ → κ → ℂ) (α : w271790 D₀ D) (w w' : ℕ)
    (B : ℝ) : Prop := D₀.Hom D α ∧ 0 < w ∧ 0 < w' ∧ 0 ≤ B ∧ ∃ j, D₀.w750543 j ∧ (∀ x ∈ D₀.X, j x ≠ 0) ∧
  ∀ i, v441415 D₀.X B w' (fun x => j x * z (w039537 α x) i ^ w) θ
def w116636 : Prop := ∀ (D₀ D : w063846) (w568087 κ : Type) [Fintype w568087] [Fintype κ] (θ : _ → w568087 → ℂ) (z : _ → κ → ℂ) (α : w271790 D₀ D) w w' B,
  w497977 θ z α w w' B → (∀ x ∈ D₀.X, ∀ η, 0 ≤ η → z (w039537 α x) ≠ 0 → v413262 η (θ x) → v413262 (B + w' * η) (z (w039537 α x))) ∧
    ∀ k B' F, D.w750543 F → v441415 D.X B' k F z → ∃ ψ, D₀.w750543 ψ ∧ v441415 D₀.X (w * B' + k * B) (k * w') ψ θ ∧
      ∀ x ∈ D₀.X, (ψ x = 0 → F (w039537 α x) = 0) ∧ ∀ m, v166931 D F (w039537 α x) m → v166931 D₀ ψ x m
def w851393 {D : w063846} (C : D.v410370) : Prop := ∃ y ∈ D.X, ∃ η, v413262 η (C.θ 3 y)
def w490898 : Prop := ∀ (D : w063846) (C : D.v410370) r w (z : w295602 D.n ℝ → Fin r → ℂ) Δ, w851393 C → v200799 D 3 w z Δ → w381933 D 3 w (C.θ 3) z →
  ∃ (ρ : ℂ) (d k : ℕ) (B : ℝ), ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ v033979 D.X B d k w (fun x => ρ • z x) (C.θ 3)
def w265044 : Prop := ∀ D₀, v782114 D₀ → w851393 (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), v699051 D → D.n ≤ n → w748115 D₀ D ι X X →
  ∃ (r w : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ), v200799 D 3 w z ((X + 2) ^ c) ∧ w381933 D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, w289150 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, w748115 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      w497977 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def w116076 : Prop := w926680.w727806 → w490898 → w116636 → w926680.w926431 S → w265044 S ∧ w169845 S

def w644116 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : w063846) Γ M Z Ξ, D.n ≤ n → w816164 D Γ M → w518530 D Γ Z Ξ → ∀ j k : ℕ, (Z + 2) ^ c * (j + 1) ≤ k →
  ∃ f : Fin (Ξ.card * j ^ w293545 D.L D.y₀) → w295602 D.n ℝ → ℂ, (∀ i, w212964 D Γ k (f i)) ∧
    ∀ a : _ → ℂ, (∀ y ∈ Ξ, v166931 D (fun x => ∑ i, a i * f i x) y k) → a = 0

end w581521.w612598
