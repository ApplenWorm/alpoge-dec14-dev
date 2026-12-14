import P.M00384
import P.M80857
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def w619806 {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def w729349 {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def w625045 : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → w619806 y → P.totalDegree ≤ m → (∃ γ, eval (w729349 (y γ)) P ≠ 0) →
    ∃ γ, v968609 A ((m + 1) ^ Fintype.card p) γ ∧ eval (w729349 (y γ)) P ≠ 0
def w728931 : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), w619806 y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def w184742 : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → w619806 y → ∃ w : Fin K → G,
    (∀ j, v968609 A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, w729349 (y γ) ∈ Submodule.span ℚ ((fun j => w729349 (y (w j))) '' s)
def w218760 : Prop := w625045 → w728931 → w184742
def w699476 : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, w729349 z ∈ Submodule.span ℚ (w729349 '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def v508713 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → w662671 g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → w619806 y → 2 ≤ B → (∀ k γ, v968609 A k γ → w488775 (B ^ (k + 1)) (y γ)) →
  ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ φ : w662671 g ℤ →+ w662671 g ℤ,
    (∀ γ, w385141 l (φ (y γ))) ∨ w046834 K c fun γ => w385141 l (φ (y γ))
def w861625 : Prop := w184742 → w699476 → v508713
def w700457 : Prop := ∀ g, (∀ γ δ : w467740 g, w416691 (γ * δ) = w416691 γ * w416691 δ) ∧ w416691 (1 : w467740 g) = 1 ∧
  (∀ γ : w467740 g, w217070 4 γ.1 1 → w385141 4 (w416691 γ - 1)) ∧ (∀ x : v460876 g ℤ, w678029 (w411305 x) = w411305 (toR (v886128 x))) ∧
  (∀ x : v460876 g ℝ, (w411305 x).map ofReal = w411305 (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : w662671 g R) A, v987712 (y * z) A = v987712 y (v987712 z A)) ∧
    (∀ y z : w662671 g R, (∀ A, v987712 y A = v987712 z A) → y = z) ∧ (∀ x A : v460876 g R, v987712 (w411305 x) A = x * A - A * x) ∧
    (∀ (γ : w467740 g) (A : v460876 g R), v987712 ((w416691 γ).map (Int.cast : ℤ → R)) A = w919917 R γ A ∧
      (w416691 γ).map (Int.cast : ℤ → R) * w411305 A = w411305 (w919917 R γ A) * (w416691 γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : v460876 g R →ₗ[R] w662671 g R, ∀ x, φ x = w411305 x) ∧
    (∀ x y : v460876 g R, w411305 (x * y - y * x) = w411305 x * w411305 y - w411305 y * w411305 x) ∧
    ∀ a : v460876 g R, a * a = -1 → w387423 a a * (w387423 a a ^ 2 + 4) * (w387423 a a ^ 2 + 16) = 0
def w864606 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* w467740 g) (A : Set G) (y : w662671 g ℤ) (B : ℝ), 2 ≤ B →
  w488775 B y → (∀ a ∈ A, w488775 B (σ a).1 ∧ w488775 B (σ a)⁻¹.1 ∧ w488775 B (σ' a).1 ∧ w488775 B (σ' a)⁻¹.1) →
  (∀ k γ, v968609 A k γ → w488775 ((B ^ c) ^ (k + 1)) (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹) ∧ w488775 ((B ^ c) ^ (k + 1)) (w416691 (σ γ)) ∧
    w488775 ((B ^ c) ^ (k + 1)) (w416691 (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, v968609 A c (w i)) ∧
    LinearIndependent ℝ (fun i => w678029 (w416691 (σ (w i)) * y * w416691 (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      w678029 (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹) ∈ w869456 (Set.range fun i => w416691 (σ (w i)) * y * w416691 (σ' (w i))⁻¹)
def w303428 : Prop := w700457 → w864606
def w837757 : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def w930260 (g : ℕ) (R : Type) [CommRing R] : w662671 g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def w067630 {R : Type} [CommRing R] (y z : w662671 g R) : R := (y * w930260 g R * zᵀ * w930260 g R).trace
def w179415 (a : v460876 g ℝ) : Module.End ℝ (w662671 g ℝ) := 1 + (1 / 24 : ℝ) • (w387423 a a ^ 2 * (w387423 a a ^ 2 + 16))
def w375361 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ w499241 g, ∃ H : w662671 g ℝ, H.PosDef ∧
  (∀ y z, w067630 y (w179415 (w040329 τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, w488775 B (w040329 τ) → w488775 (B ^ 2) H ∧ w488775 (B ^ 2) H⁻¹) ∧
  ∀ A B : v460876 g ℝ, (fun p : w613553 g × w613553 g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * w040329 τ * B * w040329 τ * J (Fin g) ℝ).trace
def w887261 : Prop := v804937 → w700457 → w375361
def w422326 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, w496948 𝔩 τ → v547096 𝔩 N v → w387423 (w040329 τ) (w040329 τ) (w678029 v) = 0 ∧
  (∀ y, w067630 (y * w678029 v - w678029 v * y) (w179415 (w040329 τ) (y * w678029 v - w678029 v * y)) ≤ 4 * N ^ 2 * w067630 y (w179415 (w040329 τ) y)) ∧
  (∀ B, 1 ≤ B → w488775 B (w040329 τ) → w488775 (C * N * B ^ 4) v) ∧ (∀ x, w387423 x x (w678029 v) = 0 → x ∈ w398963 𝔩.normalizer) ∧
  ∀ (α : w467740 g) w431854, w773707 (v886128 α.1) 𝔩 w431854 → v547096 w431854 N (w416691 α * v * w416691 α⁻¹)
def w403127 : Prop := v804937 → w556393 → w129794 → w311857 → w700457 → w375361 → w422326
def w335065 : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → w662671 g ℤ) (B : ℝ), w496948 𝔩 τ → v547096 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, w488775 B (x i)) → LinearIndependent ℝ (fun i => w678029 (x i)) →
  Stab (w387423 (w040329 τ) (w040329 τ)) (Set.range x) → (∀ y ∈ w869456 (Set.range x), y * w678029 v = w678029 v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, w385141 l (x i * v - v * x i)) → l ∣ m
def w695368 : Prop := w837757 → w375361 → w422326 → w335065
def w678232 : Prop := ∀ g, (∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, w040329 τ * w040329 τ' = w040329 τ' * w040329 τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯, w889322 ρ 𝒯 → w889322 ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ w499241 g}) ∧
    ∀ i j (Λ : Set (w662671 g ℤ)), (∀ γ, ∀ y ∈ Λ, w416691 (ρ j γ) * y * w416691 (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      w387423 (w040329 (τ j)) (w040329 (τ i)) (w678029 y) ∈ w869456 Λ → ∀ γ, w387423 (w040329 (τ j)) (w040329 (τ i)) (w678029 (w416691 (ρ j γ) * y * w416691 (ρ i γ)⁻¹)) ∈ w869456 Λ
def w450993 : Prop := v804937 → v972529 → w700457 → w678232
def Core {G : Type} [Group G] (σ : G →* w467740 g) (𝔥 : Lie g) (τ : w300491 g) : Prop :=
  ∃ x : v460876 g ℝ, w238469 x ∧ (∀ γ, w919917 ℝ (σ γ) x ∈ w398963 𝔥.normalizer) ∧ x * w040329 τ ≠ w040329 τ * x
def w681938 {G : Type} [Group G] (σ : G →* w467740 g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, w488775 B (σ a).1 ∧ w488775 B (σ a)⁻¹.1
def w588463 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, w889322 ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, w681938 (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, w496948 𝔥 (s false) →
  v547096 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : w662671 g ℤ), (∀ γ, w385141 l (w416691 (ρ true γ * (ρ false γ)⁻¹) * v - v' * w416691 (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def w350914 : Prop := v804937 → w700457 → w864606 → w422326 → w335065 → w678232 → w588463
def w678882 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  w889322 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → w681938 (ρ false) A B → w488775 B (w411305 ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → w238469 ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, w496948 𝔥 (s false) →
  v547096 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, w385141 l (w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def w831676 : Prop := v804937 → w700457 → w864606 → w422326 → w335065 → w678882
def w793860 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 𝔥 w643958 (N : ℕ), w889322 ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, w261936 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → w261936 w643958 (τ false) → v699124 (w643958 : Set (v460876 g ℚ)) N →
  w496948 w643958 (s false) → v721114 (s false) ((N + 2) ^ c)
def w064036 : Prop := v804937 → v972529 → w556393 → w129794 → w311857 → w973823 → w814132 → w753698 → w997614 → w660895 → w793860
end w810138.w527224
