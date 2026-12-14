import P.M71388
import P.M38413

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : v921748 p) {D : w063846} (C : D.v410370) (s : v088177) {l : ℕ} (H : w692049.w555103 s.N l)
  (𝒜 : ∀ M, Set (w289150 v C s M)) (Φ : ∀ {M} (a : w289150 v C s M), (a.R →+* a.R) → w427199 s.N a.R)
def w316979 : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), Lift a φ →
  ∃ g ∈ w476069.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def w421579 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.w612089 σ ∨ v.w521768 σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : w427199 s.N ℂ), w940399 D D d α → a.w662836 x y E → b.w662836 x₁ (v159054 α y) E₁ → C.w180751 σ y y' u →
    C.w180751 σ (v159054 α y) (v159054 β y') u₁ → w502244 u u₁ α β → a.w662836 (σ'.comp x) y' E' → b.w662836 (σ'.comp x₁) (v159054 β y') E₁' →
    E₁ * v083616 α = k * E → E₁' * v083616 β = k.map σ * E'
def w647230 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V) M, v.w612089 σ → (∀ x, (σ' x : ℂ) = σ x) →
  ∀ a ∈ 𝒜 M, ∀ a' ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ b' ∈ 𝒜 M, ∀ (ι : b.R ≃+* a.R) (ι' : b'.R ≃+* a'.R),
  (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) → (∀ i, ι' (b'.t i) = a'.t i ∧ ∀ c, ι' (b'.A i c) = a'.A i c) →
  ∀ u₀ w074022, (∀ x y E y' u, a.w662836 x y E → C.w180751 σ y y' u → w217210 M (u M) u₀ → ∃ E', b.w662836 ((σ'.comp x).comp ι.toRingHom) y' E') →
  (∀ x y E y' u, a'.w662836 x y E → C.w180751 σ y y' u → w217210 M (u M) w074022 → ∃ E', b'.w662836 ((σ'.comp x).comp ι'.toRingHom) y' E') →
  ∀ d α β x y E x' E' y₁ u u' E₁ E₁' (Γ : w427199 s.N ℂ), w940399 D D d α → a.w662836 x y E → a'.w662836 x' (v159054 α y) E' → C.w180751 σ y y₁ u →
    C.w180751 σ (v159054 α y) (v159054 β y₁) u' → w502244 u u' α β → w217210 M (u M) u₀ → w217210 M (u' M) w074022 →
    b.w662836 ((σ'.comp x).comp ι.toRingHom) y₁ E₁ → b'.w662836 ((σ'.comp x').comp ι'.toRingHom) (v159054 β y₁) E₁' →
    E' * v083616 α = Γ * E → E₁' * v083616 β = Γ.map σ * E₁
structure w840879 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (w132440 C s K N)) (c : w295602 D.n ℝ) (δ : w427199 D.n ℚ) : Prop
    extends w842727 C s v H 𝒢 δ 𝒜 Φ where
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → w940399 D D d α → a.w662836 x (v159054 α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  w733495 : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → w925180 (Φ a φ) → Nat.Coprime d p → w940399 D D d β → a.w662836 x (v159054 β c) E →
    ∃ γ ∈ D.w499190 3, ∃ β', w940399 D D d β' ∧ δ * w277309 γ.1 * β = β' * δ ∧ w588642 a a p φ (Φ a φ) (δ * w277309 γ.1) x (v159054 β c)
  inr : w316979 v C s H 𝒜 Φ
  sg : w421579 v C s 𝒜
  w468175 : w647230 v C s 𝒜
  tg : w546555 𝒜
  w325576 : w195402 𝒜
def w056319 (S : w911996) : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (w132440 (S.C D) s K N₀)), s.L = H.L ∧ w476069.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ w176095 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : v921748 p, (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, w840879 v (S.C D) s H 𝒜 Φ 𝒢 c δ))

end w581521.w933418
