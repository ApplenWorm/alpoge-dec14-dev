import P.M48262
import P.M95955
import P.M57200

set_option autoImplicit false
noncomputable section
namespace w581521.G
open Matrix MvPolynomial Filter Topology w581521.v783488
open w810138 (w890648 w536605)
variable (D : w063846)

def w408743 (y : w295602 D.n ℝ) (Q : w427199 D.n ℂ) : Prop := (1 - D.v132842 y) * Q = 0 ∧ ∃ u, Q * u = D.v132842 y
def w914363 {n m : ℕ} (c : Option (Fin m) × Option (Fin m) → w427199 n ℂ) (η : Fin m → ℂ) : w427199 n ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
def w902835 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (h : MvPolynomial κ ℂ) (y : A) (o : Option κ) : ℂ :=
  o.elim (eval (w810138.F.v343061 θ c₀ y) h)⁻¹ (w810138.F.v343061 θ c₀ y)
def w930344 (M : ℕ) (S : Set (w295602 D.n ℝ)) : Prop := ∃ U y, D.w496948 U y ∧ S = w059429 (D.w499190 M) (D.v460018 U y)

def w366161 : Prop := w911354 fun D _ κ _ θ => ∀ c : w122178 D, ∀ y₁ ∈ D.X, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ)
  (H : (Fin c.N → ℂ) → w427199 D.n ℂ) (X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ) (a : Fin c.N → Option κ → MvPolynomial (Option κ) ℂ)
  (B : Fin c.N → w427199 D.n (MvPolynomial (Option κ) ℂ)), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
  (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧
  (∀ z, (∀ f, (∀ y ∈ D.X, eval (θ y) h ≠ 0 → eval (w902835 θ c₀ h y) f = 0) → eval z f = 0) →
    ∃ y ∈ D.X, eval (θ y) h ≠ 0 ∧ w902835 θ c₀ h y = z) ∧
  ∀ v ∈ c.Ω, eval (θ (c.pt v)) h ≠ 0 → θ (c.pt v) c₀ ≠ 0 ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
    D.v132842 D.y₀ * H v * D.v132842 (c.pt v) = H v * D.v132842 (c.pt v) ∧ D.v132842 (c.pt v) * (H v)⁻¹ * D.v132842 D.y₀ = (H v)⁻¹ * D.v132842 D.y₀ ∧
    (∀ z, ∃ r : Fin c.N → ℂ, z = ∑ k, r k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => w902835 θ c₀ h (c.pt v) o) v (X k v) = eval (w902835 θ c₀ h (c.pt v)) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((B k).map (eval (w902835 θ c₀ h (c.pt v))) * H v) p q
def w283504 : Prop := w911354 fun D M κ _ θ => ∀ (c : w122178 D) W W' (c₀ : κ) U y, w810138.F.w989219 D.X (w810138.F.w357546 θ) W →
  w810138.F.v556251 D.X (w810138.F.w357546 θ) W' → ¬ W ⊆ W' → (∀ x ∈ D.X, x ∉ W' → θ x c₀ ≠ 0) → D.w496948 U y →
  W ⊆ w059429 (D.w499190 M) (D.v460018 U y) → ∃ γ ∈ D.w499190 M, ∃ (j : Fin (w810138.F.dim D.X (w810138.F.w357546 θ) W) → κ)
    (s : (Fin (w810138.F.dim D.X (w810138.F.w357546 θ) W) → ℂ) → Fin c.N → ℂ), AnalyticAt ℂ s 0 ∧ s 0 ∈ c.Ω ∧ c.pt (s 0) ∉ W' ∧
    ∀ᶠ τ in 𝓝 0, c.pt (s τ) ∈ W ∩ v089970 γ '' D.v460018 U y ∧
      ∀ i, w810138.F.v343061 θ c₀ (c.pt (s τ)) (j i) = w810138.F.v343061 θ c₀ (c.pt (s 0)) (j i) + τ i
def w939118 : Prop := ∀ (D : w063846) (c : w122178 D) U y₁, D.w496948 U y₁ → ∃ (q : _ → w427199 D.n ℂ) (η : (Fin c.N → ℂ) → Fin (D.w457948 U y₁) → ℂ)
  (R : (Fin c.N → ℂ) → w427199 D.n ℂ), (∀ y ∈ D.X, ∀ z, w408743 D y (w914363 q z) → y ∈ D.v460018 U y₁) ∧ ∀ v ∈ c.Ω, AnalyticAt ℂ η v ∧
    (∀ i i', AnalyticAt ℂ (fun v => R v i i') v) ∧ (c.pt v ∈ D.v460018 U y₁ → (1 - D.v132842 (c.pt v)) * w914363 q (η v) = 0 ∧
      w914363 q (η v) * R v * D.v132842 (c.pt v) = D.v132842 (c.pt v))
def w016293 : Prop := ∀ (D : w063846) (y : ℂ → w295602 D.n ℝ) (Q : ℂ → w427199 D.n ℂ) (a : ℕ), D.w676963 y → w810138.w750543 (w536605 Q) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, w408743 D (y t) (Q t)) → w890648 a (w536605 Q) → w890648 a fun t => D.co D.y₀ (y t)
def w243048 : Prop := w911354 fun D M κ _ θ => ∀ U, ∃ (𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ)) (m : ℕ),
  (∀ y, D.w496948 U y → D.w457948 U y = m) ∧ ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ q)) f = 0) ↔
      ∃ y, D.w496948 U y ∧ p ∈ w059429 (D.w499190 M) {y} ∧ q ∈ w059429 (D.w499190 M) (D.v460018 U y))
def w993623 : Prop := w911354 fun D M _ _ θ => w810138.F.w755641 D.X (w810138.F.w357546 θ) (w930344 D M) ∧
  ∀ W (𝒞 : Set (Set (w295602 D.n ℝ))), w810138.F.w989219 D.X (w810138.F.w357546 θ) W → 𝒞.Countable →
    (∀ Z ∈ 𝒞, w810138.F.v556251 D.X (w810138.F.w357546 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def w797647 : Prop := w911354 fun D M _ _ θ => ∀ V, w810138.F.w989219 D.X (w810138.F.w357546 θ) V → ∃ 𝒰 : Set (w508236 D.n), 𝒰.Finite ∧
  ∀ W, w810138.F.w061664 D.X (w810138.F.w357546 θ) (w930344 D M) V W → ∃ U ∈ 𝒰, ∃ y, D.w496948 U y ∧
    IsLeast {S | w930344 D M S ∧ W ⊆ S} (w059429 (D.w499190 M) (D.v460018 U y))
def w807955 : Prop := w706111 → w832119 → w366161 → w283504 → w939118 → w016293 → w243048 → w993623 → w468798 → w655437 → F.w249175 → F.w997614 → w797647
def w894110 : Prop := w006228 → w468798 → w655437 → w288750 → w016293 → w993623 → w797647 → v868193

end w581521.G
