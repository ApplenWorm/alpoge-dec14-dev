import P.M06019
import P.M86076

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w581521.LT.A w380013
open w692049 (w555103)
open v011509 (v157470 w150603)
open w933418 (v083616 v159054)

structure w558391 (D : w063846) (𝔱 : w508236 D.n) {l : ℕ} (H : w555103 D.n l) (P : w427199 D.n ℂ) : Prop where
  w641148 : w933418.w524132 D D.y₀ 𝔱
  σ : Std H
  un : IsUnit P
  hm : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P
  w133764 : ∀ x, P *ᵥ x ∈ v015092 𝔱 ↔ x ∈ w757551 H
  sj : ∀ σ : w509195, w125289 H H (P⁻¹ * P.map σ)
def w405741 : Prop := ∀ D C (g : w837581 D C), w558391 D g.𝔱 g.H₀ g.P₀
def w243879 : Prop := ∀ D 𝔱 l (H : w555103 D.n l) P, Top.w976102 D → w558391 D 𝔱 H P → ∀ o, H.wt o ≠ 0 →
  (∃ σ, B D.L (v337716 D.y₀) (S σ (P *ᵥ w779527 o)) ≠ 0) ∧ ∃ W, w415322 D.L W ∧ P *ᵥ w779527 o ∈ W ∧ ∀ σ,
    (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧ S σ (P *ᵥ w779527 o) = c • P *ᵥ w779527 o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ w779527 o)) z = 0
def w730203 : Prop := ∀ D 𝔱 l (H : w555103 D.n l) P s op m ν h w737203, w558391 D 𝔱 H P → w929075 H s op m ν h → H.wt w737203 ≠ 0 →
  B D.L (v337716 D.y₀) (P *ᵥ w779527 w737203) ≠ 0 → (∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ : w509195, (P⁻¹ * P.map σ) a w737203 ≠ 0) →
  ∃ T, w933418.w014786 D.y₀ 𝔱 T ∧ v015092 T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ w779527 o ∨ v = P *ᵥ w779527 (op o)}
def w586316 : Prop := (∀ a : ℂ, IsAlgebraic ℚ a → ∃ c, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = a) ∧ ∀ p (e : Loc p), 2 < p →
  (∀ w (k : ℕ), e.w836620 w = w → ∃ z : ℤ, (p : e.W) ^ k ∣ w - z) ∧
  (∀ (s₀ d : e.W) (s : ℂ), IsUnit s₀ → (p : e.W) ∣ d - s₀ ^ 2 → s ^ 2 = e.ι d → ∃ w, (e.ι w : ℂ) = s ∧ ((p : e.W) ∣ w - s₀ ∨ (p : e.W) ∣ w + s₀)) ∧
  ∃ ζ : e.Wˣ, e.w836620 ζ = ζ⁻¹.1 ∧ ∀ k : ℤ, ¬ (p + 1 : ℤ) ∣ k → IsUnit ((ζ ^ k).1 - 1)
def w187849 : Prop := ∀ (D : w063846) p (v : w933418.v921748 p) (g g' : w427199 D.n ℂ), ∀ y ∈ D.X, p.Prime → L.w954675 D.L g → g * g' = 1 → (∀ σ : w509195, g.map σ = g) →
  g *ᵥ v337716 y = v337716 y → (∀ i j, g i j ∈ v.V ∧ g' i j ∈ v.V) → ∃ θ, v083616 θ = g ∧ v747052 D p θ ∧ v159054 θ y = y
def w394847 : Prop := w632955 fun {D _ p _} e _ => (∃ P P' : w427199 D.n e.W, w364621 e P = e.P₀ ∧ w364621 e P' = e.P₀⁻¹) ∧ ∀ (J : Set (Fin D.n)) (x : w295602 D.n e.W) (k : ℕ),
  (∀ (σ : w509195) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.w836620 (x i) = x i ∧ (i ∉ J → x i = 0)) →
  ∃ (a : w295602 D.n ℚ) (x' : w295602 D.n e.W), v337716 (w729349 a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
    ∀ i, e.w836620 (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i
def w876214 : Prop := w632955 fun {D _ p _} e _ => ∀ ν (z : e.Wˣ) (k : ℕ), e.w836620 z = z → ∃ (θ : w427199 D.n ℚ) (u : Fin e.l₀ → e.Wˣ), v747052 D p θ ∧
  v159054 θ D.y₀ = D.y₀ ∧ v083616 θ * e.P₀ = e.P₀ * w364621 e (w150603 e.H₀ u) ∧ (∀ k, e.w836620 (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (v157470 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : w509195) V, w847231 e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → v157470 u w = 1)
def w243624 : Prop := w460388 → w405741 → w876214 → w593892

end w581521.w556393.w786757
