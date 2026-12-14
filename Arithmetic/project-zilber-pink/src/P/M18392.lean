import P.M05219
import P.M57039

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix Complex w581521 Filter Topology Metric MvPolynomial w892357
open w810138 (w300491 w478944 w890648 w536605)
open w810138.F (w357546 w704162 w340002)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w892357
variable {g r : ℕ} {B : w892357 g}
def v481252 (γ : w810138.w467740 (g + r)) (δ : w473129 B.D.n) (x : B.P r) : B.P r := (w810138.v089970 γ.1 x.1, v089970 δ x.2)
def v811181 (x : B.P r) : w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ := Sum.elim (w228282.v676901 x.1) (B.D.co B.D.y₀ x.2)
def v833398 (W : Set (B.P r)) (x : B.P r) : Submodule ℂ (w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ) := Submodule.span ℂ
  {Δ | ∃ β : ℂ → B.P r, β 0 = x ∧ (∀ᶠ t in 𝓝 0, β t ∈ W) ∧ HasDerivAt (fun t => v811181 (β t)) Δ 0}
def v035323 (P : w473129 B.E.n) (a : B.D.w498032) (c : ℝ) (x : B.P r) : Prop := w228282.w869835 c x.1 ∧ x.2 ∈ a.set ∧ B.E.v035323 P c (B.v687841 x)
def up (B : w892357 g) {E' : w063846} {e' : Fin B.w878712.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : w234091.w028215 e') : w892357 g := ⟨B.E, B.w878712, E', B.ρ, B.π, e', B.w979631, h⟩
def w812906 (l : B.L r) (w271382 : w810138.Lie (g + r)) (t : w295602 B.E.n ℤ) (x : B.P r) (x' : w300491 (g + r) × w295602 B.E.n ℝ) : Prop :=
  w496948 l x ∧ x'.1 ∈ w228282.v460018 l.1 x.1 ∧ w228282.w668408 w271382 x'.1 ∧ x'.2 ∈ B.E.v460018 l.2 (B.v687841 x) ∧ w234091.w290982 B.E l.2 t x'.2
end w892357
def w558999 (Q : ∀ (g _r : ℕ), w892357 g → Prop) : Prop := ∀ g r B, Q g r B

def w492672 : Prop := ∀ g (D : w063846), ∃ B : w892357 g, B.D = D
def w262357 : Prop := w234091.w159674 fun g D ρ π => (∀ U, D.Sub U → ∃ 𝔥 : w810138.Lie g, w810138.w522554 𝔥 ∧ U = 𝔥.toSubmodule.comap ρ) ∧
  ∀ τ ∈ w810138.w499241 g, D.v804134 (π τ) = (w810138.v804134 τ).toSubmodule.comap ρ ∧ ∀ 𝔥 : w810138.Lie g, w810138.w522554 𝔥 →
    (w810138.w496948 𝔥 τ ↔ D.w496948 (𝔥.toSubmodule.comap ρ) (π τ)) ∧ π '' w810138.v460018 𝔥 τ = D.v460018 (𝔥.toSubmodule.comap ρ) (π τ) ∧
      w810138.w457948 𝔥 τ = D.w457948 (𝔥.toSubmodule.comap ρ) (π τ)
def w432984 : Prop := w558999 fun g r B => (∀ γ, w228282.w419489 γ → ∀ δ ∈ B.D.w499190 3, ∃ η, w581521.w323984 B.E.L B.E.y₀ η ∧
    (w810138.w217070 3 (w228282.w769232 γ.1) 1 ∨ w810138.w217070 3 (w228282.w769232 γ.1) (-1) → η ∈ B.E.w499190 3) ∧
    (∀ x ∈ B.X r, v481252 γ δ x ∈ B.X r ∧ B.v687841 (v481252 γ δ x) = v089970 η (B.v687841 x)) ∧ ∀ l : B.L r, ∃ l' : B.L r, w810138.w773707 (w810138.v886128 γ.1) l.1 l'.1 ∧
      l'.2 = l.2.map (w430843 η).mulVecLin ∧ (∀ N, w117227 l N → w117227 l' N) ∧ ∀ x, w496948 l x → w496948 l' (v481252 γ δ x) ∧
        (w668408 l x → w668408 l' (v481252 γ δ x)) ∧ v481252 γ δ '' v460018 l x = v460018 l' (v481252 γ δ x) ∧ w457948 l' (v481252 γ δ x) = w457948 l x ∧
        ∀ 𝔲, l = w240665 𝔲 x → l' = w240665 𝔲 (v481252 γ δ x)) ∧
  ∀ η ∈ B.E.w499190 3, ∃ γ : w810138.w467740 (g + r), w228282.w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, ∀ x ∈ B.X r, B.v687841 (v481252 γ δ x) = v089970 η (B.v687841 x)
def w257035 : Prop := w558999 fun _ r B => ∃ (c : ℝ) (F : Set (w473129 B.E.n × B.D.w498032)), 0 < c ∧ F.Finite ∧
  ∀ x ∈ B.X r, ∃ γ, w228282.w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, ∃ p ∈ F, v035323 p.1 p.2 c (v481252 γ δ x)
def w523886 : Prop := w292993 fun _ r _ _ B _ _ θ => ∀ W, w234091.w056596 B.E 3 W → w810138.F.v556251 (B.X r) (w357546 θ) {x ∈ B.X r | B.v687841 x ∈ W}
def w074711 (S : w911996) : Prop := w981113 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', w810138.F.v089376 (B.X r) θ σ x x') ∧ ∀ x', w810138.F.v089376 (B.X r) θ σ x x' → ∃ u, (S.C B.E).w180751 σ (B.v687841 x) (B.v687841 x') u

def w436873 : Prop := w558999 fun g r B => (∀ 𝔲, w228282.w642562.w886607 𝔲 → ∀ x ∈ B.X r, w668408 (w240665 𝔲 x) x ∧ w496948 (w228282.v482476 g 𝔲, ⊥) x ∧
    w457948 (w228282.v482476 g 𝔲, ⊥) x = Module.finrank ℚ 𝔲 ∧ w457948 (w240665 𝔲 x) x + w810138.sd (w228282.v918804 x.1) = w228282.w457948 (w228282.w240665 𝔲 x.1) x.1 + B.E.sd (B.v687841 x)) ∧
  ∀ (l : B.L r) x, (w668408 l x → w496948 l x ∧ ∀ z, z ∈ v460018 l x ↔ w668408 l z) ∧ (w496948 l x → x ∈ v460018 l x ∧ v460018 l x ⊆ B.X r ∧
    (∀ z ∈ v460018 l x, w496948 l z ∧ v460018 l z = v460018 l x ∧ w457948 l z = w457948 l x ∧ ∀ 𝔲, w228282.v482476 g 𝔲 ≤ l.1 →
      w457948 (w240665 𝔲 z) z + w457948 (l ⊓ w240665 𝔲 x) x ≤ w457948 (w240665 𝔲 x) x + w457948 l x) ∧
    ∀ k, w496948 k x → w496948 (l ⊓ k) x ∧ v460018 (l ⊓ k) x = v460018 l x ∩ v460018 k x ∧ w457948 (l ⊓ k) x ≤ w457948 l x ∧
      (v460018 l x ⊆ v460018 k x ↔ w457948 l x ≤ w457948 (l ⊓ k) x))
def w968803 : Prop := w558999 fun g r B => ∀ (l : B.L r) x, w496948 l x → (∃ (Ω : Set (Fin (w457948 l x) → ℂ)) (Φ : (Fin (w457948 l x) → ℂ) → B.P r),
    IsOpen Ω ∧ Convex ℝ Ω ∧ 0 ∈ Ω ∧ Φ 0 = x ∧ Φ '' Ω = v460018 l x ∧ AnalyticOnNhd ℂ (fun w => v811181 (Φ w)) Ω ∧
    (∀ w ∈ Ω, Function.Injective (fderiv ℂ (fun w => v811181 (Φ w)) w)) ∧
    ∃ (Ξ : Fin (w457948 l x) → w300491 (g + r)) (b : Fin (w457948 l x) → w295602 B.D.n ℂ), ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔
      (∃ k : w300491 (g + r), k.det ≠ 0 ∧ w810138.w073643 z.1 * k = w228282.w676138 x.1 * fromRows 1 (∑ i, w i • Ξ i)) ∧ B.D.co x.2 z.2 = ∑ i, w i • b i) ∧
  Module.finrank ℂ (v833398 (v460018 l x) x) = w457948 l x ∧ (∀ k, w496948 k x → v833398 (v460018 (l ⊓ k) x) x = v833398 (v460018 l x) x ⊓ v833398 (v460018 k x) x) ∧
  ∃ 𝒬 : Set (MvPolynomial (w228282.v297605 (g + r) ⊕ Fin B.D.n) ℂ), (∀ P ∈ 𝒬, ∀ z ∈ v460018 l x, eval (v811181 z) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (v811181 x + t • Δ) P) 0 = 0) → Δ ∈ v833398 (v460018 l x) x
def w093973 : Prop := w558999 fun _ r B => ∀ (κ : Type) [Fintype κ] (Ω : Set (κ → ℂ)) (β : (κ → ℂ) → B.P r) (𝒳 : Set (Set (B.P r))),
  IsOpen Ω → IsConnected Ω → AnalyticOnNhd ℂ (fun w => v811181 (β w)) Ω → β '' Ω ⊆ B.X r → 𝒳.Countable →
  (∀ Z ∈ 𝒳, ∃ l x, w496948 l x ∧ Z = v460018 l x) → (∃ w ∈ Ω, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ Z ∈ 𝒳, β '' Ω ⊆ Z
def w930873 : Prop := w558999 fun g r B => (∀ (l : B.L r) x, w496948 l x → ∃ N, w117227 l N) ∧ ∀ P a (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (B.L r),
  𝒩.Finite ∧ ∀ l x, v035323 P a c x → w117227 l N → (w668408 l x → l ∈ 𝒩) ∧ (w496948 l x → ∃ l' ∈ 𝒩, l'.1 ≤ l.1 ∧ l'.2 = l.2 ∧ w496948 l' x ∧
    w228282.v460018 l'.1 x.1 = w228282.v460018 l.1 x.1 ∧ ∀ 𝔲, w228282.v482476 g 𝔲 ≤ l.1 → w228282.v482476 g 𝔲 ≤ l'.1)
def w918717 : Prop := w558999 fun g r B => ∀ (E' : w063846) e' (h : w234091.w028215 (E := E') e') (l : B.L r) 𝔮 w271382 𝔲 w200115 t (x : B.P r) (x' : (B.up h).P r),
  w228282.v811615 𝔮 l.1 w271382 w200115 → w228282.v482476 g 𝔲 ≤ l.1 → w228282.w668408 𝔮 x.1 → w812906 l w271382 t x x' →
    w457948 (w240665 w200115 x') x' + w457948 (l ⊓ w240665 𝔲 x) x = w457948 (w240665 𝔲 x) x + Module.finrank ℚ w200115 ∧
    B.E.sd x'.2 + B.E.w457948 (l.2 ⊓ B.E.v804134 (B.v687841 x)) (B.v687841 x) = B.E.sd (B.v687841 x) ∧ ∀ x'', w812906 l w271382 t x x'' → x''.2 = x'.2
def w291254 : Prop := w558999 fun _ r B => ∀ (l : B.L r) x (k : w508236 B.D.n), w496948 l x → (∀ a, a ∈ k ↔ w234091.v780494 B.e 0 a ∈ l.2) →
  B.D.w496948 k x.2 ∧ w457948 l x ≤ w228282.w457948 l.1 x.1 + B.D.w457948 k x.2

def w512508 : Prop := w292993 fun g r M 𝔲 B _ _ θ => ∀ V (Z : w228282.w380327 g r M 𝔲) (x : ℂ → B.P r), w810138.F.v556251 (B.X r) (w357546 θ) V → w676963 x →
  (x 0).1 ∈ Z.v129527 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, w496948 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) → w890648 (1 + w457948 (l ⊓ w240665 𝔲 (x 0)) (x 0)) fun t => v811181 (x t)) →
    w810138.F.v383889 (B.X r) θ (v657442 M 𝔲) V (x 0)
def w955022 : Prop := w292993 fun _ r M 𝔲 B _ _ θ => ∀ V, w810138.F.v556251 (B.X r) (w357546 θ) V → ∀ p ∈ V,
  ¬ w810138.F.v383889 (B.X r) θ (v657442 M 𝔲) V p → w228282.w642562.w740649 𝔲 {T | (T, p.2) ∈ V} p.1
def w477166 : Prop := w558999 fun g r B => ∀ (M δ : ℕ) (κ β : Type) [Fintype κ] [Fintype β] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯 P a (c ε : ℝ),
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r)) (l : B.P r → B.L r)
    (f : β → MvPolynomial (w228282.w247873 g r M × κ) ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, v035323 P a c p ∧ w668408 (l p) p ∧ w117227 (l p) N ∧ ∀ k, eval (w228768 (w228282.co M) θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ v460018 (l p') p' ∧ ∃ x : ℂ → B.P r, w676963 x ∧ x 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (w228768 (w228282.co M) θ (x t)) (f k) = 0) ∧
      ∀ k, w496948 k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 k p) → w890648 (1 + w457948 (k ⊓ l p') p) fun t => v811181 (x t)

def w294480 (Q : ∀ (g r M : ℕ) (𝔲 : w228282.Sub r) (_ : w228282.v974137 g r M 𝔲) (B : w892357 g) (κ : Type) [Fintype κ], (w295602 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  w228282.w820043 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : w892357 g) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def w511574 : Prop := ∀ (A A' κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) 𝒯 w942810,
  w810138.F.v827334 X θ 𝒯 → w810138.F.v827334 X' θ' w942810 → (∃ w338561, w810138.F.v827334 (X ×ˢ X') (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) w338561) ∧
    ∀ (K : Subfield ℂ) (W : Set (A × A')), W ⊆ X ×ˢ X' → (w810138.F.v556251 (X ×ˢ X') (w704162 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) W ↔
      ∃ 𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ), (∀ f ∈ 𝓡, w228282.Over K f) ∧ ∀ p ∈ X, ∀ p' ∈ X', ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
        ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ' p')) f = 0) ↔ (p, p') ∈ W))
def w918180 : Prop := w294480 fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, w810138.F.v827334 (B.X r) (w228768 (w228282.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, w810138.F.v556251 (B.X r) (w704162 (w228768 𝒟.θ θ) K) W ↔
      w810138.F.v556251 (B.X r) (w704162 (w228768 (w228282.co M) θ) K) W ∧ ∀ x ∈ W, v460018 (w228282.v482476 g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, w228282.v857391 K (w228768 𝒟.θ θ x) ≤ w228282.v857391 K (w228768 (w228282.co M) θ x) ∧
      w228282.v857391 K (w228768 (w228282.co M) θ x) ≤ w228282.v857391 K (w228768 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (v460018 (w228282.v482476 g 𝔲, ⊥) x ⊆ w810138.F.v807956 (B.X r) (w228768 (w228282.co M) θ) K x →
        w228282.v857391 K (w228768 (w228282.co M) θ x) = w228282.v857391 K (w228768 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, w228282.w419489 γ → ∀ δ ∈ B.D.w499190 3, w810138.F.w003027 (B.X r) (w357546 (w228768 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = v481252 γ δ x
def w653414 : Prop := ∀ g, w810138.w143928 fun M => ∀ r (𝔩 : w810138.Lie (g + r)) T, w228282.w496948 𝔩 T →
  w810138.F.v556251 (w228282.w982834 g r) (w357546 (w228282.co M)) (w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 𝔩 T))
def w390167 : Prop := w558999 fun _ r B => ∀ M (l : B.L r) x, 0 < M → w496948 l x → ∀ K ⊆ B.X r, IsCompact K →
  {Z | (∃ γ ∈ w228282.w457624 _ r M, ∃ δ ∈ B.D.w499190 M, Z = v481252 γ δ '' v460018 l x) ∧ (Z ∩ K).Nonempty}.Finite ∧ IsClosed (v460018 l x ∩ K)
def w896972 : Prop := w294480 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, w496948 l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ v460018 l x, w228282.v857391 K (w228768 (w228282.co M) θ z) ≤ w457948 l x
def w062083 : Prop := w432984 → w436873 → w968803 → w918180 → w390167 → w896972 → w809032
def w882513 : Prop := w558999 fun g r B => ∀ M c 𝒯, w228282.w767388 g M c 𝒯 → ∀ (l : B.L r) x, w668408 l x →
  x ∈ closure {z ∈ v460018 l x | (∀ c₀ k, w228282.co M z.1 k / w228282.co M z.1 c₀ ∈ w340002) ∧ B.D.w296332 z.2}
def w823841 : Prop := ∀ (D : w063846) (C : D.v410370) M y, 0 < M → 3 ∣ M → D.w296332 y → ∀ i j, C.θ M y i / C.θ M y j ∈ w340002
def w988841 : Prop := w573373 → w432984 → w257035 → w436873 → w968803 → w093973 → w930873 → w282578 → w918180 → w809032 → w882513 → w823841 → ∀ S, w074711 S → w238545 S

def v033979 {g r : ℕ} (B B' : w892357 g) {E₂ : w063846} (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (𝔥 : w810138.Lie ((g + g) + (r + r))) (G : w508236 E₂.n)
    (x : B.P r) (x' : B'.P r) : Prop := w228282.w668408 𝔥 (w228282.w228578 x.1 x'.1) ∧ E₂.w668408 G (w234091.v780494 e₂ (B.v687841 x) (B'.v687841 x'))
def w616915 : Prop := ∀ g r (B B' : w892357 g) (B₂ : w892357 (g + g)) e (E₂ : w063846) e₂, w234091.w028215 (E := B₂.D) e → w234091.w028215 (E := E₂) e₂ →
  (∀ x ∈ B.X r, ∀ (k : B'.L r) x', w496948 k x' → ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (w228282.w228578 x.1 z.1, w234091.v780494 e x.2 z.2)
    w496948 k₂ (j x') ∧ v460018 k₂ (j x') = j '' v460018 k x' ∧ w457948 k₂ (j x') = w457948 k x') ∧ ∃ c : ℕ,
  ∀ G : w508236 E₂.n, ∃ U : w508236 B₂.E.n, (∀ N y, E₂.w496948 G y → E₂.v699124 G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.v699124 U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), w668408 (B := B₂) (𝔥, U) (w228282.w228578 x.1 x'.1, w234091.v780494 e x.2 x'.2) ↔ v033979 B B' e₂ 𝔥 G x x'
def w954978 : Prop := ∀ g, w810138.w143928 fun M => 3 ∣ M → ∀ r 𝔲 w036708 (𝒟 : w228282.v974137 g r M 𝔲) (w767104 : w228282.v974137 g r M w036708) (B B' : w892357 g) (E₂ : w063846) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : w295602 B.D.n ℝ → κ → ℂ) (θ' : w295602 B'.D.n ℝ → κ' → ℂ) 𝒯 w942810 (K : Subfield ℂ),
  w234091.w028215 (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' w942810 → w340002 ≤ K → (∀ y, B.D.w296332 y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.w296332 y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, w228282.w668408 𝔥 Y → ∃ T T', Y = w228282.w228578 T T' ∧
    ∀ Z ∈ w228282.v460018 (w228282.v482476 g 𝔲) T, ∀ Z' ∈ w228282.v460018 (w228282.v482476 g w036708) T', w228282.w668408 𝔥 (w228282.w228578 Z Z')) →
  w810138.F.v556251 (B.X r ×ˢ B'.X r) (w704162 (fun x (i : _ × _) => w228768 𝒟.θ θ x.1 i.1 * w228768 w767104.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ w059429 M {p.1}, ∃ z' ∈ w059429 M {p.2}, v033979 B B' e₂ 𝔥 G z z'}
def w608910 : Prop := w492672 → w432984 → w257035 → w436873 → w093973 → w282578 → w918180 → w809032 → w616915 → w512508 → w477166 → w663183 ∧ w054491

structure w529675 (g M : ℕ) where
  r : ℕ
  𝔲 : w228282.Sub r
  𝒟 : w228282.v974137 g r M 𝔲
  B : w892357 g
section
variable (S : w911996) {g M : ℕ} (a : w529675 g M)
abbrev w529675.θ := w228768 a.𝒟.θ ((S.C a.B.D).θ M)
def w529675.v413950 (c : ℕ) (p : a.B.P a.r) : Prop := w228282.w642562.w903345 a.𝔲 c p.1 ∨ H.v721114 a.B.D p.2 c
structure w417289 where
  𝒯 : Finset (Finset (Fin a.𝒟.n × Fin ((S.C a.B.D).r M)))
  ζ : ℂ
  model : w810138.F.v827334 (a.B.X a.r) (a.θ S) 𝒯
  spec : w810138.F.Spec (a.B.X a.r) (a.θ S) (w060384 M a.𝔲) (v657442 M a.𝔲) (w632472 M) ζ
  alg : IsAlgebraic ℚ ζ
  orbit : w810138.F.v347552 (a.B.X a.r) (a.θ S) (v657442 M a.𝔲) (w632472 M)
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → w810138.F.v556251 (a.B.X a.r) (w704162 (a.θ S) K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    w810138.F.w047238 K d (a.θ S p) → ¬ w810138.F.v383889 (a.B.X a.r) (a.θ S) (v657442 M a.𝔲) V p → w632472 M (v657442 M a.𝔲 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : _), (∀ t ∈ K, σ t = t) ∧ w810138.F.v089376 (a.B.X a.r) (a.θ S) σ p p' ∧ a.v413950 c p'
variable {S a}
def w417289.v657442 (f : w417289 S a) : w014075 := ⟨_, _, _, _, _, _, _, _, _, a.v413950, f.model, f.spec, f.alg, f.orbit, f.arith⟩
end
def w558847 (Q : ∀ (S : w911996) (g M : ℕ), (∀ a : w529675 g M, w417289 S a) → w529675 g M → Prop) : Prop :=
  ∀ (S : w911996) g, w810138.w143928 fun M => 3 ∣ M → ∀ f a, Q S g M f a
def w282450 : Prop := w558847 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, w496948 l x₀ → w228282.v482476 g a.𝔲 ≤ l.1 →
  ∃ 𝔮 w271382 w200115 w056375 t, ∃ (E' : w063846), ∃ e', ∃ h : w234091.w028215 (E := E') e', w228282.v811615 𝔮 l.1 w271382 w200115 ∧
    (∀ x, w496948 l x → w228282.w668408 𝔮 x.1 ∧ w457948 l x = w457948 l x₀ ∧ ∃ x', w812906 l w271382 t x x') ∧
    ∃ R : (f a).v657442.v667774 (f ⟨a.r, w200115, w056375, a.B.up h⟩).v657442, R.lam + Module.finrank ℚ a.𝔲 = w457948 l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ w059429 M {p}, ∃ x' ∈ w059429 (B := a.B.up h) M {p'}, w812906 l w271382 t x x'
def w345204 : Prop := w558847 fun _ _ _ f a => w166946 (fun a => (f a).v657442) a
def w772917 : Prop := w558847 fun _ _ _ f a => w642562 (fun a => (f a).v657442) a
def w678440 : Prop := w558847 fun _ _ _ f a => w446238 (fun a => (f a).v657442) a
def w176406 : Prop := w292993 fun _ r M 𝔲 B _ _ θ => w810138.F.w755641 (B.X r) (w357546 θ) (w930344 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  w810138.F.w989219 (B.X r) (w357546 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, w810138.F.v556251 (B.X r) (w357546 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def w494019 : Prop := w432984 → w436873 → w918717 → w809032 → w176406 → w142869 → w282450 → w345204
def w832181 : Prop := w573373 → w432984 → w257035 → w436873 → w930873 → w918717 → w809032 → (∀ S, w074711 S) → w282450 → w772917
def w560904 : Prop := w436873 → w511574 → w918180 → w809032 → w678440
def w539178 : Prop := w811879 → w160539 → w345204 → w772917 → w678440 → w458981
end w175273
