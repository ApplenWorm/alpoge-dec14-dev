import P.M35247
import P.M03930

set_option autoImplicit false
noncomputable section
namespace w399838.w561525
open w581521 w581521.w063846 Matrix MvPolynomial Filter Topology
open w810138 (w478944)
open W (v426578 w039537 w921278 v200799 v658437)
open w926680 (w380327 w816164)

def w430761 {Y κ : Type} (X : Set Y) (s : Y → κ → ℂ) (p : κ → ℂ) : Prop :=
  ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (s y) P = 0) → eval p P = 0
def w407988 (D : w063846) {κ : Type} [Fintype κ] (M w : ℕ) (s : w295602 D.n ℝ → κ → ℂ) : Prop := (∀ i, D.w387038 M w (s · i)) ∧
  ∀ k f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖s y‖ ^ k
def v458770 {κ κ' : Type} (a : κ → ℂ) (b c : κ' → ℂ) (i : κ × κ' × κ') : ℂ := a i.1 * (b i.2.1 * c i.2.2)
def w270881 : Prop := ∀ (D : w063846) M w (κ : Type) [Fintype κ] (s : w295602 D.n ℝ → κ → ℂ), 0 < M → 3 ∣ M → 0 < w → w407988 D M w s →
  (∀ y ∈ D.X, s y ≠ 0) ∧ (∃ L : Matrix (Fin (v426578 D + 1)) κ ℂ, v658437 D.X fun y => L *ᵥ s y) ∧ ∀ (a p : κ → ℂ) (ε : ℝ), ∀ K ⊆ D.X, IsCompact K →
    (∀ x ∈ D.X \ w059429 (D.w499190 M) K, ‖a ⬝ᵥ s x‖ ≤ ε * ‖s x‖) → w430761 D.X s p → ε * ‖p‖ < ‖a ⬝ᵥ p‖ → ∃ x ∈ K, w478944 (s x) p
def w324384 : Prop := w006228 → w632733.w050716 → w632733.w363655 → w569026.w219593 → w270881
def w577989 : Prop := ∀ (D : w063846) k (κ : Type) [Fintype κ] (u : w295602 D.n ℝ → κ → ℂ), w806956 D k u → (∀ y ∈ D.X, u y ≠ 0) ∧
  ∀ Γ Y j f, w816164 D Γ Y → w380327 D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
def w312825 : Prop := w006228 → w569026.w219593 → w577989
def w447711 : Prop := ∀ (Y κ : Type) [Fintype κ] (S : Set Y) (s : Y → κ → ℂ) d R, w524132 R → Fintype.card κ ≤ R → d ≤ R → (∀ y ∈ S, w119390 R (s y)) →
  w671894 (A 1 R) fun p : κ → ℂ => ∀ j ≤ d, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → (∀ y ∈ S, eval (s y) P = 0) → eval p P = 0
def w177890 : Prop := ∀ (D : w063846) Γ k (κ : Type) [Fintype κ] (s : w295602 D.n ℝ → κ → ℂ) Δ d R, ∀ S ⊆ D.X, w524132 R → Fintype.card κ ≤ R → d ≤ R →
  Δ * (k + 1) ^ v426578 D * (v426578 D + 1) ^ v426578 D ≤ d → (∀ i, w380327 D Γ 1 k (s · i)) →
  (∀ k n (f : _ → Fin n → ℂ), (∀ i, w380327 D Γ 1 k (f · i)) → w670450 D f → n ≤ Δ * (k + 1) ^ v426578 D) →
  (∃ L : Matrix (Fin (v426578 D + 1)) κ ℂ, v658437 D.X fun y => L *ᵥ s y) → (∀ y ∈ S, w119390 R (s y)) →
  (∀ j ≤ d, ∀ f, w380327 D Γ 1 (k * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) → w671894 (A 1 R) (w430761 D.X s)
def w849206 : Prop := w632733.w363655 → w446624 → w177890
def w112420 : Prop := ∀ (D : w063846) α N, D.v463352 D α → w921278 N α → w921278 N α⁻¹ → ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ M k f, D.w387038 M k f → (D.w387038 (M * q) k fun y => j y ^ k * f (w039537 α y)) ∧ ∃ g, D.w387038 (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (w039537 α y)
def w381401 : Prop := w926680.w738794 → w926680.w975152 → w112420
def w978735 : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.w499190 3, p.2 = v089970 γ p.1 → γ = 1
def w356350 : Prop := Lie.w725101 → w978735
def w437210 : Prop := ∀ (D : w063846) M w r (z z' : _ → Fin r → ℂ) Δ M₁ w₁ r₁ (z₁ : _ → Fin r₁ → ℂ) Δ₁ α, ∀ y ∈ D.X, v200799 D M w z Δ →
  v200799 D M₁ w₁ z₁ Δ₁ → w625294 D y α → M ∣ M₁ → w407988 D M₁ w z' → (∀ x ∈ D.X, w478944 (z (w039537 α x)) (z' x)) →
  w407988 D M₁ (w₁ + (w + w)) (fun x => v458770 (z₁ x) (z x) (z' x)) ∧ ∀ p₁ p, w478944 (z₁ y) p₁ → w478944 (z y) p → ∀ᶠ q in 𝓝 (p₁, p),
    w430761 D.X (fun x => v458770 (z₁ x) (z x) (z' x)) (v458770 q.1 q.2 q.2) → w478944 (z₁ y) q.1 ∧ w478944 (z y) q.2
def w383473 : Prop := w632733.w363655 → w926680.v508713 → w270881 → w978735 → w437210
def w831670 : Prop := w810138.F.w781405 → w926680.v508713 → w412022 (A 20)
def w164137 : Prop := w632733.w363655 → w926680.v508713 → w007594 → w919074 → w270881 → w177890 → w112420 → w437210 → w412022 (A 20) → ∀ F, w265480 F → w224932 F

end w399838.w561525
