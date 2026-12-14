import P.M97678
import P.M89191
import P.M62117

set_option autoImplicit false
noncomputable section
namespace w399838.w891328
open w581521 w581521.w063846 MvPolynomial Filter Topology
open w810138 (w478944)
open w909238 (w915899)
open v568754 (w403676 w654877)

section
variable {κ μ : Type} [Fintype μ] {N : ℕ} (Φ : MvPolynomial (κ ⊕ Option μ) ℂ)
def ev (x : κ → ℂ) (t₀ : ℂ) (t : μ → ℂ) : ℂ := eval (Sum.elim x fun o => o.elim t₀ t) Φ
def w682678 (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ t₀ t, ev Φ x t₀ t = ∏ q, (t₀ - t ⬝ᵥ u q)
def w284578 (j : ℕ) (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ s : ℂ, s ≠ 0 → w682678 Φ (s • x) (s ^ j • u)
variable (D : w063846) (M k : ℕ) (u : w295602 D.n ℝ → Fin N → μ → ℂ)
def w737117 (γ : w473129 D.n) (q q' : Fin N) : Prop := ∀ y ∈ D.X, u (v089970 γ y) q = D.w825404 (w964983.v930430 D γ) y ^ k • u y q'
def w681938 : Prop := (∀ q a, (u · q a) ∈ D.w414667) ∧ ∀ γ ∈ D.w499190 M, ∃ e : Equiv.Perm (Fin N), ∀ q, w737117 D k u γ q (e q)
def w775528 (Γ : Subgroup (w473129 D.n)) (o : Fin N) : Prop := w681938 D M k u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ Γ ≤ D.w499190 M ∧
  (∀ γ ∈ D.w499190 M, γ ∈ Γ ↔ w737117 D k u γ o o) ∧ ∀ q, ∃ γ ∈ D.w499190 M, w737117 D k u γ o q
variable [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) (j : ℕ)
def w878349 : Prop := (∀ y ∈ D.X, w284578 Φ j (θ y) (u y)) ∧ ∃ C : ℝ, ∀ y ∈ D.X, ‖u y‖ ≤ C * ‖θ y‖ ^ j
end
def w011396 {κ μ : Type} (𝒯 : Finset (Finset κ)) (j : ℕ) (x : κ → ℂ) (v : μ → ℂ) (c : {p : κ // {p} ∈ 𝒯} × (κ ⊕ μ)) : ℂ :=
  c.2.elim (fun i => x c.1 ^ j * x i) fun a => x c.1 * v a
section
variable (D : w063846) (Γ : Subgroup (w473129 D.n)) (w : ℕ) {ι : Type} [Fintype ι] (Z : w295602 D.n ℝ → ι → ℂ)
def w799124 : Prop := ∀ i φ, φ ∈ D.w414667 → w403676 D Γ (w * i) φ → ∀ x ∈ D.X, ∃ (e : ℕ) (P Q : MvPolynomial ι ℂ), P.IsHomogeneous (e + i) ∧
  Q.IsHomogeneous e ∧ eval (Z x) Q ≠ 0 ∧ ∀ y ∈ D.X, φ y * eval (Z y) Q = eval (Z y) P
structure w682062 (b : ℕ) : Prop where
  w357546 : ∀ i, D.w750543 (Z · i) ∧ w403676 D Γ w (Z · i) ∧ w964983.w488775 D w (Z · i)
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, w478944 (Z x) (Z y) → ∃ γ ∈ Γ, y = v089970 γ x
  w373349 : ∃ S : Set ι, (∀ y ∈ D.X, ∃ p ∈ S, Z y p ≠ 0) ∧ ∀ z : ι → ℂ, (∃ p ∈ S, z p ≠ 0) →
    (∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (Z y) P = 0) → eval z P = 0) → z ∈ w915899 D.X Z
  w685942 : w671894 b (· ∈ w915899 D.X Z)
end
def w671555 (P : ∀ (D : w063846) (_ _ r : ℕ), (w295602 D.n ℝ → Fin r → ℂ) → Finset (Finset (Fin r)) → Prop) : Prop :=
  ∀ (D : w063846) M k r θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → w654877 D M θ k → P D M k r θ 𝒯
def Pair {n : ℕ} (L : w148367 n) (J : Fin n → ℝ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r r' : ℕ) (Θ : Fin r' → w196953 L J → ℂ) (θ : Fin r → w196953 L J → ℂ) (g : Fin r → Fin r') (ζ : ℂ) (Z : (Fin n → ℝ) → Fin r' → ℂ),
    g.Injective ∧ w620157 L J Θ Λ R ζ ∧ v827334 L J θ M R ζ ∧
      ∀ y ∈ v202846 L J, v439092 L J Θ {y} = w915899 {y} Z ∧ v439092 L J θ {y} = w915899 {y} fun x => Z x ∘ g

def w435188 : Prop := w671555 fun D M k r _ _ => ∀ Γ ≤ D.w499190 M, ∀ b w, w524132 b → D.n ≤ b → r ≤ b → k ≤ b → A 1 b ≤ w → ∀ y ∈ D.X,
  ∃ f ∈ D.w414667, w403676 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.w499190 M, β ∉ Γ → f (v089970 β y) = 0
def w500266 : Prop := ∀ (D : w063846) M w d, ∀ Γ ≤ D.w499190 M, 3 ∣ M → Γ.relIndex (D.w499190 M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, w926680.w380327 D Γ 1 w (f · i)) → w561525.w670450 D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.w414667, w403676 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.w499190 M, β ∉ Γ → f (v089970 β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.w499190 M)) → Fin m → ℂ), ∃ o, w775528 D M w u Γ o
def w190434 : Prop := ∀ (D : w063846) M k (κ μ : Type) [Fintype μ] (θ : _ → κ → ℂ) j N (u : _ → Fin N → μ → ℂ), w654877 D M θ k → w681938 D M (k * j) u →
  ∃ Φ : MvPolynomial (κ ⊕ Option μ) ℂ, Φ.totalDegree ≤ N * (j + 1) ∧ ∀ y ∈ D.X, w284578 Φ j (θ y) (u y)
def w951829 : Prop := ∀ (κ μ : Type) [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) x (u : Fin N → μ → ℂ), w682678 Φ x u →
  (∀ v, (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = u q) ∧ (u.Injective → (∃ t, Function.Injective fun q => t ⬝ᵥ u q) ∧
    ∀ u' : Fin N → μ → ℂ, w682678 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e) ∧ ∀ t q,
      ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t = ∏ q' ∈ Finset.univ.erase q, (t ⬝ᵥ u q - t ⬝ᵥ u q') ∧
        ∀ a, ev (pderiv (.inr (some a)) Φ) x (t ⬝ᵥ u q) t = -(u q a * ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t)
def w025473 : Prop := ∀ e (κ μ : Type) [Fintype κ] [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (x : (Fin e → ℂ) → κ → ℂ) w u₀,
  AnalyticAt ℂ x w → w682678 Φ (x w) u₀ → u₀.Injective → (∀ᶠ v in 𝓝 w, ∃ u : Fin N → μ → ℂ, w682678 Φ (x v) u) →
    ∃ u : _ → Fin N → μ → ℂ, AnalyticAt ℂ u w ∧ u w = u₀ ∧ ∀ᶠ v in 𝓝 w, w682678 Φ (x v) (u v)
def w776300 : Prop := ∀ e (σ I : Type) [Fintype σ] [Finite I] [Nonempty I] (Ω : Set (Fin e → ℂ)) (S : (Fin e → ℂ) → Set (σ → ℂ)), IsOpen Ω →
  Convex ℝ Ω → (∀ w ∈ Ω, ∃ g : I → (Fin e → ℂ) → σ → ℂ, (∀ i, AnalyticAt ℂ (g i) w) ∧ (Function.Injective fun i => g i w) ∧
    ∀ᶠ v in 𝓝 w, S v = Set.range (g · v)) → ∃ g, AnalyticOnNhd ℂ g Ω ∧ ∀ v ∈ Ω, g v ∈ S v
def w972990 : Prop := ∀ (D : w063846) M k (κ μ : Type) [Fintype κ] [Fintype μ] (θ : _ → κ → ℂ) j N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ),
  (∀ i, D.w387038 M k (θ · i)) → (∀ y ∈ D.X, θ y ≠ 0 ∧ ∃ u : Fin N → μ → ℂ, u.Injective ∧ w284578 Φ j (θ y) u) →
    ∃ u : _ → Fin N → μ → ℂ, w681938 D M (k * j) u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ w878349 Φ D u θ j
def w470326 : Prop := ∀ (σ : Type) [Fintype σ] R t (S : (σ → ℂ) → Prop) (E : (σ → ℂ) × (σ → ℂ) → Prop), w524132 R → Fintype.card σ ≤ R → t ≤ R →
  w671894 R S → w671894 R E → (∀ a : Fin (t + 1) → σ → ℂ, (∀ i, S (a i)) → ∃ i l, i ≠ l ∧ E (a i, a l)) →
    ∀ a, S a → ∃ a', S a' ∧ w436018 ℂ (A 9 R) a' ∧ (E (a, a') ∨ E (a', a))
def w915041 : Prop := w671555 fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, w524132 b → D.n + r + j + N + m ≤ b → w317122 D M b →
  w671894 b (· ∈ w915899 D.X θ) → w775528 D M (k * j) u Γ o → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o', v071449 (A 20 b) Φ ∧ w775528 D M (k * j) u' Γ o' ∧ w878349 Φ D u' θ j
def w780759 : Prop := w671555 fun D M k r θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, 0 < j → w524132 b →
  r + j + m ≤ b → w671894 b (· ∈ w915899 D.X θ) → v071449 b Φ → w775528 D M (k * j) u Γ o → w878349 Φ D u θ j →
    w682062 D Γ (k * (j + 1)) (fun y => w011396 𝒯 j (θ y) (u y o)) (A 1 b)
def w672629 : Prop := w671555 fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → w775528 D M (k * j) u Γ o →
  w799124 D Γ (k * (j + 1)) fun y => w011396 𝒯 j (θ y) (u y o)
def w730581 : Prop := ∀ b, w524132 b → ∃ ζ, ∀ (D : w063846), ∀ Γ ≤ D.w499190 1, ∀ w (ι : Type) [Fintype ι] (Z : _ → ι → ℂ) r (e : Fin r ≃ ι), 0 < w →
  w + r ≤ b → w682062 D Γ w Z b → w799124 D Γ w Z → ∃ Θ : Fin r → w196953 D.L D.y₀ → ℂ, w620157 D.L D.y₀ Θ Γ (A 20 b) ζ ∧
    ∀ y ∈ D.X, v439092 D.L D.y₀ Θ {y} = w915899 {y} fun x => Z x ∘ e
def w602770 : Prop := ∀ n (L : w148367 n) J r (θ : Fin r → w196953 L J → ℂ) Λ R ζ Γ V, w620157 L J θ Λ R ζ → Λ ≤ Γ → v556251 L J Γ V →
  ∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), v715206 D K ∧ ζ ∈ K ∧ w651722 L J θ K δ V
def w188776 : Prop := v783589 fun L J M s => ∀ Γ, v185394 L J Γ s → Pair L J (Γ ⊓ w499190 L J M) M (w927159 s)
def w991711 : Prop := w435188 → w500266 → w915041 → w780759 → w672629 → w730581 → ∀ F, w290201 F → w561525.w866334 F → w188776
def w383877 : Prop := w602770 → w188776 → w057328 → w420992

end w399838.w891328
