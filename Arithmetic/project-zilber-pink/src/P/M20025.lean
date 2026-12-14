import P.M36900
import P.M44486
import P.M53575

set_option autoImplicit false
noncomputable section
namespace w581521.w873567
open Matrix MvPolynomial Classical
open w692049 (v166931 w277309 w962158 Eqv)
open W (w039537 w748115 v699051 v200799 w381933 w289150 w053045 v778588 v592540 v426578 v413262 v441415)
open w209888 (w271790 w212964 w816164 w518530 v523025)

section
variable (D : w063846) (M w : ℕ)
abbrev w771072 := Fin (v426578 D + 1)
def w850611 (s : w295602 D.n ℝ → w771072 D → ℂ) (𝔇 : MvPolynomial (w771072 D) ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) (h : w295602 D.n ℝ → ℂ) : Prop := w053045 D β ∧
  (∃ m, D.w387038 M m h ∧ m + (w * (v426578 D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * v778588 D β s y
def hat (k : ℕ) (f : w295602 D.n ℝ → ℂ) : D.X × ℂ → ℂ := fun p => p.2 ^ k * f p.1
def w682062 : Subalgebra ℂ (D.X × ℂ → ℂ) := Algebra.adjoin ℂ {g | ∃ k f, D.w387038 M (w * k) f ∧ g = hat D k f}
variable {D}
def w541248 (Γ : Subgroup (w473129 D.n)) (k : ℕ) : Submodule ℂ (w682062 D M w) := .span ℂ {r | ∃ f, w212964 D Γ (w * k) f ∧ r.1 = hat D k f}
variable {M w}
def w133477 (y : D.X) (t : ℂ) : w682062 D M w →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ (y, t)).comp (w682062 D M w).val
def v688623 (r : w682062 D M w) (y : w295602 D.n ℝ) : ℂ := if h : y ∈ D.X then r.1 (⟨y, h⟩, 1) else 0
def w363707 (y : D.X) (j : ℕ) : Ideal (w682062 D M w) := .span {r | v166931 D (v688623 r) y j}
def w059037 (β : Fin (v426578 D) → w295602 D.n ℂ) (s : w295602 D.n ℝ → w771072 D → ℂ) (i : w771072 D) (k : ℕ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : ℂ :=
  ((Matrix.of fun j => (Fin.cons (s y j) fun a => v592540 D (β a) (s · j) y : w771072 D → ℂ)).updateRow i
    (Fin.cons (k * f y) fun a => v592540 D (β a) f y)).det
end
variable (S : w911996)
structure w151962 (D : w063846) (Γ : Subgroup (w473129 D.n)) (M w : ℕ) (Ξ : Finset (w295602 D.n ℝ)) (Y : ℝ) (s : w295602 D.n ℝ → w771072 D → ℂ)
    (𝔇 : MvPolynomial (w771072 D) ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) (h : w295602 D.n ℝ → ℂ) : Prop where
  emb : ∃ (r Δ : ℕ) (z : _ → Fin r → ℂ), Δ ≤ Y ∧ v200799 D 3 w z Δ ∧ w381933 D 3 w ((S.C D).θ 3) z ∧ w289150 D z Ξ Y s 𝔇
  w325679 : w850611 D 3 w s 𝔇 β h
  w499190 : w816164 D Γ M ∧ Real.log M ≤ Y ∧ 2 ≤ Y ∧ ↑Ξ ⊆ D.X ∧ ∃ b ∈ Ξ, v413262 Y (s b)
def w407988 {D : w063846} {M w : ℕ} (s : w295602 D.n ℝ → w771072 D → ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) (h : w295602 D.n ℝ → ℂ) (x : w771072 D → w682062 D M w)
    (δ : w771072 D → Derivation ℂ (w682062 D M w) (w682062 D M w)) : Prop := ∀ i, (x i).1 = hat D 1 (s · i) ∧
  ∀ k, ∀ r ∈ w541248 M w (D.w499190 M) k, ∀ y ∈ D.X, v688623 (δ i r) y = h y * w059037 β s i k (v688623 r) y
def w497402 (P : ℕ → ∀ (D : w063846) (_ : Subgroup (w473129 D.n)) (M w : ℕ), ℝ → MvPolynomial (w771072 D) ℂ → (w771072 D → w682062 D M w) →
    (w771072 D → Derivation ℂ (w682062 D M w) (w682062 D M w)) → Prop) : Prop := ∀ n, ∃ c, ∀ (D : w063846) Γ M w Ξ Y s 𝔇 β h x δ, D.n ≤ n →
  w151962 S D Γ M w Ξ Y s 𝔇 β h → w407988 s β h x δ → w283858 (w541248 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) → P c D Γ M w Y 𝔇 x δ

def w343185 : Prop := ∀ (D : w063846) M w, IsDomain (w682062 D M w) ∧ (∀ r : w682062 D M w, v688623 r ∈ D.w414667) ∧ ⨆ k, w541248 M w (D.w499190 M) k = ⊤ ∧
  (∀ (s : Finset ℕ) (v : ℕ → w682062 D M w), (∀ k, v k ∈ w541248 M w (D.w499190 M) k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0) ∧
  ∀ Γ ≤ D.w499190 3, ∀ k r, r ∈ w541248 M w Γ k ↔ w212964 D Γ (w * k) (v688623 r) ∧ r.1 = hat D k (v688623 r)
def w630782 : Prop := ∀ (D : w063846) β, w053045 D β → (∀ a f g (c : ℂ), D.w750543 f → D.w750543 g → D.w750543 (v592540 D (β a) f) ∧ ∀ y ∈ D.X,
    v592540 D (β a) (f * g) y = f y * v592540 D (β a) g y + g y * v592540 D (β a) f y ∧ ∀ u, Set.EqOn u (c • f + g) D.X →
      v592540 D (β a) u y = c * v592540 D (β a) f y + v592540 D (β a) g y) ∧ ∀ Γ ≤ D.w499190 3, ∀ w k s f i, (∀ j, w212964 D Γ w (s · j)) →
    w212964 D Γ (w * k) f → w212964 D Γ (w * (k + v426578 D) + 1) (w059037 β s i k f)
def w290664 : Prop := ∀ (D : w063846) Γ M w Ξ Y s 𝔇 β h, w151962 S D Γ M w Ξ Y s 𝔇 β h →
  ∃ x δ, w407988 s β h x δ ∧ w283858 (w541248 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1)
def w079843 : Prop := ∀ D : w063846, (∀ β f, w053045 D β → D.w750543 f → ∀ y ∈ D.X, v166931 D f y 0 ∧ ∀ j,
    v166931 D f y (j + 1) ↔ f y = 0 ∧ ∀ a, v166931 D (v592540 D (β a) f) y j) ∧ (∀ f, D.w750543 f → ∀ y ∈ D.X, (∀ j, v166931 D f y j) → ∀ x ∈ D.X, f x = 0) ∧
  ∀ Γ ≤ D.w499190 3, ∀ k f, w212964 D Γ k f → ∀ γ ∈ Γ, ∀ y ∈ D.X, ∀ j, v166931 D f (v089970 γ y) j ↔ v166931 D f y j
def w928133 : Prop := w497402 S fun _ D Γ M w _ 𝔇 x δ => w632181 (w541248 M w Γ) x δ 𝔇 w133477 w363707 ∧ ∀ (r : w682062 D M w) y j, r ∈ w363707 y j ↔ v166931 D (v688623 r) y j
def w856818 : Prop := w497402 S fun _ D Γ M w _ 𝔇 x δ => ∀ U y₀, D.w496948 U y₀ → (∃ y ∈ D.v460018 U y₀, v688623 (aeval x 𝔇) y ≠ 0) →
  ∃ J : Finset (w771072 D), J.card + D.w457948 U y₀ ≤ v426578 D ∧ ∀ k, ∀ g ∈ w541248 M w Γ k, (∀ y ∈ D.v460018 U y₀, v688623 g y = 0 ∧ ∀ i ∈ J, v688623 (δ i g) y = 0) →
    ∀ i, ∀ y ∈ D.v460018 U y₀, v688623 (δ i g) y = 0
def w214240 : Prop := w497402 S fun c D Γ M w Y _ x _ => ∃ Δ : ℕ, Δ ≤ Y ^ c ∧ w366016 (w541248 M w Γ) x Δ (Δ * M ^ D.n ^ 2)
def w350496 : Prop := w497402 S fun _ _ Γ M w _ _ x _ => ∃ q, 0 < q ∧ ∀ k, q ∣ k →
  w541248 M w Γ k ≤ Submodule.span ℂ {r ∈ w541248 M w Γ k | w779882 x v005914 r}
def w064892 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : w063846) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → w151962 S D Γ M w Ξ Y s 𝔇 β h → ∀ w962642 ⊆ Ξ, ∀ d : ℕ, v523025 D Γ w962642 d →
  ∀ k j : ℕ, ∃ (ρ : ℕ) (Λ : w682062 D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d * (k + j + 1) ^ v426578 D * Y ^ c ∧
    ∀ r ∈ w541248 M w Γ k, Λ r = 0 → ∀ b ∈ w962642, v166931 D (v688623 r) b j

def w098713 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : w063846) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → w151962 S D Γ M w Ξ Y s 𝔇 β h → ∀ w962642 ⊆ Ξ,
  ∀ (w801444 : Finset (w295602 D.n ℝ)) (d Z R m k₀ : ℕ), (∀ b ∈ w962642, v413262 Y (s b)) → v523025 D Γ w962642 d → d * (Y + Z + m) ^ c < R → ∃ k : ℕ, k₀ < k ∧ ∃ F,
    w212964 D Γ (w * k) F ∧ (∀ b ∈ w962642, v166931 D F b (m * k)) ∧
    (∀ w264715 : Finset _, ↑w264715 ⊆ w059429 Γ w801444 → R ≤ w264715.card → w518530 D Γ Z w264715 → ∃ b ∈ w264715, ¬ v166931 D F b (w * k)) ∧
    (∀ j : ℕ, ∀ T ⊆ Ξ, (∀ b ∈ T, ¬ v166931 D F b j) → ∃ (k' : ℕ) (G : _), k' ≤ (k + j) * Y ∧ w212964 D Γ (w * k') G ∧
      v441415 D.X ((k + j) * Y ^ c) k' G s ∧ (∀ b ∈ T, G b ≠ 0) ∧ ∀ y ∈ D.X, ∀ i, v166931 D F y (i + j) → v166931 D G y i) ∧
    ((∃ y ∈ D.X, F y ≠ 0) → ∃ (j : ℕ) (G : _), j ≤ (Y * M) ^ c ∧ D.w387038 3 j G ∧ (∃ y ∈ D.X, G y ≠ 0) ∧
      ∀ b ∈ Ξ, v166931 D F b k → G b = 0)
def w619531 : Prop := w705646 → w380701 → w991356 → w820545 → w230998 → w688463 → w343185 → w290664 S → w079843 → w928133 S → w214240 S → w350496 S → w064892 S → w612598.w644116 → w098713 S
def w653093 : Prop := ∀ (D₀ D : w063846) n X Γ M (A : Finset (w271790 D₀ D)), v699051 D₀ → w209888.w460300 Γ M A n X → ∀ α ∈ A,
  (∀ γ₀ ∈ D₀.w499190 (M ^ 3), ∃ γ ∈ D.w499190 M, α * w277309 γ₀.1 = w277309 γ.1 * α) ∧
    ∀ p E, p.Prime → M.Coprime p → ∀ g₀ ∈ w612598.w056596 D₀ p E (M ^ 3), ∃ g ∈ w612598.w056596 D p E M, α * g₀ = g * α
def w265044 : Prop := ∀ D₀, w926680.v782114 D₀ → w612598.w851393 (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), v699051 D → D.n ≤ n → w748115 D₀ D ι X X →
  ∃ (r w : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ), v200799 D 3 w z ((X + 2) ^ c) ∧ w381933 D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇 β h, w289150 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ w850611 D 3 w s 𝔇 β h) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, w748115 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      w612598.w497977 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def w720849 : Prop := w265044 S → w098713 S → w653093 → w079843 → w612598.w116636 → w612598.w404823 S → w612598.w447711 → w926680.w727806 → w209888.w448263 S
def w519910 : Prop := w265044 S → w098713 S → w653093 → w079843 → w612598.w116636 → w612598.w404823 S → w612598.w447711 → w926680.w727806 → w209888.w399240 → w209888.w945429 S

end w581521.w873567
