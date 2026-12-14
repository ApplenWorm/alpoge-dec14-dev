import P.M71329

set_option autoImplicit false
noncomputable section
namespace w399838.U
open w581521 w581521.w063846 Matrix MvPolynomial
open w299695 (w981314 w042895)
open w056784 (w992178)
open w810138.F (w357546)

section
variable {D E : w063846} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n) {κ : Type}
def w283160 {R : Type} (p : Fin j → w295602 D.n R) : w295602 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def w353565 : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (w283160 e x) *ᵥ w283160 e y = w283160 e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, w283160 e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = w283160 e fun _ => D.y₀
def v458770 (θ : w295602 D.n ℝ → κ → ℂ) (z : w295602 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
variable (D) (θ : w295602 D.n ℝ → κ → ℂ)
abbrev w734571 (W : Set (w295602 D.n ℝ)) : Prop := w810138.F.w989219 D.X (w357546 θ) W
abbrev w293545 (W : Set (w295602 D.n ℝ)) : ℕ := w810138.F.dim D.X (w357546 θ) W
abbrev w309973 (W : Set (w295602 D.n ℝ)) : ℤ := w810138.F.w316019 D.X (w357546 θ) D.w060384 W
def w547341 (d : ℕ) (V : Set (w295602 D.n ℝ)) : Prop := ∃ Θ : MvPolynomial κ ℂ, w042895 Set.univ d Θ ∧
  (∃ y ∈ V, eval (θ y) Θ ≠ 0) ∧ ∀ W, w734571 D θ W → W ⊆ V → w309973 D θ W < w309973 D θ V → ∀ y ∈ W, eval (θ y) Θ = 0
def w387379 (f : ℕ → ℕ) : Prop := ∀ d V, w734571 D θ V → w992178 θ (w293545 D θ V) d V → w547341 D θ (f d) V
end
def w276576 : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
def v665522 (n d : ℕ) : ℕ := n * (d + 1) ^ (n + 1)
def w535948 (P : ∀ (D E : w063846) (j : ℕ) (_ : Fin j × Fin D.n ≃ Fin E.n) (_ : D.v410370), Prop) : Prop :=
  ∀ D E j e C, w353565 e → P D E j e C

def w101355 : Prop := ∀ (D : w063846) j, ∃ (E : w063846) (e : Fin j × Fin D.n ≃ Fin E.n), w353565 e ∧ ∀ R, w224615 D R → j ≤ R → w224615 E (R * R)
def w280213 : Prop := w535948 fun D E _ e C => (∃ 𝒯, w810138.F.v827334 E.X (v458770 e (C.θ 3)) 𝒯) ∧ w810138.F.w174506 (v458770 e (C.θ 3)) w810138.F.w340002 E.X ∧
  (∀ W, w234091.w056596 E 3 W ↔ w810138.F.v556251 E.X (w357546 (v458770 e (C.θ 3))) W) ∧
  ∀ p q, w283160 e q ∈ w059429 (E.w499190 3) {w283160 e p} ↔ ∀ i, q i ∈ w059429 (D.w499190 3) {p i}
def w335341 : Prop := w535948 fun D E j e _ => ∀ U y₀ (p : Fin j → w295602 D.n ℝ), D.w496948 U y₀ → (∀ i, p i ∈ D.v460018 U y₀) →
  E.sd (w283160 e p) ≤ D.n + ∑ i, Module.finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.v804134 (p i)) (p i))
def w687506 : Prop := w535948 fun D E j e C => ∀ V (p : Fin j → w295602 D.n ℝ) (k : ℕ), w734571 D (C.θ 3) V → (∀ i, p i ∈ V) →
  (∀ U y, D.w496948 U y → V ⊆ w059429 (D.w499190 3) (D.v460018 U y) → k ≤ D.w457948 U y) →
  (∀ q : Fin j → w295602 D.n ℝ, (∀ i, q i ∈ V) → w283160 e q ∈ E.w245002 (w283160 e p)) → j * k ≤ E.sd (w283160 e p)
def w802107 : Prop := w535948 fun D E j e C => ∀ (W : Fin j → Set (w295602 D.n ℝ)) (K : Subfield ℂ), Countable K → IsAlgClosed K →
  (∀ i, w734571 D (C.θ 3) (W i)) → ∃ p : Fin j → w295602 D.n ℝ, (∀ i, p i ∈ W i ∧ W i ⊆ w810138.F.v807956 D.X (C.θ 3) K (p i)) ∧
    (∀ q : Fin j → w295602 D.n ℝ, (∀ i, q i ∈ W i) → w283160 e q ∈ w810138.F.v807956 E.X (v458770 e (C.θ 3)) K (w283160 e p)) ∧
    ∑ i, w293545 D (C.θ 3) (W i) ≤ w293545 E (v458770 e (C.θ 3)) (w810138.F.v807956 E.X (v458770 e (C.θ 3)) K (w283160 e p))
def w410146 : Prop := ∀ (κ : Type) [Fintype κ] v d j R, w524132 R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (v665522 (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ w042895 w276576 (A 1 R) P ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, w810138.F.v827334 X θ 𝒯 → w810138.F.w989219 X (w357546 θ) V → w810138.F.dim X (w357546 θ) V = v →
      w992178 θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
def w369628 : Prop := w535948 fun D E j e C => ∀ μ R V Z, w524132 R → C.r 3 ^ j ≤ R → μ + D.n < j → w734571 D (C.θ 3) V →
  w810138.F.v556251 E.X (w357546 (v458770 e (C.θ 3))) Z → (∀ q : Fin j → w295602 D.n ℝ, (∀ i, q i ∈ V) → w283160 e q ∈ Z) →
  (∀ W ⊆ Z, w734571 E (v458770 e (C.θ 3)) W → w293545 E (v458770 e (C.θ 3)) W ≤ μ + j * w293545 D (C.θ 3) V) →
  w950676 E (v458770 e (C.θ 3)) Set.univ R Z → w547341 D (C.θ 3) (A 1 R) V
def w980537 : Prop := ∀ (D : w063846) (C : D.v410370) b f, w524132 b → C.r 3 ≤ b → w992178 (C.θ 3) (w293545 D (C.θ 3) D.X) b D.X → Monotone f →
  (∀ x, A 1 x ≤ f x) → w387379 D (C.θ 3) f → ∀ δ V, w981314 D.X (C.θ 3) Set.univ δ V →
    w950676 D (C.θ 3) Set.univ (f^[3 * b + 9] (δ + b) : ℕ) V
def w950072 : Prop := ∀ (D : w063846) (C : D.v410370) b (c : ℕ → ℕ), w524132 b → D.n ≤ b → C.r 3 ≤ b → (∃ k ≤ b, w240050.w053045 3 k (C.θ 3)) → Monotone c →
  (∀ δ V, w981314 D.X (C.θ 3) Set.univ δ V → w950676 D (C.θ 3) Set.univ (c δ) V) → ∀ J ∈ w715738 D.L, D.y₀ ∈ v202846 D.L J →
  ∀ Γ, v185394 D.L J Γ b → w931419 D.L J Γ fun δ => A 1 (c (A 1 (δ + b)) + b)
def w549953 : Prop := w789668 → ∀ (D : w063846) (C : D.v410370), ∃ f, Monotone f ∧ (∀ x, A 1 x ≤ f x) ∧ w387379 D (C.θ 3) f
def w716573 : Prop := w101355 → w280213 → w410146 → w369628 → w549953
def w099475 : Prop := w549953 → w980537 → w950072 → w789668 → w324661
def w631580 : Prop := ∀ F S, v364617 F S → ∀ D R, w224615 D R → w387379 D ((S.C D).θ 3) fun d => w733626 F (d + R)
def w872470 : Prop := w101355 → w280213 → w410146 → w369628 → w650551 → w176329 → w631580
def w424917 : Prop := w631580 → w980537 → w950072 → ∀ F S, v364617 F S → w237394

end w399838.U
