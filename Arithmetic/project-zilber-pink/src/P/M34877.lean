import P.M06259
import P.M00159

set_option autoImplicit false
noncomputable section
namespace w837530
open Matrix w581521 w175273 w175273.w892357
open w399838 (w524132 A w265480 w886645 w781627)
open w299695 (w981314)
open w810138 (w478944 w300491)
open w810138.F (w357546)

section
variable {n : ℕ} (D : w194980 n) (μ₀ : w295602 n ℂ) (Γ : Subgroup (w473129 n)) {P κ : Type} (X : Set P) (Θ : P → κ → ℂ) (w060384 : Set P → Prop) (σ : w295602 n ℂ → P)
def v609327 (W : Set (w295602 n ℂ)) : Set P := {p ∈ X | ∃ μ ∈ W, w478944 (Θ (σ μ)) (Θ p)}
structure w271790 : Prop where
  mem : Set.MapsTo σ (v202846 D μ₀) X
  sep : ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, w478944 (Θ (σ μ)) (Θ (σ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ
  w573453 : (∀ S, w175273.w733592 D.v906890 μ₀ Γ S → w060384 (v609327 X Θ σ S)) ∧
    ∀ Z ⊆ v609327 X Θ σ (v202846 D μ₀), w060384 Z → ∃ S, w175273.w733592 D.v906890 μ₀ Γ S ∧ Z = v609327 X Θ σ S
def w962158 (c : ℕ → ℕ) : Prop := ∀ δ V, v468098 D.v906890 μ₀ Γ δ V → w981314 X Θ Set.univ (c δ) (v609327 X Θ σ V)
def w938593 (c : ℕ → ℕ) : Prop := ∀ δ Z, w981314 X Θ Set.univ δ Z → v468098 D.v906890 μ₀ Γ (c δ) {μ ∈ v202846 D μ₀ | σ μ ∈ Z}
def w356121 : Prop := ∀ x ∈ w779923 D.L D.w ℚ 0, (∀ v ∈ w779923 D.L D.w ℚ 1 ∪ w779923 D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0
end
def w164303 : Prop := w139441 fun _ D μ₀ => ∀ Γ (P κ : Type) [Fintype κ] X (Θ : P → κ → ℂ) 𝒯 w060384 σ b (c c' : ℕ → ℕ), w175273.v724242 D μ₀ Γ →
  w810138.F.v827334 X Θ 𝒯 → w810138.F.w755641 X (w357546 Θ) w060384 → w271790 D μ₀ Γ X Θ w060384 σ → w524132 b → Fintype.card κ ≤ b → Monotone c → (∀ x, x ≤ c x) →
  w962158 D μ₀ Γ X Θ σ c → w938593 D μ₀ Γ X Θ σ c → w212946 X Θ w060384 c' → w931419 D.v906890 μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def w232756 : Prop := w095298 fun _ D μ₀ _ r B _ e M _ _ Θ Γ => w810138.F.w755641 (B.X r) (w357546 Θ) (w060384 M ⊥) ∧ w271790 D μ₀ Γ (B.X r) Θ (w060384 M ⊥) e.σ ∧
  ∀ c, w497490 e Θ M Γ c → w962158 D μ₀ Γ (B.X r) Θ e.σ c ∧ w938593 D μ₀ Γ (B.X r) Θ e.σ c
def w868745 : Prop := w006228 → w420961 → w993993 → w995626 → w164303 → w232756 → w404137 → w950072 → w058488 → ∀ S, w602596 S → w324661
def w211209 (F : ℕ → ℕ) (S : w911996) : Prop := ∀ g r M R (B : w892357 g), w056784.v080436 9 g M → w056784.w863139 g r M R → w753068 B R →
  w212946 (B.X r) (w228768 (w228282.co M) ((S.C B.D).θ M)) (w060384 M ⊥) fun δ => F (δ + R)
def w408297 : Prop := w860035 → w164303 → w232756 → w404137 → w950072 → ∀ F S, w886645 F → (∀ R, w524132 R → F R ≤ ack 23 R) → w399838.w451509 F S →
  w656155 F → w975890 F → w724384 F S → w211209 F S → w237394

section
variable {n g r g' : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲) (τ : w295602 B.D.n ℝ → w300491 g')
def v458770 (μ : w295602 n ℂ) : w300491 ((g + g') + (r + 0)) := w228282.w228578 (e.σ μ).1 (show w300491 (g' + 0) from τ (e.σ μ).2)
def w084172 (M : ℕ) (Γ : Subgroup (w473129 n)) : Prop := w175273.v724242 D μ₀ Γ ∧ ∀ γ ∈ Γ, ∃ β ∈ w228282.w457624 g r M, ∃ δ, ∃ δ' ∈ w810138.w006465 g' M, w399838.B.w594461 τ δ δ' ∧
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * w810138.v886128 β.1 = w810138.v886128 β.1 * e.ρ x
end
variable (F : ℕ → ℕ)
def w671555 (Q : ∀ (n : ℕ) (D : w194980 n) (μ₀ : w295602 n ℂ) (g r : ℕ) (B : w892357 g) (𝔲 : w228282.Sub r) (_ : v200799 D μ₀ r B 𝔲) (g' : ℕ),
    (w295602 B.D.n ℝ → w300491 g') → ℕ → ℕ → Prop) : Prop :=
  w625077 fun n D μ₀ g r B 𝔲 e => ∀ g' m (c : w174642.v748001 B.D.L B.D.y₀ g' m) τ q M R, w350125 e R → w781627 c R → w399838.B.w925012 c τ → 0 < q → q ≤ R →
    w399838.B.w830890 c q → w056784.v080436 9 (g + g') M → Q n D μ₀ g r B 𝔲 e g' τ M R
def w696546 : Prop := w625077 fun _ D _ g _ B _ e => w356121 D → ∀ R, w350125 e R → ∃ (m : ℕ) (c : w174642.v748001 B.D.L B.D.y₀ g m), w781627 c (F R)
def w806324 : Prop := w671555 fun _ D μ₀ g r _ _ e g' τ M R => (F R).factorial ∣ M → ∃ Γ, w084172 e τ M Γ ∧ v185394 D μ₀ Γ (F (R + M)) ∧
  w271790 D μ₀ Γ (w228282.w982834 (g + g') (r + 0)) (w228282.co M) (w228282.w018871.w014075 M) (v458770 e τ)
def w840713 : Prop := w671555 fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, w084172 e τ M Γ →
  w938593 D μ₀ Γ (w228282.w982834 (g + g') (r + 0)) (w228282.co M) (v458770 e τ) fun δ => F (δ + R + M)
def w411488 : Prop := w671555 fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, w084172 e τ M Γ → w271790 D μ₀ Γ (w228282.w982834 (g + g') (r + 0)) (w228282.co M) (w228282.w018871.w014075 M) (v458770 e τ) →
  w962158 D μ₀ Γ (w228282.w982834 (g + g') (r + 0)) (w228282.co M) (v458770 e τ) fun δ => F (δ + R + M)
def w882056 : Prop := w164303 → w404137 → w950072 → w399838.B.w294052 → w228282.w018871.w216983 → ∀ F, w265480 F → (∀ R, w524132 R → F R ≤ ack 11 R) →
  w656155 F → w696546 F → w806324 F → w840713 F → w411488 F → w392218
end w837530
