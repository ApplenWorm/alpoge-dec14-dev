import P.M08830
import P.M34877

set_option autoImplicit false
noncomputable section
namespace w837530.Q
open Matrix w581521 w175273 w175273.w892357 MvPolynomial
open w399838 (w524132 A w265480 w886645 w671894)
open w810138 (w478944)
open w810138.F (w357546)
def w688233 {P κ : Type} [Fintype κ] (Θ : P → κ → ℂ) (R : ℕ) (W : Set P) : Prop := w671894 R fun z => ∃ p ∈ W, w478944 (Θ p) z
def w327192 : Prop := ∀ (κ : Type) [Fintype κ] R, w524132 R → Fintype.card κ ≤ R →
  (∀ η (𝓔 : Set (MvPolynomial (Option κ) ℤ)), w851393 R η → (∀ P ∈ 𝓔, w117227 R P) →
    w671894 (A 9 R) fun x : κ → ℂ => ∀ P ∈ 𝓔, ∀ s : ℂ, s ≠ 0 → aeval (fun o => o.elim η (s • x)) P = 0) ∧
  ∀ C : (κ → ℂ) → Prop, w671894 R C → ∃ η, w851393 (A 20 R) η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, w117227 (A 20 R) P) ∧
    ∀ x, (∀ P ∈ 𝓔, aeval (fun o => o.elim η x) P = 0) ↔ ∀ f : MvPolynomial κ ℂ, (∀ y, C y → eval y f = 0) → eval x f = 0
def w797695 : Prop := w139441 fun _ D μ₀ => ∀ Λ Γ V, Λ ≤ Γ → w175273.v724242 D μ₀ Λ → w175273.v724242 D μ₀ Γ →
  w228282.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) V → w228282.v556251 (v202846 D μ₀) (w382262 D.v906890 μ₀ Λ) V ∧
    ∀ W, w348806 D μ₀ Γ V W → ∃ 𝒲 : Set (Set _), (∀ W₀ ∈ 𝒲, w348806 D.v906890 μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲
variable (F : ℕ → ℕ) (S : w911996)
def w679305 : Prop := ∀ g r M R (B : w892357 g), w056784.v080436 9 g M → w056784.w863139 g r M R → w753068 B R → let Θ := w228768 (w228282.co M) ((S.C B.D).θ M)
  (∀ (l : B.L r) x, w668408 l x → w892357.w117227 l R → w688233 Θ (F R) (w059429 M (v460018 l x))) ∧ ∀ V, w810138.F.v556251 (B.X r) (w357546 Θ) V → w688233 Θ R V →
    {W | w810138.F.w061664 (B.X r) (w357546 Θ) (w060384 M ⊥) V W}.Finite ∧ {W | w810138.F.w061664 (B.X r) (w357546 Θ) (w060384 M ⊥) V W}.ncard ≤ F R ∧
      ∀ W, w810138.F.w061664 (B.X r) (w357546 Θ) (w060384 M ⊥) V W → w688233 Θ (F R) W
def w906011 : Prop := w860035 → w948981 (fun F S => w999565 F S ∧ w943260 F S ∧ w133879 F S) w679305
def w275580 : Prop := w625077 fun n D μ₀ g r B _ e => ∀ R M Λ, w350125 e R → w056784.v080436 9 g M → M ≤ R → e.v854328 M Λ → ∀ μ₁ ∈ v202846 D μ₀, ∃ k ≤ F R,
  ∃ (χ : w228282.w247873 g r M × Fin ((S.C B.D).r M) → w295602 n ℚ) (f : _ → w175273.w196953 D μ₀ → ℂ), (∀ i, w384056 (F R) (χ i) ∧ w232148 D μ₀ Λ k (χ i) (f i)) ∧
    ∀ μ Y, w012146 D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * w228768 (w228282.co M) ((S.C B.D).θ M) (e.σ μ) i
def w681056 : Prop := w625077 fun _ _ _ g _ _ _ e => ∀ R N M Λ, w350125 e R → w056784.v080436 9 g M → N * (F R).factorial ∣ M → e.v854328 M Λ →
  ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
def w335099 : Prop := w625077 fun _ D μ₀ _ _ _ _ e => ∀ R (U : w508236 _), w350125 e R → (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | w384056 R x} → (v232593 D μ₀ U).Nonempty → w892357.w117227 (e.w573261 U) (F R)
def w220560 : Prop := w327192 → w797695 → w860035 → w232756 → ∀ F S, w265480 F → (∀ R, w524132 R → F R ≤ ack 23 R) → w399838.w451509 F S →
  w656155 F → w975890 F → w724384 F S → w679305 F S → w275580 F S → w681056 F → w335099 F → w075803
end w837530.Q
