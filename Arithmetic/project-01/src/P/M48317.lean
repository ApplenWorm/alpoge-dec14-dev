import P.M10298
import P.M83250
import P.M21651
import P.M21270
set_option autoImplicit false

noncomputable section
namespace w249175
open CategoryTheory AlgebraicGeometry w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module
open Fintype (card)
open w439130.w611278 (w864268)
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ))
  (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
structure w890150 (ϑ : (Fin g → ℂ) → I → ℂ) (y : G → I → Q) : Prop where
  base : Base Λ u
  w589363 : w292459 Λ H ϑ
  ne : ∀ z, ϑ z ≠ 0
  val : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
  inj : ∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ
  all : ∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u
def v568754 (Γ : Set G) : Prop := ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ a' ∈ Γ, (N *ᵥ z, a') ∈ u
structure w720778 (W : Matrix (Fin g) (Fin g) ℂ) (ρ : G →+ w098129 g) : Prop where
  sg : w421579 W
  w502884 : ∀ a, w443008 W a ∈ Λ ↔ a ∈ w433119 g
  w779923 : ∀ a t, (w443008 W a, t) ∈ u ↔ ρ t = a
  form : ∀ a b, (v229546 H (w443008 W a) (w443008 W b)).im = 16 * sym a b
def w388782 (ϑ : (Fin g → ℂ) → I → ℂ) : Prop := ∀ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f →
  (∀ l ∈ Λ, ∀ z, f (z + l) = Complex.exp (Real.pi * (v229546 H z l + v229546 H l l / 2)) * f z) → ∃ c : I → ℂ, ∀ z, f z = c ⬝ᵥ ϑ z
end
def w558847 (P : ∀ {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) →
    AddSubgroup ((Fin g → ℂ) × G) → Matrix (Fin g) (Fin g) ℂ → ((Fin g → ℂ) → I → ℂ) → (G → I → Q) → Prop) : Prop :=
  ∀ (g : ℕ) (I G : Type) [Fintype I] [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)) H ϑ (y : G → I → Q),
    w890150 e Λ u H ϑ y → P e Λ u H ϑ y

def w233236 : Prop := w535948 fun e W _ _ => ∀ (T : Type) [AddCommGroup T] x τ ρ, w703009 (T := T) e W x τ ρ →
  ∃ Λ u H ϑ, w890150 e Λ u H ϑ x ∧ w720778 Λ u H W ρ ∧ w388782 Λ H ϑ
def w383877 : Prop := w558847 fun {g _ G} _ _ _ _ _ _ _ y => (∀ R, 2 * g ≤ R → w049370 y R) ∧ {a : G | 2 • a = 0}.encard = (4 ^ g : ℕ)
def w763814 : Prop := w335149 fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, w478944 (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a
def w361501 : Prop := ∀ (k : w036667) [NumberField k] (ι G : Type) [Fintype ι] [AddCommGroup G] (x : G → ι → Q) L, v176951 x L → (∀ i, w231743 k (L i)) →
  (∀ a b, w478944 (x a) (x b) → a = b) → (∀ y ≠ 0, (∀ P, w929671 x P → P.eval y = 0) → ∃ a, w478944 y (x a)) →
  (∀ P P', w929671 x (P * P') → w929671 x P ∨ w929671 x P') → (∀ (γ : Q ≃ₐ[k] Q) a, ∃ a', w478944 (x a') (γ ∘ x a)) →
    ∃ (A : w864268 k) (c : v106995 A (card ι)) (θ : w207321 A ≃+ G) (σ : Fin (card ι) ≃ ι),
      (∀ y, w963519 c y → ∀ P, w478944 (y P) (x (θ P) ∘ σ)) ∧ (∀ a, w878349 k (x a) → ∃ P, θ (up A P) = a) ∧ ∀ S : Set (v542217 A),
        (∀ b, b ∈ v510590 x (θ '' (up A '' S))) → ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, v251885 P O
def w102575 : Prop := w944105 fun _ _ _ x _ => ∀ e, ∃ (g : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) (u H ϑ : _), w890150 e Λ u H ϑ x
def w956105 : Prop := w558847 fun {g _ G} _ _ e Λ u _ _ y => w558847 fun {g' _ G'} _ _ e' Λ' u' _ _ y' => e' = e →
  ∃ (Λ₂ : AddSubgroup (Fin (g + g') → ℂ)) (w188269 : AddSubgroup (_ × (G × G'))) (H₂ : _), Base Λ₂ w188269 ∧
    (w911996 e Λ₂ w188269 H₂ fun p => w401430 (y p.1) (y' p.2)) ∧ ∀ z z', (Fin.append z z' ∈ Λ₂ ↔ z ∈ Λ ∧ z' ∈ Λ') ∧
      ∀ p, (Fin.append z z', p) ∈ w188269 ↔ (z, p.1) ∈ u ∧ (z', p.2) ∈ u'
def w324977 : Prop := (w558847 fun {_ _ G} _ _ e Λ u _ _ _ => w558847 fun {_ _ G'} _ _ e' Λ' u' H' _ y' => e' = e → ∀ N : Matrix _ _ ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') → ∃ f : G →+ G', (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') ∧ w911996 e Λ u (Nᴴ * H' * N) (y' ∘ f)) ∧
  w671555 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (y : G → I → Q) (y' : G → I' → Q), w911996 e Λ u H y →
    w911996 e Λ u H' y' → (w911996 e Λ u (H + H') fun a => w401430 (y a) (y' a)) ∧ (H = H' → w626589 (ht ∘ y) = w626589 (ht ∘ y')) ∧
      ∀ a, w626589 (ht ∘ fun a => w401430 (y a) (y' a)) a = w626589 (ht ∘ y) a + w626589 (ht ∘ y') a
def w447751 : Prop := w558847 fun {g _ G} _ _ e Λ u _ _ x => ∀ L (s : Q ≃+* Q) g' (Λ' : AddSubgroup (Fin g' → ℂ)) u' H' w769879 (Γ : AddSubgroup G),
  v176951 x L → (w890150 e Λ' u' H' w769879 fun a => s ∘ x a) → (∀ b, b ∈ v510590 x Γ) → w261621 x s Γ → ∃ N : Matrix (Fin g') (Fin g) ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') ∧ ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → (N *ᵥ z, a) ∈ u'
def w586541 : Prop := w558847 fun {_ _ G} _ _ e Λ u H _ x => ∀ W ρ (I' : Type) [Fintype I'] H' (z : G → I' → Q) (Γ : AddSubgroup G),
  w720778 Λ u H W ρ → w911996 e Λ u H' z → (∀ b, b ∈ v510590 x Γ) → v568754 Λ u Γ → {a ∈ Γ | w626589 (ht ∘ x) a = 0}.Finite →
  (∀ a ∈ Γ, w626589 (ht ∘ z) a = w626589 (ht ∘ x) a) → H' = H
def w365217 : Prop := w944105 fun k _ _ x _ => {a | w878349 k (x a) ∧ w626589 (ht ∘ x) a = 0}.Finite
def w007594 : Prop := w944105 fun {ι T _} _ _ _ k _ _ x _ => ∀ e g (Λ : AddSubgroup (Fin g → ℂ)) u H ϑ W ρ (J : Matrix ι ι Q) (Γ : AddSubgroup T) s,
  w890150 e Λ u H ϑ x → w720778 Λ u H W ρ → w388782 Λ H ϑ → (∀ a, w478944 (x (-a)) (J *ᵥ x a)) → (∀ a, 2 • a = 0 → J *ᵥ x a = x a) →
  (∀ a ∈ Γ, w878349 k (x a)) → (∀ b, b ∈ v510590 x Γ) → v568754 Λ u Γ → w261621 x s Γ → w091114 x s Γ
def w677804 : Prop := w159674 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t : ℝ, v129616 {P | c.v599583 P ≤ t} →
  1 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim * t ∧ w632181 (w972854 4 s.ε s.θ) ((2 * finrank ℚ K) ^ ack 11 A.dim * t)

def w942839 : Prop := w535948 fun {h} _ W ε θ => ∀ k : w036667, FiniteDimensional ℚ k → (v080436 k ε θ fun _ _ _ => True) →
  ∀ U : Submodule ℂ (Fin h → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ w443008 W '' w433119 h : Set _)) → ∃ (n C : ℕ) (y : w779333 h h) (N : Matrix _ _ ℂ),
    0 < n ∧ n ≤ (2 * finrank ℚ k) ^ ack 7 h ∧ w179820 W W C y ∧ (∀ l ∈ w829584 _, y l ∈ w829584 _) ∧ (∀ a, w443008 W (v382633 (y a)) = N *ᵥ w443008 W (v382633 a)) ∧
      (∀ z ∈ U, N *ᵥ z = 0) ∧ ∀ z, N *ᵥ z - n • z ∈ U
def w804198 : Prop := w872523.v227629 → w944105 fun k R _ x _ => w049370 x R →
  {a | w878349 k (x a) ∧ IsOfFinAddOrder a}.encard ≤ ((2 * finrank ℚ k) ^ ack 7 R : ℕ)
def w052703 : Prop := w872523.v227629 → w497402 fun {K _ A _ _} s _ _ x _ ρ => A.dim ≠ 0 → ∀ ψ ∈ s.Hom, ∀ f C, v658437 s ρ ψ f → w179820 s.X.Ω s.W C ψ →
  ∀ P : v542217 A, ∃ n : ℕ, 0 < n ∧ n ≤ (2 * finrank ℚ K) ^ ack 10 A.dim ∧ ∀ p q, w929671 (fun m : ℤ => x (m • n • f (up A P))) (p * q) →
    w929671 (fun m : ℤ => x (m • n • f (up A P))) p ∨ w929671 (fun m : ℤ => x (m • n • f (up A P))) q
def w478219 : Prop := w872523.v227629 → v973332 fun {K _ A _} c =>
  {P | ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ) * c.v599583 P ≤ 1}.encard ≤ ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ)
def w533007 : Prop := ∀ g, (0 < g → 9 * (1 + w731930 1 g) * (ack 8 (ack 5 g) + ack 7 (8 * g)) ≤ ack 10 g ∧
  9 * (1 + w731930 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g ∧ 9 * w731930 9 g * ack 7 (w731930 9 g) ≤ ack 8 g) ∧
    ∀ d, 0 < d → 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g

end w249175
