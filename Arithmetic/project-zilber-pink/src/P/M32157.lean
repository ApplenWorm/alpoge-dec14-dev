import P.M66537
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix MvPowerSeries
open w692049 (w555103)
def w063171 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : w555103 n l) (_ : Fin l → ℤ) (_ : w476069.v574918 l) {R : Type} [CommRing R] (_ : w151962 n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  w453426 (w185926 := w185926) (Sₜ := Sₜ) fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : w151962 _ m R), a.v364617 p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
theorem w063171.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {Q} (w689790 : w063171 (w185926 := w405377) (Sₜ := w622147) Q) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w063171 (w185926 := w185926) (Sₜ := Sₜ) Q := w581521.w380013.w453426.up w689790
variable {n l m m' : ℕ} (H : w555103 n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def w372996 : Prop := w063171 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', w544874 p I π → v974137 (Ideal.span {π}) x x' →
  (∃! Y, w568236 H a I x x' Y) ∧ ∀ Y, w568236 H a I x x' Y → w231902 H Λ Y ∧ w476069.w095252 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', w231902 H Λ Y' ∧ Y * w237790 p H μ A = w237790 p H μ A * Y') ∧
    ∀ x'' Y', v974137 (Ideal.span {π}) x' x'' → w568236 H a I x' x'' Y' → w568236 H a I x x'' (Y' * Y)
def w123242 : Prop := w063171 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : w151962 _ m' R') Λ' (η : R' →+* R) Γ,
  a'.v364617 p H μ Λ' → (∀ i, w373940 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', w544874 p I π →
    v974137 (Ideal.span {π}) x x' → w568236 H a I x x' Y → w568236 H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def w010274 : Prop := w063171 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, w590302 p A → Lift p φ → (∃! G, w664428 p H a φ x G) ∧
  ∀ G, w664428 p H a φ x G → w102026 p H μ Λ G ∧ (∀ d : Derivation ℤ A A, w373940 H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, w664428 p H a φ x' G' → w568236 H a (Ideal.span {(p : A)}) x x' Y → w697109 φ G G' Y
def w186554 : Prop := w063171 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, w544874 p I π →
  (∀ Z, w135607 H μ Λ Z → ∃! x', v974137 (Ideal.span {π}) x x' ∧ ∃ Y, w568236 H a I x x' Y ∧ w925180 H μ (Y * ex H (π • Z))) ∧
  ∀ g : w427199 _ A, w231902 H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, w135607 H μ Λ Z ∧ w925180 H μ (g * ex H (π • Z))
def w303756 : Prop := w063171 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, w090729 p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → w664428 p H a φ₀ x₀ G₀ → w102026 p H μ Λ G → w231902 H Λ k₀ →
  w697109 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × w427199 _ _, w231902 H Λ z.2 ∧ w925180 H μ z.2 ∧
    (∃ G₁, w664428 p H a φ z.1 G₁ ∧ w697109 φ G₁ G z.2) ∧
    ∃ Y, w568236 H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def w886833 : Prop := w063171 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : w151962 _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.v364617 p H μ Λ' → w090729 p φ₀ φ → w664428 p H a φ x G → w664428 p H a' φ x' G' →
    w697109 φ G G' Γ → ∀ d : w927134 (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → w373940 H a a' d x x' Γ
def w977735 : Prop := w453426 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : w427199 _ A), w590302 p A → Lift p φ₀ →
  Function.Bijective φ₀ → w102026 p H μ Λ G₀ → ∃ (m : ℕ) (a : w151962 _ m (MvPowerSeries (Fin m) A)), a.v364617 p H μ Λ ∧ w090729 p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀
def w921096 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : w681938, w399838.Y.w213904 ((w399838.Y.w943200 s).v873474 (Sₜ)) w185926 w399838.Y.w943200 fun c => 0 < c ∧ ∀ p (e : Loc p), e.tow681938 = s → c < p → Q e c
theorem w921096.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {Q} (w689790 : w921096 (w185926 := w405377) (Sₜ := w622147) Q) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w921096 (w185926 := w185926) (Sₜ := Sₜ) Q := @fun x0 => (@w689790 x0).lift w602661
variable {p : ℕ} (e : Loc p)
def w887725 : Prop := w921096 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.w698149 Λ e.μ b 1 → e.v261831 Λ ϱ → e.w036862 ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.w698149 Λ e.μ b h₁ ∧ e.w117227 (c * (B + 1)) h₁ ∧
    (∀ j, e.w036862 ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.w660190 h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ w692049.w269440 c p ∧ e.w660190 h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ w476069.T e.H ⊤ ∧ ∀ N, ∃ w ∈ w476069.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ w476069.G e.H Λ ⊤,
      e.w660190 (e.w539019 b N h₁) h → (∃ k ∈ w476069.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.w857491 e.μ e.ϖ) →
      ∃ Z, w135607 e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ w925180 e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)
end w581521.w380013
