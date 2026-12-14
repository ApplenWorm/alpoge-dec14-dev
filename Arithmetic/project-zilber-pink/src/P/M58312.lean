import P.M79516
import P.M86607
import P.M23623
import P.M73960
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open Matrix w581521.w380013 Filter Topology
open w692049 (w793557 v080436 Eqv w277309 w042895 v166931 v558972)
section
variable {D : w063846} (s : w681938)
end
variable {D : w063846} {C : D.v410370} {p : ℕ}
def w866483 : Prop := w195365 → w024336 → w406150
def w360954 : Prop := w921096 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {p} e _ => ∀ (R : Type) [CommRing R] (a : w151962 e.s.N e.s.m R) (x : R →+* e.w.V) (Z : w295602 e.s.N e.w.V),
  a.v364617 p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ w897359 e.tow681938 a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, w568236 e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      w925180 e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
variable [Fact p.Prime] {e : w579524 D C p}
def w273784 : Prop := w786381 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => (∀ P : w300491 e, P.v364617 → ∃ k y E, ∀ M, w765278 M k P y E) ∧
  (∀ M k (P : w300491 e) y E, v080436 p M → w765278 M k P y E →
    (∀ y' E', w765278 M k P y' E' ↔ ∃ γ ∈ D.w499190 M, y' = v089970 γ y ∧ E' * w933418.v083616 (w430843 γ) = E) ∧
    (∀ Q, v035323 P Q → Q.v364617 → ∃ y' E', w765278 M k Q y' E') ∧ ∀ j Q k' y' E', w737117 (p ^ j) P Q → w765278 M k' Q y' E' →
      ∃ α ∈ w357067 D j M (k' * k⁻¹), y' = w933418.v159054 α y ∧ E' * w933418.v083616 α = E) ∧
  ∀ (P : w300491 e) h, w925012 P h → (∀ M k y E, w765278 M k P y E → v071449 e.tow681938 (h⁻¹ * E) 0 y) ∧ ∀ Z, w943200 e 1 Z →
    (∃ Q, v010796 P h Z Q) ∧ ∀ Q, v010796 P h Z Q → w925012 Q (h * ex e.H Z) ∧ ∀ Q', v010796 P h Z Q' → w380013.Eq Q Q'
def w305597 : Prop := w786381 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun {_ C p _} e _ => ∀ M k (P : w300491 e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), v080436 p M →
  w588642 P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, w933418.v209447 c i f₀ → ∀ κ f, w042895 C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, v035323 P Q →
      w588642 Q c (ev.toRingHom.comp F) h' → w765278 M k Q y E → w933418.w151962 e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def w455410 : Prop := w786381 (w185926 := (w399838.Y.v836415 16)) (Sₜ := w399838.Y.w632472.top) fun {_ C p _} e _ => ∀ M k (P : w300491 e) h y E Z w, v080436 p M → w925012 P h → w765278 M k P y E → w943200 e 1 Z →
  w433119 e.tow681938 (h⁻¹ * E) Z w → ∃ i, w933418.w151962 e.w C i y ∧ ∀ κ f, w042895 C e.v M κ f → ∃ S : PowerSeries e.w.V,
    w169058 (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      v010796 P h ((ev .X).1 • Z) Q → w765278 M k Q y' E' → w933418.w151962 e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def w644176 : Prop := w380013.w450873 → w030203 → w181655 → w314186 → w195365 → w007593 → w940771 → w605767 → w360954 → w108165 → w273784 → w305597 → w455410
def w712578 : Prop := w786381 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ Λ (P : w300491 e) (Δ : v930162 Λ P), (w925012 P (e.C Δ.h) → ∃ ev, Δ.w662836 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.w662836 ρ U ev g → w925012 U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, w943200 e 1 Z → v010796 U g Z Q → Z ∈ w778375 e.tow681938 Λ →
    ∃ w521630 g', Δ.w662836 ρ Q w521630 g') ∧ ∀ (B : ℕ) (w521630 : _ →+* e.w.V), 0 < B → (∀ x, w521630 (.C x) = e.ι x) →
      (∀ i, e.v.ν (w521630 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', w135607 e.H e.μ Λ Z ∧ w943200 e B Z ∧ v010796 U g Z Q ∧ Δ.w662836 ρ Q w521630 g')
def w571511 : Prop := w786381 (w185926 := (w399838.Y.v836415 17)) (Sₜ := w399838.Y.w632472.top) fun {D C p _} e _ => ∀ M k Λ (P : w300491 e) (Δ : v930162 Λ P) ρ U ev g y E U' w521630 g' y' E', v080436 p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.w662836 ρ U ev g → w765278 M k U y E → Δ.w662836 ρ U' w521630 g' → w765278 M k U' y' E' →
  (∀ S, w234091.w056596 D M S → w141995 e.tow681938 Λ (g⁻¹ * E) S → w141995 e.tow681938 Λ (g'⁻¹ * E') S) ∧ ∀ κ f, w042895 C e.v M κ f →
    (∀ m, v166931 D f y m → v115716 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, w135607 e.H e.μ Λ Z → w943200 e B Z →
      v010796 U g Z Q → w765278 M k Q x F → v115716 C e.v κ f x ≤ p ^ (-A)) → v115716 C e.v κ f y' ≤ ρ ^ (A / B)
def w887724 : Prop := w380013.w450873 → w314186 → w195365 → w108165 → w273784 → w305597 → w455410 → w712578 → w571511
def w457096 : Prop := w786381 (w185926 := (w399838.Y.v836415 17)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : w300491 e) h h' y E y' E' d α Z x F x' F', v080436 p M → w925012 U h → w925012 U' h' →
  w765278 M k U y E → w765278 M k' U' y' E' → w933418.w940399 D D d α → y' = w933418.v159054 α y → E' * w933418.v083616 α = E → w943200 e 2 Z → w943200 e 2 ((h'⁻¹ * h) *ᵥ Z) →
  v010796 U h Z Q → v010796 U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → w765278 M k Q x F → w765278 M k' Q' x' F' →
    ∃ γ ∈ D.w499190 M, ∃ γ' ∈ D.w499190 M, x' = v089970 γ' (w933418.v159054 α (v089970 γ x))
def w684763 : Prop := w314186 → w195365 → w108165 → w273784 → w455410 → w457096
def w849894 : Prop := w786381 (w185926 := (w399838.Y.v836415 18)) (Sₜ := w399838.Y.w632472.top) fun {D C p _} e c => ∀ M k k' Λ (P P' : w300491 e) (Δ : v930162 Λ P) (Δ' : v930162 Λ P') (r j a : ℕ) A U U' A' w793167 w868515 w402747
  w217255 g₁ g₂ g₃ g₄ y E y' E', v080436 p M → 0 < r → w448691 C e.v j a → Δ.w662836 (p ^ (-1 / r : ℝ)) A w793167 g₁ → Δ.w662836 (p ^ (-1 / r : ℝ)) U w868515 g₂ →
  Δ'.w662836 (p ^ (-1 / r : ℝ)) U' w402747 g₃ → Δ'.w662836 (p ^ (-1 / r : ℝ)) A' w217255 g₄ → w737117 (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → w765278 M k A y E → w765278 M k' A' y' E' → ∀ κ f m, w042895 C e.v M κ f → v166931 D f y m →
    ∃ β ∈ w357067 D j M (k * k'⁻¹), v115716 C e.v κ f (w933418.v159054 β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def w273734 : Prop := w380013.w450873 → w314186 → w956105 → w273784 → w712578 → w571511 → w457096 → w849894
def w329262 : Prop := w380013.w450873 → w649049 → w030203 → w314186 → w972990 → w472668 → w988332 → w956105 → w273784 → w712578 → w571511 → w849894 → w694080 → w966139
end w581521.w438664
