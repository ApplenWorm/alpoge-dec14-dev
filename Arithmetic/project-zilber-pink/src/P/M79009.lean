import P.M29731
import P.M86607
import P.M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix MvPowerSeries w380013
open w692049 (w555103)
open Lie (v298013)
open Ideal (span)
section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
variable {p} {m : ℕ} (U V : w798693 p W m)
variable {U V}
end
def w193745 : Prop := w735131 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {p} e r _ => ∀ m (U V : w798693 p e.W m) π, w954675 U V π → U.w806956 → Nontrivial V.S → ∀ z ∈ U.w380327,
  ∃ (f : U.S →+* w413510 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f
section
variable (p : ℕ) {n l m : ℕ} (H : w555103 n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
variable {p H μ σ} {k : ℕ} {a : w151962 n m R} {U J : w798693 p W m}
end
def w960202 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : w555103 n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → w151962 n m R →
    w798693 p W m → Prop) : Prop := w063171 (w185926 := w185926) (Sₜ := Sₜ) fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : w798693 p W m), w371044 p W → Lift p σ → Q p H μ σ a U
theorem w960202.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {Q} (w689790 : w960202 (w185926 := w405377) (Sₜ := w622147) Q) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w960202 (w185926 := w185926) (Sₜ := Sₜ) Q := w581521.w380013.w063171.up w689790
def w204675 : Prop := w453426 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : w427199 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  v298013 H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ w476069.G H ⊤ (⊤ : Subring F) → w060560 H g
def w500482 : Prop := w960202 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (w644965 H μ (a.G.map x)) →
    ∃ I : w387077 p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : w387077 p H μ σ k a U), (∀ V π, w954675 U V π → ∃ I', I.w209100 I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, w590302 p A → Lift p φ → w664428 p H a φ (z.comp I.x) G → (w925180 H μ G ↔ z.comp I.c.φ = φ.comp z)
def w335568 : Prop := w960202 (w185926 := (w399838.Y.v836415 6)) (Sₜ := w399838.Y.w632472.top) fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : w387077 p H μ σ 0 a U) k,
  (∀ u : w427199 n U.S, I₀.c.G = w237790 p H μ U.S * u → w060560 H u) →
  ∃ (J : w798693 p W m) (I : w387077 p H μ σ k a J) (π : U.S →+* J.S), w763072 I π I₀.x
def w726845 : Prop := w960202 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : w387077 p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, w590302 p A →
  Lift p φ → w664428 p H I.c φ z G → (∃ Z u, w135607 H μ ⊤ Z ∧ w231902 H (w476069.w095070 ⊤ μ) u ∧ w686899 p k u 1 ∧ G = w237790 p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ v885827 p H μ σ N, ∃ G', w102026 p H μ ⊤ G' ∧ w697109 φ G G' (x.map (z.comp U.j))
def w367044 : Prop := w063171 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : w151962 _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.v364617 p H μ Λ' → (∀ i, w373940 H a a' (a.d i) (RingHom.id R) η Γ) → w664428 p H a' a.φ η G' → w697109 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    w590302 p A → Lift p φ → w664428 p H a φ z G₁ → w664428 p H a' φ (z.comp η) G₂ → w697109 φ G₁ G₂ (Γ.map z)
def w579864 : Prop := w063171 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : w151962 n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → w427199 n (MvPowerSeries ι A)) Γ', w590302 p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, w925180 H μ (Γ s) ∧ ∀ d : w927134 (MvPowerSeries ι A), (∀ c, d (C c) = 0) → w373940 H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def w720344 : Prop := w921096 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun {p} e _ => ∀ N, (∀ Γ : w427199 e.s.N e.W, w938593 p e.H (w476069.w095070 ⊤ e.μ) N Γ → w686899 p (2 * N + 1) (Γ.map e.w836620) Γ →
    ∃ x ∈ v885827 p e.H e.μ e.w836620 N, ∃ g, v298013 e.H.L g ∧ Γ * w237790 p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (w427199 e.s.N e.W), ↑s ⊆ v885827 p e.H e.μ e.w836620 N ∧ ∀ x ∈ v885827 p e.H e.μ e.w836620 N, ∃! x', x' ∈ s ∧
    ∃ g : w427199 e.s.N e.W, IsUnit g ∧ x = g * x'
def w890962 : Prop := w921096 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, w733712 p φ φ (RingHom.id O) →
  w135607 e.H e.μ ⊤ Z → w231902 e.H (w476069.w095070 ⊤ e.μ) u → w686899 p (4 * N + 1) u 1 → IsUnit (w644965 e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (w237790 p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ v885827 p e.H e.μ e.w836620 N, ∃ g, v298013 e.H.L g ∧
    w684781 φ (w237790 p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def w015778 : Prop := w921096 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (w427199 e.s.N e.W)), ↑S ⊆ w619142 e.H e.μ e.w836620 →
  (∀ g ∈ w619142 e.H e.μ e.w836620, w686899 p k g 1 ∨ g ∈ w476069.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    w609625 e.H π i ∧ (∀ ν (u : e.Wˣ), w943703 e.H π i ν → e.w836620 u = u → w686899 p 1 (h * e.H.w857491 ν u) (e.H.w857491 ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = w619142 e.H e.μ e.w836620
end w581521.w556393
