import P.M33622
import P.M86607
import P.M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix MvPowerSeries
open w692049 (w555103)
section
variable (p : ℕ) {n l m : ℕ} (H : w555103 n l) (μ : Fin l → ℤ) (Λ : w476069.v574918 l) {A R : Type} [CommRing A] [CommRing R]
end
def w735131 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (Q : ∀ {p : ℕ} (e : Loc p), w682062 e → ℕ → Prop) : Prop := w921096 (w185926 := w185926) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem w735131.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {Q} (w689790 : w735131 (w185926 := w405377) (Sₜ := w622147) Q) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w735131 (w185926 := w185926) (Sₜ := Sₜ) Q := w581521.w380013.w921096.up w689790
def w527651 : Prop := w921096 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun e _ => Nonempty (w682062 e)
def w059330 : Prop := w735131 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ w544874 p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.w820043 d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.w820043 d t ev → ev y = 0) → y = 0
def w805504 : Prop := w735131 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : w413510 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def w701680 : Prop := w735131 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {p} _ r _ => ∀ n (c : w427199 n r.O) (B B' : w427199 n (w413510 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : w427199 n (w413510 1 _), c = c₀.map r.ι
def w035511 : Prop := w735131 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {p} e r _ => ∃ (φ₂ : w413510 2 e.W →+* _) (w273546 : Fin 2 → w413510 2 e.W →+* w413510 1 e.W) (pr : Fin 2 → w413510 1 e.W →+* w413510 2 e.W)
  (β : w413510 2 e.W →+* PowerSeries r.O), w090729 p e.w836620 φ₂ ∧ v795985 p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (w273546 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (w273546 i) = (w273546 i).comp φ₂ ∧ constantCoeff.comp (w273546 i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (w273546 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff
def w807187 : Prop := w453426 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : w427199 n A), w590302 p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (w684781 φ G γ N) ∧
    (∀ k, w231902 H Λ k → w925180 H μ γ → (w925180 H μ (k * γ) ↔ w925180 H μ k)) ∧
    ∀ m (ψ : w413510 m A →+* w413510 m A) G₁ w315772 Γ, w090729 p φ ψ → w676963 p H μ Λ ψ G G' γ G₁ w315772 Γ → Pair p H μ Λ ψ N G₁ w315772 Γ ∧
      G₁.map constantCoeff = G ∧ w315772.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def w755299 : Prop := w476069.w461842 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], w476069.v364617 c (⊤ : Subring A) → ∀ g : w427199 _ A,
  w231902 H Λ g → w476069.w095252 (IsLocalRing.maximalIdeal A) g 1 → g ∈ w476069.G H Λ ⊤
def w078335 : Prop := w453426 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : w427199 n B), w590302 p B → Lift p φ →
  w351772 p B → Pair p H μ Λ φ N G G' Γ → IsUnit (w644965 H μ G) → IsUnit (w644965 H μ G') →
  ∃ Z, w135607 H μ Λ Z ∧ w925180 H μ (ex H ((p : B) • Z) * w684781 φ G Γ N)
variable {p : ℕ} (e : Loc p)
def w966844 : Prop := w735131 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {p} e r c => ∀ Λ b, (∀ h, e.w698149 Λ e.μ b h → ∃ k ∈ w476069.G e.H Λ e.W.toSubring, ∃ G, e.w696482 Λ b (h * k) G) ∧
  (∀ h G, e.w696482 Λ b h G → b ∈ w476069.G e.H Λ ⊤ → e.w698149 Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.w698149 Λ e.μ b h → e.w696482 Λ b h G₀ → e.w696482 Λ b h' G₀' → e.w117227 N (h⁻¹ * h') →
    ∃ G G' Γ, w051209 e r Λ N b h h' G G' Γ ∧ w943908 (c * p) G ∧ w943908 c Γ
def w522381 : Prop := ∀ c₀ : ℕ, w735131 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w943200 c₀) fun {p} e r c => ∀ Λ N b h h' G G' Γ, w051209 e r Λ N b h h' G G' Γ →
  ∃ j, r.w875754 Λ j (w684781 r.φ₁ G Γ N) ∧ (w943908 (c₀ * p) G → w943908 c₀ Γ → j ≤ c * p ^ N)
def w772874 : Prop := w735131 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : w151962 _ m R) x G₂ (G : w427199 _ (w413510 1 e.W)) g, a.v364617 p e.H e.μ ⊤ →
  a.w943200 p → w419489 r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.v298013 e.H.L g →
  w102026 p e.H e.μ ⊤ G → w664428 p e.H a r.φ x G₂ → w697109 r.φ (G.map r.ι) G₂ g → ∃ f k, w889322 p e.H e.μ ⊤ a r.φ₁ G f k ∧
    w568236 e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)
end w581521.w380013
