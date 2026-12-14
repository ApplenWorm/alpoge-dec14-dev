import P.M30939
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
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p}
section
variable {L : ℕ} (a a' : w933418.w289150 e.w 𝒞 e.s L) {A : Type} [CommRing A]
variable (r : w682062 e.toLoc)
end
variable {r : w682062 e.toLoc} {N : ℕ} (𝔞 : w691908 r N)
def w672527 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (Q : ∀ {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D 𝒞 p), w682062 e.toLoc → ℕ → Prop) : Prop :=
  w786381 (w185926 := w185926) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem w672527.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {Q} (w689790 : w672527 (w185926 := w405377) (Sₜ := w622147) Q) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w672527 (w185926 := w185926) (Sₜ := Sₜ) Q := w581521.w380013.w786381.up w689790
def w899183 : Prop := w786381 (w185926 := (w399838.Y.v836415 9)) (Sₜ := w399838.Y.w632472.top) fun e _ => w608355 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  w933418.Over c a' η g 1 → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) → w682678 e c j x' →
  w760293 e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → w760293 e N a c κ j x x' Γ
def w334143 : Prop := w786381 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (v017302 e N a a' κ j x x' Γ → v017302 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → v017302 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → v017302 e N a a' κ j x x' Γ) ∧
    (v795985 p β → IsRegular (p : B) → w760293 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → w760293 e N a a' κ j x x' Γ)) ∧
  (w760293 e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), w760293 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (w590302 p A → v017302 e N a a' κ j x x' Γ ∧ w925180 e.H e.μ Γ) ∧ (∀ κ', w929197 L κ κ' → w760293 e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ w784683 D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ w784683 D p 3 →
      w933418.w940399 D D d α → w933418.w940399 D D d α' → w933418.Over a b η g α → w933418.Over a' b' η' g' α' → κ' * w342685 p α = w342685 p α' * κ →
      w760293 e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def w223634 : Prop := w786381 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → w933418.w940399 D D d α →
  w933418.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, w590302 p A → Lift p φ →
    (w773156 a φ G x (k * g.1.map x) ↔ w773156 b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, w544874 p I π → v974137 (Ideal.span {π}) x x' →
    w964814 a I x x' Y → w964814 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def w732125 : Prop := w672527 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e r _ => w473265 e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, w967104 a a' r N κ f f' (k'⁻¹ * Γ * k) → w938593 p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), w231902 e.H ⊤ l ∧ w925180 e.H e.μ l) →
  r.w875754 ⊤ j Γ → 2 * j ≤ d → ∀ (i : w413510 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, v974137 (Ideal.span {π}) (i.comp f') x' ∧ w964814 a' (Ideal.span {u}) (i.comp f') x' Y ∧
    w760293 e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.w820043 d t ev → ∃ α y, w279396 e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def w008462 : Prop := w672527 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) (P : w300491 e), w196953 P 𝔞.h 𝔞.b → P.a ∈ w784683 D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.w662836 (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.v155653 a a' x x' P Q
def w454640 : Prop := w672527 (w185926 := (w399838.Y.v836415 17)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) (M : ℕ) (P Q : w300491 e), M.Coprime p → w196953 P 𝔞.h 𝔞.b → 𝔞.w588642 M P Q →
  P.a ∈ w784683 D p 3 → Q.a ∈ w784683 D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.w662836 x P.y E → a'.w662836 x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.v155653 a a' x₀ x₀' P Q
def w420433 : Prop := w672527 (w185926 := (w399838.Y.v836415 21)) (Sₜ := w399838.Y.w632472.top) fun e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) (P : w300491 e), w196953 P 𝔞.h 𝔞.b → (∃ Q, 𝔞.v568754 P Q) ∧
  ∀ Q Q', 𝔞.v568754 P Q → 𝔞.v568754 P Q' → Eq Q Q'
def w452787 : Prop := w786381 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w473265 e → w608355 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ w784683 D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, w590302 p B → Lift p ψ →
  v795985 p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  w394300 e a ψ x G → w394300 e a' ψ x' G' → IsUnit (w644965 e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → w135607 e.H e.μ ⊤ Z →
  w925180 e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  w758121 a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → w758121 a a' N κ i x x' Γ
def w480431 : Prop := w672527 (w185926 := (w399838.Y.v836415 12)) (Sₜ := w399838.Y.w632472.top) fun e r _ => w473265 e → ∀ N (𝔞 𝔟 : w691908 r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.v568754 P Q → 𝔟.v568754 P Q
def w627122 : Prop := w672527 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) P Q P' Q' h h' G₀', 𝔞.v568754 P Q → w625294 P P' → w625294 Q Q' → w196953 P' h 𝔞.b →
  e.w696482 ⊤ 𝔞.b h' G₀' → e.w660190 𝔞.h' h' → w196953 Q' (e.w539019 𝔞.b N h') 𝔞.b → ∃ 𝔟 : w691908 r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.v568754 P' Q'
def w324113 : Prop := w786381 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ (P : w300491 e) h b, (w196953 P h b → (∃ G, e.w696482 ⊤ b h G) ∧ (∀ Q, Eq P Q → w196953 Q h b) ∧
    (∀ η ∈ e.w611110, w196953 (P.v475459 η) h b) ∧ ∀ N h' G, e.w696482 ⊤ b h' G → e.w696482 ⊤ b (e.w539019 b N h') (G.map (e.w836620 ^ N : _ →+* _))) ∧
  ∀ h' G, w704268 P h b → e.w660190 h h' → e.w696482 ⊤ b h' G → ∃ Q, w625294 P Q ∧ w196953 Q h' b
def w429244 : Prop := w672527 (w185926 := (w399838.Y.v836415 19)) (Sₜ := w399838.Y.w632472.top) fun e r _ => w473265 e → ∀ N (𝔞 : w691908 r N) P Q, 𝔞.v568754 P Q → (∀ η ∈ e.w611110, 𝔞.v568754 (P.v475459 η) (Q.v475459 η)) ∧
  ∀ g ∈ w476069.G e.H ⊤ ⊤, ∃ 𝔟 : w691908 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.v568754 (P.v099498 g) (Q.v099498 g)
def w755370 : Prop := w672527 (w185926 := (w399838.Y.v836415 12)) (Sₜ := w399838.Y.w632472.top) fun e r _ => ∀ N (𝔞 : w691908 r N) P Q P' Q', 𝔞.v568754 P Q → w773707 e.v.σ P P' → w773707 e.v.σ Q Q' →
  ∃ 𝔟 : w691908 r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.v568754 P' Q'
def w987301 : Prop := w672527 (w185926 := (w399838.Y.v836415 20)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e r c => w473265 e → ∀ N P h b h' Q Λ (Δ : v930162 Λ P) (Δ' : v930162 Λ Q), w704268 P h b → w744239 r N P h' Q →
  e.w698149 Λ e.μ b Δ.h → e.w698149 Λ e.μ b h' → ∃ U U' ev w521630 g, Δ.w662836 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.w662836 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' w521630 g ∧ w737117 (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
end w581521.w380013
