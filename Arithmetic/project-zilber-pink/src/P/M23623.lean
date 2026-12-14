import P.M61568
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 v080436 Eqv w277309)
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p}
def w790026 (S : w911996) : Prop := ∀ D, Top.w976102 D → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 (w399838.Y.w943200 D)) (w399838.Y.v836415 1) w399838.Y.w943200 fun (g : w837581 D (S.C D)) => w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 (w399838.Y.w943200 D)) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 (w399838.Y.w943200 D)) (w399838.Y.v836415 1) w399838.Y.w943200 fun (ζ : ℂ) => IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (v : w793557 p),
  c < p → w293723.w686899 v → v.σ ζ = ζ → ∃ e : w579524 D (S.C D) p, e.v = v ∧ e.tow837581 = g
def w181655 : Prop := w786381 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, w933418.Lift a φ) ∧ ∀ φ, w933418.Lift a φ →
  (e.v157470 a φ).v364617 p e.H e.μ ⊤ ∧ ∀ φ', w933418.Lift a φ' → ∀ (A : Type) [CommRing A] (ψ : A →+* A) x G, w590302 p A → Lift p ψ →
    w664428 p e.H (e.v157470 a φ) ψ x G → w664428 p e.H (e.v157470 a φ') ψ x G
def w843167 : Prop := w786381 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun {D C p _} e c => (∀ S ∈ ({w234091 D p, e.w611110} ∪ {S | ∃ M, S = w784683 D p M} : Set (Set _)), 1 ∈ S ∧
    ∀ a ∈ S, IsUnit a ∧ a⁻¹ ∈ S ∧ ∀ b ∈ S, a * b ∈ S) ∧ e.w611110 ⊆ w234091 D p ∧
  (∀ a ∈ w234091 D p, (∃ N, w541669 N a) ∧ ∃ d α, Nat.Coprime d p ∧ w933418.w940399 D D d α ∧ (w342685 p α)⁻¹ * a ∈ w784683 D p 3) ∧
  (∀ y y' u, C.w180751 e.v.σ y y' u → ∃ u' ∈ w784683 D p 3, w977758 u u') ∧
  ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (h : w295602 D.n ℚ_[q.1.1]), w306800.w873665 D q.1.1 h → ∃ τ ∈ e.w611110,
    (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : w295602 D.n ℚ_[q.1.1]) (i : ℤ), ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
      τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
def w450873 : Prop := w786381 (w185926 := (w399838.Y.v836415 11)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => (∀ P : w300491 e, P.v364617 → v035323 P P ∧ (∃ E c x, w588642 (⟨P.y, P.a, E⟩ : w300491 e) c x 1) ∧
    (∃ Q b, v035323 P Q ∧ w704268 Q 1 b) ∧ ∀ k ∈ w784683 D p 3, v035323 P (P.v475459 k) → k = 1) ∧
  (∀ P Q : w300491 e, (Eq P Q → Eq Q P) ∧ (v035323 P Q → v035323 Q P ∧ (∀ T, v035323 Q T ∨ Eq Q T → v035323 P T) ∧
    ∀ η ∈ w234091 D p, v035323 (P.v475459 η) (Q.v475459 η))) ∧
  ∀ (P : w300491 e) c x h, w588642 P c x h → (∀ η ∈ e.w611110, ∃ c' x' h', w588642 (P.v475459 η) c' x' h') ∧ (∀ Q c' x' h', v035323 P Q → w588642 Q c' x' h' →
      ∃ x'' h'', w588642 Q c x'' h'' ∧ ∀ f, e.v.ν (x'' f - x f).1 < 1) ∧ (∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h',
      ∃ Q, v035323 P Q ∧ w588642 Q c x' h') ∧ (∀ Q, v035323 P Q → w588642 Q c x h → Eq P Q) ∧
    ∀ η ∈ e.w611110, ∀ c' x' h', w588642 (P.v475459 η) c' x' h' → ∃ k ∈ w476069.G e.H ⊤ e.w.V.toSubring, w925180 e.H e.μ k ∧ h = h' * k
def w030203 : Prop := w786381 (w185926 := (w399838.Y.v836415 13)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => (∀ P Q : w300491 e, w625294 P Q → w625294 Q P ∧ (∀ T, w625294 Q T ∨ Eq Q T → w625294 P T) ∧
    (∀ η ∈ e.w611110, w625294 (P.v475459 η) (Q.v475459 η)) ∧ (∀ g, w625294 (P.v099498 g) (Q.v099498 g)) ∧
    ∀ c x h c' x' h', w588642 P c x h → w588642 Q c' x' h' → IsUnit h → w925180 e.H e.μ (h⁻¹ * h') → Eq P Q) ∧
  ∀ (P : w300491 e) h b, w704268 P h b → w625294 P P ∧ (∃ k ∈ w476069.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.w857491 e.μ e.ϖ) ∧
    (∀ η ∈ e.w611110, ∃ h', w704268 (P.v475459 η) h' b ∧ e.w660190 h h') ∧
    (∀ g ∈ w476069.G e.H ⊤ ⊤, w704268 (P.v099498 g) (g * h) (g * b * (g.map e.σ)⁻¹)) ∧
    (∀ Q h' b', w704268 Q h' b' → (w625294 P Q → b = b' ∧ e.w660190 h h') ∧ (v035323 P Q → ∃! g, g ∈ w476069.G e.H ⊤ ⊤ ∧ w625294 P (Q.v099498 g))) ∧
    ∀ Z, w135607 e.H e.μ ⊤ Z → (∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) →
      ∃ Q c x h', w625294 P Q ∧ w588642 Q c x h' ∧ w925180 e.H e.μ (h'⁻¹ * (e.C h * ex e.H Z))
def w507043 : Prop := w786381 (w185926 := (w399838.Y.v836415 11)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ (f : ℕ) (P : w300491 e), (∀ c x h, w588642 P c x h → ∃ P', w773707 (e.v.σ ^ f) P P') ∧
  ∀ P', w773707 (e.v.σ ^ f) P P' → (∀ Q Q', w773707 (e.v.σ ^ f) Q Q' → (Eq P Q → Eq P' Q') ∧ (v035323 P Q → v035323 P' Q') ∧ (w625294 P Q → w625294 P' Q')) ∧
    (∀ η ∈ e.w611110, w773707 (e.v.σ ^ f) (P.v475459 η) (P'.v475459 η)) ∧
    (∀ g, w773707 (e.v.σ ^ f) (P.v099498 g) (P'.v099498 (g.map (e.σ ^ f : e.K ≃+* e.K)))) ∧
    (∀ P'', w773707 e.v.σ P' P'' → w773707 (e.v.σ ^ (f + 1)) P P'') ∧
    ∀ h b, w704268 P h b → w704268 P' (h.map (e.σ ^ f : e.K ≃+* e.K)) (b.map (e.σ ^ f : e.K ≃+* e.K))
def w419137 : Prop := w786381 (w185926 := (w399838.Y.v836415 14)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → w300491 e) (a : ι → w427199 D.n (w119390 p)),
  v080436 p M → (M * N * p) ^ c < s.card → θ ∈ w234091 D p → (∀ i ∈ s, w146112 (P i) γ ∧ v035323 (P i) ((P i).v475459 θ) ∧
    a i ∈ w234091 D p ∧ w541669 1 ((a i)⁻¹ * γ * a i) ∧ w541669 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ w784683 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.w611110 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ v035323 ((P i).v475459 η) (P j)
def w649049 : Prop := w786381 (w185926 := (w399838.Y.v836415 13)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ Λ (P : w300491 e) h b h', w704268 P h b → e.w660190 h h' → h' ∈ w476069.G e.H Λ ⊤ →
  (∃ k ∈ w476069.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.w857491 e.μ e.ϖ) → ∃ Δ : v930162 Λ P, Δ.h = h'
def w998329 (S : w911996) : Prop := ∀ D, Top.w976102 D → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 (w399838.Y.w943200 D)) (w399838.Y.v836415 3) w399838.Y.w943200 fun (c : ℕ) => w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 (w399838.Y.w943200 D)) (w399838.Y.v836415 3) w399838.Y.w943200 fun (ζ : ℂ) => 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : w793557 p) x 𝔱 (f : ℕ) u,
  c < p → v.σ ζ = ζ → c ∣ f → w871026 D 𝔱 x →
  (S.C D).w180751 (v.σ ^ f) x x u → ∃ δ, w036862 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, v080436 p M → Eqv p M δ (w277309 (u M))
def w321245 : Prop := ∀ (D : w063846) (r₀ : ℕ), 0 < r₀ → w399838.Y.w213904 ((w399838.Y.w943200 D).v873474 (w399838.Y.w943200 r₀)) (w399838.Y.v836415 4) w399838.Y.w943200 fun (c : ℕ) => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] x 𝔱 δ' (g : w427199 D.n (w119390 p)) (f : ℕ),
  0 < f → w871026 D 𝔱 x → w036862 D 𝔱 δ' → Lie.v298013 D.L g → (∀ a ∈ 𝔱, (g *ᵥ fun i _ => (a i : ℚ_[_])) = fun i _ => (a i : ℚ_[_])) →
  g ^ f = w342685 p δ' → ∃ δ, w036862 D 𝔱 δ ∧ δ ^ f = δ' ^ c ∧ ∀ q, q.1.1 ∣ r₀ → (w342685 p δ).map (· q) = (g ^ c).map (· q)
end w581521.w380013
