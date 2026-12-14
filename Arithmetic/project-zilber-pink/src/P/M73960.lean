import P.M51321
import P.M86607
import P.M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 v080436 Eqv w277309 w962158)
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p}
def w686063 : Prop := w786381 (w185926 := (w399838.Y.v836415 14)) (Sₜ := w399838.Y.w632472.top) fun {_ C _ _} e _ => ∀ y u, w306800.w767388 C e.v y → C.w180751 e.v.σ y y u →
  ∃ E b γ, w977758 u γ ∧ w053045 (⟨y, 1, E⟩ : w300491 e) b γ
def w982080 : Prop := w786381 (w185926 := (w399838.Y.v836415 14)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e c => ∀ (P : w300491 e) b γ, w053045 P b γ → w146112 P γ ∧
  (∀ η j, v568754 P η j → (∀ η' j', v568754 P η' j' → v568754 P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ w476069.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ w728383 P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.w611110, v035323 P (P.v475459 η) → ∃ j, v568754 P η j
def w458808 : Prop := w786381 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ (P : w300491 e) b γ, w053045 P b γ → ∀ q, w744042 (γ.map (· q))
def w546799 : Prop := w786381 (w185926 := (w399838.Y.v836415 36)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ (P : w300491 e) b γ, w053045 P b γ → w744042 b ∧ ∀ η j, w728383 P γ η j → w744042 j
def w359152 : Prop := ∀ D : w063846, w399838.Y.w213904 (w399838.Y.w943200 D) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ y ∈ D.X, ∀ (t : w295602 D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, w385834 D t θ N
def w452914 : Prop := w786381 (w185926 := (w399838.Y.v836415 16)) (Sₜ := w399838.Y.w632472.top) fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : w300491 e) b γ u, 2 < q.1.1 → w053045 P b γ →
  C.w180751 e.v.σ P.y P.y u → w977758 u γ → w306800.w943200 D q.1.1 P.y → w217210 q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.w611110, v035323 P (P.v475459 η) ∧ η * γ = γ * η ∧ w280789 D q η) ∧ ∀ t θ N, Nat.Coprime N p → w385834 D t θ N →
    ad D.L ℝ P.y *ᵥ w729349 (w684624 t) = 0 → w306800.w799124 q.1.1 u t → ∃ η ∈ e.w611110, v035323 P (P.v475459 η) ∧ η * γ = γ * η ∧ w280789 D q η ∧
      η *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) ∧ w291098 ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, w541669 ((q.1.1 * N) ^ j) η
def w862093 : Prop := w921096 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ (b : w427199 e.s.N e.K) (s : Finset (w427199 e.s.N e.K)), b ∈ w476069.G e.H ⊤ ⊤ → w744042 b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ w476069.G e.H ⊤ e.W.toSubring ∧ w744042 j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.v261831 ⊤ ϱ ∧ e.w036862 ϱ b ∧ ∀ j ∈ s, e.w036862 ϱ j
def w771690 : Prop := w786381 (w185926 := (w399838.Y.v836415 14)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e c => ∀ c₀ Y, w702952 e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), w053045 P b γ → e.w698149 Λ e.μ b 1 → e.v261831 Λ ϱ →
  e.w036862 ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, v424760 Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def w881538 : Prop := w786381 (w185926 := (w399838.Y.v836415 11)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ (Z : w300491 e) c x h η j q, w588642 Z c x h → Lie.v298013 e.H.L h → η ∈ e.w611110 →
  j ∈ w476069.G e.H ⊤ ⊤ → Eq (Z.v475459 η) (Z.v099498 j) →
  w280789 D q η → ∃ 𝔱 δ d, w871026 D 𝔱 Z.y ∧ w036862 D 𝔱 δ ∧ Nat.Coprime d p ∧ w933418.w940399 D D d δ ∧ w342685 p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * w933418.v083616 δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.w611110, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ w929975 p a = w929975 p a) ∧
    ∀ ϱ, e.v261831 ⊤ ϱ → e.w036862 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ w476069.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.w036862 ϱ j'
def w233547 (S : w911996) : Prop := ∀ D, Top.w976102 D → Lie.v114827 D.L → ∀ (g : w837581 D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 ((w399838.Y.w943200 g).v873474 (w399838.Y.w943200 ζ)))) (w399838.Y.v836415 14) w399838.Y.w943200 fun (c : ℕ) =>
  ∀ y k η U t (B : ℕ), (S.C D).w231743 k y →
  (S.C D).v489348 k y η → v893965 D U t y → D.v699124 U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : w579524 D (S.C D) p), e.tow837581 = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → w306800.w767388 (S.C D) e.v y ∧ ∀ (P : w300491 e) b γ, P.y = y → w053045 P b γ →
        ∃ E b' Λ, w053045 (⟨y, 1, E⟩ : w300491 e) b' γ ∧ w714334 U t Λ (⟨y, 1, E⟩ : w300491 e)
def w408255 : Prop := w786381 (w185926 := (w399838.Y.v836415 18)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ U t Λ (P : w300491 e) b γ η j ϱ, v893965 D U t P.y → w714334 U t Λ P → w053045 P b γ → w728383 P γ η j →
  η *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) → (∀ a ∈ U, η *ᵥ w929975 p a ∈ Submodule.span (w119390 p) (w929975 p '' (U : Set (w295602 D.n ℚ)))) →
  e.v261831 ⊤ ϱ → e.w036862 ϱ b → e.w036862 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ w476069.G e.H Λ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) ∧ ∃ w457498, e.v261831 Λ w457498 ∧ ∀ g, e.w036862 ϱ g → e.w036862 w457498 g
def w406150 : Prop := w786381 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {_ C _ _} e _ => ∀ j, ∃ a, w448691 C e.v j a
def w165244 (S : w911996) : Prop := ∀ D, Top.w976102 D → Lie.v114827 D.L → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 (w399838.Y.w943200 D)) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (v : w793557 p) j, c < p →
  w448691 (S.C D) v j ((j * p + 2) ^ c)
def w966139 : Prop := w786381 (w185926 := (w399838.Y.v836415 19)) (Sₜ := w399838.Y.w632472.top) fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → w702952 e c₀ Y →
  v893965 D U t P.y → w714334 U t Λ P →
  w053045 P b γ → (∃ k ∈ w476069.G e.H Λ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) → v424760 Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → w448691 C e.v (2 * N) a →
  ∃ x ∈ D.v460018 U P.y, ∃ (w : ℕ → w473129 D.n) (w' : w427199 D.n (w119390 p)) (E : w387038 e), w' ∈ w784683 D p 3 ∧ w977758 (fun M => (w M).1) w' ∧
    w737117 (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, v080436 p M → (w M ∈ D.w499190 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        w692049.v155653 C e.v E' M P.y (v089970 (w M) x) ∧ w692049.v155653 C e.v E' M (v089970 (w M) x) P.y
end w581521.w380013
