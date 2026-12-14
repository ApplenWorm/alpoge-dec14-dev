import P.M80093
import P.M86607
import P.M25263
import P.M59617
import P.M23623
import P.M73960
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846 NumberField
open w692049 (w793557 v080436 Eqv w277309 w962158 w269440)
open w306800 (w528174 w943200 w799124)
variable {D : w063846} {p : ℕ} [Fact p.Prime]
def w156485 : Prop := w786381 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e c => (∀ g ∈ e.w611110, ∀ q, w294958 D.L (g.map (· q))) ∧
  ∀ g ∈ w234091 D p, Lie.v298013 D.L g ∧ g ^ c ∈ e.w611110
def w874864 : Prop := w786381 (w185926 := (w399838.Y.v836415 11)) (Sₜ := w399838.Y.w632472.top) fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → v893965 D U t y →
  C.w180751 e.v.σ y y u → w977758 u γ → w217210 r₀ (u r₀) 1 → w799124 r₀ u t → w385834 D t θ N → a ∈ w784683 D p 3 → w871026 D 𝔱 x → w878625 a 𝔱 γ → 0 < f →
  w036862 D 𝔱 δ → w342685 p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : w427199 D.n ℚ), 0 < m ∧ w036862 D 𝔱 θ' ∧ w342685 p θ' * a = a * w342685 p θ ^ m) →
  w253276 e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ w929975 p z ∈ w294459 p U) ∧ ∀ g ∈ e.w611110, w878625 a 𝔱 g → g *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) ∧
    ∀ z ∈ U, g *ᵥ w929975 p z ∈ w294459 p U
def w471068 : Prop := w280036 → w786381 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e c => ∀ (P : w300491 e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), w053045 P b γ → Nat.Coprime N p →
  w933418.w940399 D D N θ → w933418.v159054 θ P.y = P.y → w342685 p θ * γ = γ * w342685 p θ → w253276 e γ θ a 𝔱 → w036862 D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → w962158 (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, w728383 P γ η j' ∧ w878625 a 𝔱 η ∧ w541669 N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ w280789 D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def w117847 : Prop := w786381 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ w476069.G e.H ⊤ e.W.toSubring, ∀ (E : w387038 e) (δ : w427199 D.n ℚ) x (N : ℕ),
  e.v261831 Λ ϱ → e.w036862 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * w933418.v083616 δ →
  x ∈ D.X → w933418.w940399 D D N δ → w933418.v159054 δ x = x → ∃ w457498, ∃ B : ℕ, e.v261831 Λ w457498 ∧ (∀ g, e.w036862 ϱ g → e.w036862 w457498 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (w457498 i i') ≤ p ^ B
def w455117 : Prop := w786381 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e c => ∀ (P : w300491 e) b γ (S : Submonoid (w427199 D.n (w119390 p))) (N : ℕ), w053045 P b γ →
  (∀ η ∈ S, η ∈ e.w611110 ∧ v035323 P (P.v475459 η) ∧ η * γ = γ * η ∧ w541669 N η) → (S : Set (w427199 D.n (w119390 p))).encard ≤ p ^ c
def w827067 : Prop := w786381 (w185926 := (w399838.Y.v836415 16)) (Sₜ := w399838.Y.w632472.top) fun {D C p _} e c => ∀ (P : w300491 e) b γ u t θ N (w : ℕ → w473129 D.n) w' 𝔱 U x, w053045 P b γ →
  C.w180751 e.v.σ P.y P.y u → w977758 u γ → Nat.Coprime N p → w385834 D t θ N → ad D.L ℝ P.y *ᵥ w729349 (w684624 t) = 0 →
  w977758 (fun M => (w M).1) w' → w253276 e γ θ w'⁻¹ 𝔱 → x ∈ D.v460018 U P.y → (∀ z ∈ 𝔱, w' *ᵥ w929975 p z ∈ w294459 p U) →
  (∀ M, v080436 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) → w399838.w814828.w590871 (w399838.w814828.v817012 D.n) p ((N * p) ^ c) U t P.y x u w 𝔱
def w237849 : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → w786381 (w185926 := (w399838.Y.v836415 16)) (Sₜ := (w399838.Y.w943200 r₀).v873474 (w399838.Y.w943200 c₁)) fun {_ C p _} e c => ∀ (P : w300491 e) b γ u E f x w 𝔱 δ₀ δ, w053045 P b γ →
  C.w180751 e.v.σ P.y P.y u → w977758 u γ → w528174 C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → w399838.w814828.w283410 p (p ^ c) δ
def w248446 : Prop := ∀ D : w063846, w399838.Y.w213904 (w399838.Y.w943200 D) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ 𝔱 x δ₀ δ (N N' : ℕ), w871026 D 𝔱 x → w036862 D 𝔱 δ₀ → w036862 D 𝔱 δ → w962158 N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, w962158 (d * N') δ)
def w979986 (S : w911996) : Prop := w280036 → ∀ D, Top.w976102 D → Lie.v114827 D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 (w399838.Y.w943200 r₀))) (w399838.Y.v836415 37) w399838.Y.w943200 fun (c : ℕ) => w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 (w399838.Y.w943200 r₀))) (w399838.Y.v836415 37) w399838.Y.w943200 fun (c' : ℕ) => 0 < c ∧
  ∀ y k η U (t : w295602 D.n ℤ) (B : ℕ), w943200 D r₀ y → (S.C D).w231743 k y → (S.C D).v489348 k y η → v893965 D U t y → D.v699124 U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : w793557 p) γ, w293723.w686899 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).w180751 v.σ y y γ → w217210 r₀ (γ r₀) 1 → w799124 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        w399838.w814828.w590871 (w399838.w814828.v817012 D.n) p E U t y x γ w 𝔱
def w517117 (S : w911996) : Prop := w790026 S ∧ w998329 S ∧ w321245 ∧ w072480 ∧ w843167 ∧ w450873 ∧ w156485 ∧ w686063 ∧ w982080 ∧ w546799 ∧ w452914 ∧ w862093 ∧ w771690 ∧ w881538 ∧ w359152 ∧
  w074782 ∧ w248446 ∧ w966139 ∧ w030203 ∧ w700457
def w813199 : Prop := ∀ S, w517117 S → w406150 → w237849 → w293723.w470206 S
def w789250 : Prop := ∀ S, w517117 S → w233547 S → w165244 S → w408255 → w874864 → w471068 → w117847 → w827067 → w979986 S
end w581521.w380013
