import P.M51321
import P.M17284

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846 NumberField
open w692049 (w793557 v080436 Eqv w277309 w962158 w269440)
open w306800 (w528174 w943200 w799124)

variable {D : w063846} {p : ℕ} [Fact p.Prime]
def w294958 {n : ℕ} (L : w148367 n) {F : Type} [Field F] [CharZero F] (g : w427199 n F) : Prop :=
  g.map (algebraMap F (AlgebraicClosure F)) ∈ Submonoid.closure
    {u | ∃ x, IsNilpotent (ad L (AlgebraicClosure F) x) ∧ u = IsNilpotent.exp (ad L (AlgebraicClosure F) x)}
def w260610 : Prop := w632955 fun {D _ p _} e c => (∀ g ∈ e.w611110, ∀ q, w294958 D.L (g.map (· q))) ∧
  ∀ g ∈ w234091 D p, Lie.v298013 D.L g ∧ g ^ c ∈ e.w611110
def w074782 : Prop := ∀ (D : w063846) 𝔱 x, w871026 D 𝔱 x → (∀ δ, w036862 D 𝔱 δ → (∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) →
  ∀ (F : Type) [Field F] [CharZero F] (g : w427199 D.n F), w294958 D.L g → g * δ.map Rat.cast = δ.map Rat.cast * g →
    ∀ a ∈ 𝔱, (g *ᵥ fun i => (a i : F)) = fun i => (a i : F)) ∧
  ∃ t, w684624 t ∈ 𝔱 ∧ D.n ≤ (minpoly ℚ (ad D.L ℚ (w684624 t))).natDegree - 1 + Module.finrank ℚ 𝔱
def w878625 (a : w427199 D.n (w119390 p)) (𝔱 : w508236 D.n) (g : w427199 D.n (w119390 p)) : Prop := ∀ x ∈ 𝔱, (a * g) *ᵥ a⁻¹ *ᵥ w929975 p x = w929975 p x
def w253276 {C : D.v410370} (e : w579524 D C p) (γ : w427199 D.n (w119390 p)) (θ : w427199 D.n ℚ) (a : w427199 D.n (w119390 p)) (𝔱 : w508236 D.n) : Prop :=
  a ∈ w784683 D p 3 ∧ (∃ x, w871026 D 𝔱 x) ∧ ∀ g ∈ e.w611110, (g * γ = γ * g ∧ g * w342685 p θ = w342685 p θ * g ↔ w878625 a 𝔱 g) ∧
    ∀ g' ∈ e.w611110, w878625 a 𝔱 g → w878625 a 𝔱 g' → g * g' = g' * g
def w294459 (p : ℕ) (U : w508236 D.n) : Submodule (w119390 p) (w295602 D.n (w119390 p)) := Submodule.span (w119390 p) (w929975 p '' (U : Set (w295602 D.n ℚ)))
def w177507 : Prop := w632955 fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → v893965 D U t y →
  C.w180751 e.v.σ y y u → w977758 u γ → w217210 r₀ (u r₀) 1 → w799124 r₀ u t → w385834 D t θ N → a ∈ w784683 D p 3 → w871026 D 𝔱 x → w878625 a 𝔱 γ → 0 < f →
  w036862 D 𝔱 δ → w342685 p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : w427199 D.n ℚ), 0 < m ∧ w036862 D 𝔱 θ' ∧ w342685 p θ' * a = a * w342685 p θ ^ m) →
  w253276 e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ w929975 p z ∈ w294459 p U) ∧ ∀ g ∈ e.w611110, w878625 a 𝔱 g → g *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) ∧
    ∀ z ∈ U, g *ᵥ w929975 p z ∈ w294459 p U
def w403261 : Prop := w280036 → w632955 fun {D _ p _} e c => ∀ (P : w300491 e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), w053045 P b γ → Nat.Coprime N p →
  w933418.w940399 D D N θ → w933418.v159054 θ P.y = P.y → w342685 p θ * γ = γ * w342685 p θ → w253276 e γ θ a 𝔱 → w036862 D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → w962158 (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, w728383 P γ η j' ∧ w878625 a 𝔱 η ∧ w541669 N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ w280789 D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def w472343 : Prop := w632955 fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ w476069.G e.H ⊤ e.W.toSubring, ∀ (E : w387038 e) (δ : w427199 D.n ℚ) x (N : ℕ),
  e.v261831 Λ ϱ → e.w036862 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * w933418.v083616 δ →
  x ∈ D.X → w933418.w940399 D D N δ → w933418.v159054 δ x = x → ∃ w457498, ∃ B : ℕ, e.v261831 Λ w457498 ∧ (∀ g, e.w036862 ϱ g → e.w036862 w457498 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (w457498 i i') ≤ p ^ B
def w766569 : Prop := w632955 fun {D _ p _} e c => ∀ (P : w300491 e) b γ (S : Submonoid (w427199 D.n (w119390 p))) (N : ℕ), w053045 P b γ →
  (∀ η ∈ S, η ∈ e.w611110 ∧ v035323 P (P.v475459 η) ∧ η * γ = γ * η ∧ w541669 N η) → (S : Set (w427199 D.n (w119390 p))).encard ≤ p ^ c
def w301010 : Prop := w632955 fun {D C p _} e c => ∀ (P : w300491 e) b γ u t θ N (w : ℕ → w473129 D.n) w' 𝔱 U x, w053045 P b γ →
  C.w180751 e.v.σ P.y P.y u → w977758 u γ → Nat.Coprime N p → w385834 D t θ N → ad D.L ℝ P.y *ᵥ w729349 (w684624 t) = 0 →
  w977758 (fun M => (w M).1) w' → w253276 e γ θ w'⁻¹ 𝔱 → x ∈ D.v460018 U P.y → (∀ z ∈ 𝔱, w' *ᵥ w929975 p z ∈ w294459 p U) →
  (∀ M, v080436 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) → w692049.Sub p ((N * p) ^ c) U t P.y x u w 𝔱
def w259772 : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → w632955 fun {_ C p _} e c => ∀ (P : w300491 e) b γ u E f x w 𝔱 δ₀ δ, w053045 P b γ →
  C.w180751 e.v.σ P.y P.y u → w977758 u γ → w528174 C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → w692049.w137743 p (p ^ c) u w δ
def w277387 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ 𝔱 x δ₀ δ (N N' : ℕ), w871026 D 𝔱 x → w036862 D 𝔱 δ₀ → w036862 D 𝔱 δ → w962158 N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, w962158 (d * N') δ)

def w870567 (S : w911996) : Prop := w280036 → ∀ D, Top.w976102 D → Lie.v114827 D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : w295602 D.n ℤ) (B : ℕ), w943200 D r₀ y → (S.C D).w231743 k y → (S.C D).v489348 k y η → v893965 D U t y → D.v699124 U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : w793557 p) γ, w293723.w686899 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).w180751 v.σ y y γ → w217210 r₀ (γ r₀) 1 → w799124 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        w692049.Sub p E U t y x γ w 𝔱
def Core (S : w911996) : Prop := w007045 S ∧ w220669 S ∧ w028416 ∧ w278467 ∧ w993993 ∧ w883958 ∧ w260610 ∧ w006228 ∧ w275580 ∧ w846528 ∧ w306342 ∧ w804198 ∧ w637745 ∧ w865545 ∧ w635800 ∧
  w074782 ∧ w277387 ∧ w453838 ∧ w049651 ∧ w700457
def w211064 : Prop := ∀ S, Core S → w510760 → w259772 → w293723.w021439 S
def w250451 : Prop := ∀ S, Core S → w461908 S → w231710 S → w889346 → w177507 → w403261 → w472343 → w301010 → w870567 S

end w581521.w380013
