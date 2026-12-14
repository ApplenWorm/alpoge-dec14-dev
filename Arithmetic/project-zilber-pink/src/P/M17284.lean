import P.M45598

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846 MvPolynomial

variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p) {M : ℕ} (N : ℕ) (a a' : w933418.w289150 e.w C e.s M)
  (κ : w427199 D.n (w119390 p)) {A : Type} [CommRing A] (j : e.W →+* A)
abbrev v667774 := MvPolynomial (a.R ⊕ a'.R ⊕ Fin e.s.N × Fin e.s.N) e.W
def val (x : a.R →+* A) (x' : a'.R →+* A) (Γ : w427199 e.s.N A) (f : v667774 e a a') : A :=
  eval₂ j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2)) f
def w279396 (α : w427199 D.n ℚ) (y : w295602 D.n ℝ) (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V) (Γ : w427199 e.s.N e.w.V) : Prop :=
  w933418.w940399 D D (p ^ (2 * N)) α ∧ w929197 M (w342685 p α) κ ∧ ∃ E E', a.w662836 x y E ∧ a'.w662836 x' (w933418.v159054 α y) E' ∧
    (p : ℂ) ^ (2 * N) • (E' * w933418.v083616 α) = Γ.map e.w.V.subtype * E
def v017302 (x : a.R →+* A) (x' : a'.R →+* A) (Γ : w427199 e.s.N A) : Prop :=
  ∀ f, (∀ α y ξ w005195 Γ', w279396 e N a a' κ α y ξ w005195 Γ' → val e a a' e.ι ξ w005195 Γ' f = 0) → val e a a' j x x' Γ f = 0
def w038703 (α : w427199 D.n ℚ) (y : w295602 D.n ℝ) : Prop := ∃ d β β' τ h, Nat.Coprime d p ∧ w933418.w940399 D D d β ∧ w933418.w940399 D D d β' ∧
  y = w933418.v159054 β D.y₀ ∧ w933418.v261831 e.w e.𝔱 3 h τ ∧ w933418.w940399 D D (p ^ N) τ ∧ h ∈ Submodule.span ℂ (v337716 '' (w398963 e.𝔱 : Set (w295602 D.n ℝ))) ∧
  (∀ x, (∀ y ∈ D.X, D.w046811 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) ∧ α * β = β' * (τ * e.δ ^ N)
def w760293 (x : a.R →+* A) (x' : a'.R →+* A) (Γ : w427199 e.s.N A) : Prop := ∀ (i : ℕ) f, (∀ α y ξ w005195 Γ', w038703 e N α y →
  w279396 e N a a' κ α y ξ w005195 Γ' → (p : e.w.V) ^ i ∣ val e a a' e.ι ξ w005195 Γ' f) → (p : A) ^ i ∣ val e a a' j x x' Γ f
def w043594 (φ : A →+* A) : Prop := w590302 p A ∧ Lift p φ ∧ φ.comp j = j.comp e.w836620 ∧ (Ideal.span {(p : A)}).IsMaximal
def w682678 (x : a.R →+* A) : Prop := ∃ ξ y E, a.w662836 ξ y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w, e.ι w = ξ c ∧ x c = j w
def w394300 (φ : A →+* A) (x : a.R →+* A) (G : w427199 e.s.N A) : Prop := ∃ φ₀, w933418.Lift a φ₀ ∧ w664428 p e.H (e.v157470 a φ₀) φ x G
def w072818 {n : ℕ} (φ : A →+* A) (G : w427199 n A) : ℕ → w427199 n A
  | 0 => 1
  | N + 1 => (w072818 φ G N).map φ * G
def w300119 (Γ₀ : w427199 e.s.N A) : Prop := ∀ (F : Type) [Field F] [CharZero F] (f : A →+* F),
  ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring F), Γ₀.map f = (p : F) ^ N • g
def w419489 {k : Type} [Field k] (ρ : A →+* LaurentSeries k) {R : Type} [CommRing R] (x : R →+* A) : Prop :=
  ∀ f, ρ (x f) ∈ (algebraMap (PowerSeries k) (LaurentSeries k)).range
def w608355 (Q : ∀ {M : ℕ} (_ : w933418.w289150 e.w C e.s M) (O : Type) [CommRing O], (e.W →+* O) → (O →+* O) → Prop) : Prop :=
  ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ (O : Type) [CommRing O] j φ, w043594 e j φ → Q a O j φ
structure w473265 : Prop where
  w758238 : w608355 e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k) N x G G' Γ₀,
    Function.Surjective ρ → ρ p = 0 → w682678 e a j x → w419489 ρ x → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) →
    w102026 p e.H e.μ ⊤ G' → IsUnit (w644965 e.H e.μ G') → w300119 e N Γ₀ → w697109 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ w784683 D p 3, ∃ x' g G₂, w419489 ρ x' ∧ Lie.v298013 e.H.L g ∧
      w760293 e N a a' κ j x x' (g * (Γ₀.map (φ ^ N : O →+* O) * w072818 φ G N)) ∧ w394300 e a' φ x' G₂ ∧
      w697109 φ (G'.map (φ ^ N : O →+* O)) G₂ g
  w317477 : w608355 e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ w784683 D p 3, ∀ κ₂ ∈ w784683 D p 3,
    ∀ x₁ x₂ Γ (g : w427199 e.s.N O), w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) → IsUnit g → w760293 e N a a₁ κ₁ j x x₁ Γ →
      w760293 e N a a₂ κ₂ j x x₂ (g * Γ) → w760293 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
  w399783 : w608355 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ w784683 D p 3, ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → w394300 e a φ' x G → w394300 e a' φ' x' G' → IsUnit (w644965 e.H e.μ G) →
    w697109 φ' G G' Γ → w925180 e.H e.μ Γ → w760293 e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → w760293 e N a a' κ (PowerSeries.C.comp j) x x' Γ
  alg : w608355 e fun {M} a O _ j _ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ x x' Γ, v017302 e N a a' κ j x x' Γ →
    (∀ i, IsAlgebraic ↥(x.range ⊔ j.range) (x' (a'.t i))) ∧ ∀ i i', IsAlgebraic ↥(x.range ⊔ j.range) (Γ i i')
  w884758 : ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M), ∀ N κ ξ w005195 Γ, v017302 e N a a' κ e.ι ξ w005195 Γ →
    ∃ α y, w279396 e N a a' κ α y ξ w005195 Γ
def w600981 : Prop := w632955 fun e _ => w473265 e

end w581521.w380013
