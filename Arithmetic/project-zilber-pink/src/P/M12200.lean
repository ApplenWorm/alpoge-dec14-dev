import P.M62355
import P.M17148
import P.M25899
import P.M25263

set_option autoImplicit false
noncomputable section
namespace w399838.w958190
open Matrix w581521 w581521.w380013 w581521.w380013.w710869 w581521.w063846
open w581521.L (w954675)
open w581521.w692049 (v080436 w277309 w962158)
def v817012 (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
def w172192 : Prop := ∀ n (L : w148367 n) (q : ℕ) [Fact q.Prime] (x : (w427199 n ℚ_[q])ˣ), (w825663 L ℚ).det ≠ 0 → w954675 L x.1 →
  (∃ f : Polynomial ℚ_[q], f.Separable ∧ Polynomial.aeval x.1 f = 0) → ∃ τ : (w427199 n ℚ_[q])ˣ, τ.1 ∈ B.U L ℚ_[q] ∧
    (∀ η, Commute η x → Commute η τ) ∧ ∃ j : ℕ, ∀ (k : ℕ) a b, ‖((x ^ v817012 n * τ) ^ k).1 a b‖ ≤ q ^ j ∧ ‖((x ^ v817012 n * τ) ^ k)⁻¹.1 a b‖ ≤ q ^ j
section
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime]
def w588642 {X : Prop} {Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop} (_ : X = w632955 Q) (e : w579524 D C p)
    (c : ℕ) : Prop := Q e c
def w915899 (e : w579524 D C p) (c : ℕ) : Prop := ∀ P γ θ g N N₁ N₂ (T : Subgroup (U D.n p)), w704127 e P γ θ g N N₁ → g.1 ∈ w234091 D p →
  (∀ t ∈ T, w015127 N₂ t ∧ ∀ η, η = θ ∨ w381933 e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T ∧ (t i).1 ∈ w234091 D p) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ w015127 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
end
def w662836 (Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → Prop) : Prop :=
  ∀ (D : w063846) (C : D.v410370) (p : ℕ) [Fact p.Prime] (e : w579524 D C p), 3 < p → Q e
def w008321 : Prop := w662836 fun e => ∀ c₁ c₂ c₃ c₄ w319233, w588642 (rfl : w993993 = w632955 _) e c₁ → w588642 (rfl : w380013.w883958 = w632955 _) e c₂ → w588642 (rfl : w275580 = w632955 _) e c₃ →
  w588642 (rfl : w102268 = w632955 _) e c₄ → w588642 (rfl : w766569 = w632955 _) e w319233 → w915899 e (2 * c₄ + w319233 + 1)
def w301010 : Prop := w662836 fun {D C p _} e => ∀ c c₁ c₂ c₃, E.w102596 D → w915899 e c → w588642 (rfl : w993993 = w632955 _) e c₁ → w588642 (rfl : w380013.w883958 = w632955 _) e c₂ →
  0 < c₃ → w588642 (rfl : w260610 = w632955 _) e c₃ → ∀ (P : w300491 e) b γ u t θ N (w : ℕ → w473129 D.n) w' 𝔱 U x, w053045 P b γ → C.w180751 e.v.σ P.y P.y u → w977758 u γ →
    Nat.Coprime N p → w380013.w385834 D t θ N → ad D.L ℝ P.y *ᵥ w729349 (w684624 t) = 0 → w977758 (fun M => (w M).1) w' → w253276 e γ θ w'⁻¹ 𝔱 →
    x ∈ D.v460018 U P.y → (∀ z ∈ 𝔱, w' *ᵥ w929975 p z ∈ w294459 p U) → (∀ M, v080436 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) →
    ∀ c', c ≤ c' → w814828.w590871 (v817012 D.n) p ((N * p) ^ c') U t P.y x u w 𝔱
def w175595 (n : ℕ) : ℕ := (4 * w607228.K n + 1) ^ n
def v516306 (n k : ℕ) : ℕ := (n * (w175595 n * (4 * w607228.K n) + 1) ^ (4 * w607228.K n) + 1 + 1) * (4 * w607228.K n) * w175595 n + n * (n * (k * (w175595 n * (4 * w607228.K n))))
def v799669 (n k : ℕ) : ℕ := ((2 * v516306 n k + 3) * v516306 n k * 2 * k + 1) * (n * n + 1)
def w259772 : Prop := w662836 fun {D C p _} e => ∀ c c₂ c₃ r₀ c₁ c', E.w102596 D → w915899 e c → w588642 (rfl : w380013.w883958 = w632955 _) e c₂ → w588642 (rfl : w260610 = w632955 _) e c₃ →
  0 < r₀ → c₁ + (1 + c + c₁) * (v799669 D.n (v817012 D.n) + (v799669 D.n (v817012 D.n) + 1) * v799669 D.n (v817012 D.n)) ≤ c' →
  ∀ (P : w300491 e) b γ u E f x w 𝔱 δ₀ δ, w053045 P b γ → C.w180751 e.v.σ P.y P.y u → w977758 u γ → w306800.w528174 C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ →
    w814828.w283410 p (p ^ c') δ

end w399838.w958190
