import P.M37608
import P.M32130

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194

def w733850 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.w570344 δ fun _ => c) ∧
  (∀ φ, C.w570344 δ φ → ∀ᶠ δ' in 𝓝 δ, C.w570344 δ' φ) ∧
  (∀ φ, v935088 φ → ∀ y ∈ C.w715738, (∀ c : ℂ, c ≠ 0 → C.w150587 δ φ y → C.w150587 δ φ (c • y)) ∧
    ∀ V, C.v864413 y V → C.v489398 δ φ y V < 0 → C.w150587 δ φ y) ∧
  ∀ φ, v935088 φ → ∀ S ⊆ C.w715738, IsCompact S → (∀ y ∈ S, C.w150587 δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.w715738 →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.v864413 y V → w292380 ψ y V ≤ w292380 φ y V + η * w189011 y V) → C.w150587 δ ψ y

def w661112 : Prop := ∀ (N n : ℕ) (C : Cone N n) (f : v506607 N → ℝ), v935088 f → ∀ η > 0,
  ∃ g : v506607 N → ℝ, v935088 g ∧ (∀ y, y ≠ 0 → |g y| ≤ η ∧ ∀ V, |w292380 g y V| ≤ η * w189011 y V) ∧
    ∀ y ∈ C.w715738, f y + g y = 0 → ∃ V, C.v864413 y V ∧ fderiv ℝ (f + g) y V ≠ 0

def w130597 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ ψ : v506607 N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.w570344 δ φ → v935088 ψ → (∀ y ∈ C.w715738, ψ y ≤ φ y + η → C.w150587 δ ψ y) →
    ∃ χ, C.w570344 δ χ ∧ ∀ y ∈ C.w715738, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def w399354 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (ψ : v506607 N → ℝ) (y : v506607 N), 0 < n →
  v935088 ψ → C.w150587 δ ψ y → (∀ᶠ z in 𝓝[C.w715738] y, ∀ η > 0, ∃ φ, C.w570344 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.w570344 δ φ ∧ φ y < ψ y

def v651840 : Prop := ∀ (N n : ℕ) (χ : v506607 n → v506607 N) (t₀ : v506607 n) (ψ : v506607 n → ℝ), AnalyticAt ℂ χ t₀ →
  LinearIndependent ℂ (w926074 χ t₀) → (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) →
    ∃ φ, v935088 φ ∧ ∀ᶠ t in 𝓝 t₀, φ (χ t) = ψ t

def w536142 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (U : Set (v506607 n)) (χ : v506607 n → v506607 N)
  (g : v506607 n → ℂ) (w : v506607 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ g U →
  (∀ t ∈ U, C.w012146 (χ t) (w926074 χ t) ∧ g t ≠ 0 ∧
    w t = w102475 δ (C.w034933 δ) (χ t) (w926074 χ t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.w570344 δ φ → -D ≤ φ (χ s)) →
  w668776 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, w171915 (ball t r) c w

def w450912 {N : ℕ} (S : Set (v506607 N)) : Prop := ∀ f : ℂ → v506607 N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i

def w161815 {N : ℕ} (S : Set (v506607 N)) : Prop :=
  0 ∉ S ∧ IsClosed (insert 0 S) ∧ ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S

def w494928 : Prop := ∀ (N : ℕ) (S : Set (v506607 N)), w161815 S → w450912 S → ∃ D, ∀ X : ℂ → v506607 N,
  DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → w189011 (X 0) (deriv X 0) ≤ D

def w269102 : Prop := ∀ (N n M e : ℕ) (C : Cone N n) (S : Set (v506607 M)) (a : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), w161815 S → w450912 S → 0 < e →
  (∀ i, (b i).IsHomogeneous e) → (∀ y ∈ C.w715738, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.w715738, MvPolynomial.eval y h ≠ 0 → ∃ D, ∀ᶠ x in 𝓝 y, C.w292626 x D

def v137121 {R : Type} [CommRing R] {k N : ℕ} (l : Fin N → (Fin k → Fin N) → R) (y : Fin N → R)
    (B : Fin k → Fin N → R) : R := ∑ i, ∑ α, l i α * (y i * v015178 B α)

structure w045503 {M n : ℕ} (C : Cone (M + 1) n) (Z : v748001 n) where
  e : ℕ
  num : Fin (n + 1) → Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ
  num_zero : num 0 0 = Polynomial.C (Z.w739387 ^ e)
  frame : ∀ p ∈ Z.w715738, C.w012146 (Z.v455516 (num 0) e p) fun a => Z.v455516 (num a) e p
  w324956 : ∀ U t, Z.w166675 U t → ∀ ξ ∈ U,
    w926074 (fun ζ => Z.v455516 (num 0) e (ζ, t ζ)) ξ = fun a => Z.v455516 (num a) e (ξ, t ξ)
  compare : ∃ B : ℝ, ∀ p ∈ Z.w715738,
    w142498 (Z.v455516 (num 0) e p) * v376252 (fun a => Z.v455516 (num a) e p) ≤
      B * (‖v137121 coeff (Z.v455516 (num 0) e p) fun a => Z.v455516 (num a) e p‖ ^ 2 * (1 + w142498 p.1)) ∧
    ‖v137121 coeff (Z.v455516 (num 0) e p) fun a => Z.v455516 (num a) e p‖ ^ 2 * (1 + w142498 p.1) ≤
      B * (w142498 (Z.v455516 (num 0) e p) * v376252 fun a => Z.v455516 (num a) e p)

def w045503.v779970 {M n : ℕ} {C : Cone (M + 1) n} {Z : v748001 n} (u : w045503 C Z) (p : v506607 n × ℂ) :
    v506607 (M + 1) := Z.v455516 (u.num 0) u.e p

def w595138 : Prop := ∀ (M n e m j : ℕ) (C : Cone (M + 1) n) (Z : v748001 n) (u : w045503 C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.w715738, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.w715738, y = y 0 • u.v779970 p) →
  (∀ p ∈ Z.w715738, ‖MvPolynomial.eval (u.v779970 p) A‖ ^ 2 * w142498 (u.v779970 p) ^ ((n + 2) * m) ≤
    c * ‖MvPolynomial.eval (u.v779970 p) B‖ ^ 2 * (1 + w142498 p.1) ^ j) →
  ∀ p ∈ Z.w715738, MvPolynomial.eval (u.v779970 p) (A * B) ≠ 0 → C.v741303 δ (u.v779970 p)

def w692254 : Prop := ∀ (M n : ℕ) (C : Cone (M + 1) n) (Z : v748001 n) (u : w045503 C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.w715738, ∃ D, ∀ᶠ x in 𝓝 (u.v779970 p), C.w292626 x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.w715738, MvPolynomial.eval p.1 h ≠ 0 →
    C.v741303 δ' (u.v779970 p)) →
  ∃ (w : v506607 n × ℂ → ℝ) (A : ℝ), Z.w815218 w ∧
    ∀ p ∈ Z.w715738, w p ≤ A + (1 + δ) * Real.log (1 + w142498 p.1) - (n + 2 : ℕ) * Real.log (w142498 (u.v779970 p))

end w439130.w772194
