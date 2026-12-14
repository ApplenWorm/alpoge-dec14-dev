import P.M45110

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

def w733850 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.w570344 δ fun _ => c) ∧
  (∀ φ, C.w570344 δ φ → ∀ᶠ δ' in 𝓝 δ, C.w570344 δ' φ) ∧
  (∀ φ, v935088 φ → ∀ y ∈ C.w715738, (∀ c : ℂ, c ≠ 0 → C.w150587 δ φ y → C.w150587 δ φ (c • y)) ∧
    (y ∉ C.v668078 → C.w150587 δ φ y) ∧ ∀ V, C.v864413 y V → C.v489398 δ φ y V < 0 → C.w150587 δ φ y) ∧
  ∀ φ, v935088 φ → ∀ S ⊆ C.w715738, IsCompact S → (∀ y ∈ S, C.w150587 δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.w715738 →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.v864413 y V → w292380 ψ y V ≤ w292380 φ y V + η * w189011 y V) → C.w150587 δ ψ y

def w130597 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ ψ : v506607 N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.w570344 δ φ → v935088 ψ → (∀ y ∈ C.w715738, ψ y ≤ φ y + η → C.w150587 δ ψ y) →
    ∃ χ, C.w570344 δ χ ∧ ∀ y ∈ C.w715738, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def w399354 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (ψ : v506607 N → ℝ) (y : v506607 N), 0 < n →
  v935088 ψ → C.w150587 δ ψ y → (∀ᶠ z in 𝓝[C.w715738] y, ∀ η > 0, ∃ φ, C.w570344 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.w570344 δ φ ∧ φ y < ψ y

def w536142 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (U : Set (v506607 n)) (χ : v506607 n → v506607 N)
  (c : v506607 n → Fin n → v506607 C.R) (g : v506607 n → ℂ) (w : v506607 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.w012146 (χ t) (w926074 χ t) ∧ C.v359387 (χ t) (c t) ∧
    (∀ j, v279246 C.field (χ t) (c t j) = fderiv ℂ χ t (w984732 j)) ∧ g t ≠ 0 ∧
    w t = C.w102475 δ (C.w034933 δ) (χ t) (c t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.w570344 δ φ → -D ≤ φ (χ s)) →
  w668776 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, w171915 (ball t r) c w

def w269102 : Prop := ∀ (N n M e e' : ℕ) (C : Pair N n) (S Δ : Set (v506607 M)) (a₀ : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), 0 ∉ S → (∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) →
  w910908 S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a₀ i).IsHomogeneous e') →
  (∀ y ∈ C.v668078, ∃ a : Fin M → MvPolynomial (Fin N) ℂ, (fun i => MvPolynomial.eval y (a i)) ∈ S ∧
    ∀ z ∈ C.w715738, ∀ i j, MvPolynomial.eval z (a i * a₀ j) = MvPolynomial.eval z (a j * a₀ i)) →
  (∀ y ∈ C.w715738, ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a₀ i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.v668078, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a₀ i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.w292626 x D

def v137121 {A : Type} [CommRing A] {r N P : ℕ} (l : Fin N → (Fin r → Fin P) → A) (y : Fin N → A)
    (B : Fin r → Fin P → A) : A := ∑ i, ∑ α, l i α * (y i * v015178 B α)

structure w045503 {M n : ℕ} (C : Pair (M + 1) n) (Z : v748001 n) where
  num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  lift : Fin n → Fin C.R → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin C.P) → ℂ
  num_zero : num 0 = Polynomial.C (Z.w739387 ^ 1)
  basis : ∀ p ∈ Z.w715738, Z.v455516 num 1 p ∈ C.v668078 ∧ C.v359387 (Z.v455516 num 1 p) fun j => Z.v455516 (lift j) 1 p
  w324956 : ∀ U t, Z.w166675 U t → ∀ ξ ∈ U, ∀ j, fderiv ℂ (fun ζ => Z.v455516 num 1 (ζ, t ζ)) ξ (w984732 j) =
    v279246 C.field (Z.v455516 num 1 (ξ, t ξ)) (Z.v455516 (lift j) 1 (ξ, t ξ))
  compare : ∃ B : ℝ, ∀ p ∈ Z.w715738, ∀ W, W = C.v157218 (Z.v455516 num 1 p) (fun j => Z.v455516 (lift j) 1 p) →
    w142498 (Z.v455516 num 1 p) * v376252 W ≤ B * (‖v137121 coeff (Z.v455516 num 1 p) W‖ ^ 2 * (1 + w142498 p.1)) ∧
    ‖v137121 coeff (Z.v455516 num 1 p) W‖ ^ 2 * (1 + w142498 p.1) ≤ B * (w142498 (Z.v455516 num 1 p) * v376252 W)

def w595138 : Prop := ∀ (M n e m j : ℕ) (C : Pair (M + 1) n) (Z : v748001 n) (u : w045503 C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.w715738, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.w715738, y = y 0 • Z.v455516 u.num 1 p) →
  (∀ p ∈ Z.w715738, ‖MvPolynomial.eval (Z.v455516 u.num 1 p) A‖ ^ 2 * w142498 (Z.v455516 u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
    c * ‖MvPolynomial.eval (Z.v455516 u.num 1 p) B‖ ^ 2 * (1 + w142498 p.1) ^ j) →
  ∀ p ∈ Z.w715738, MvPolynomial.eval (Z.v455516 u.num 1 p) (A * B) ≠ 0 → C.v741303 δ (Z.v455516 u.num 1 p)

def w692254 : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : v748001 n) (u : w045503 C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.w715738, ∃ D, ∀ᶠ x in 𝓝 (Z.v455516 u.num 1 p), C.w292626 x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.w715738, MvPolynomial.eval p.1 h ≠ 0 →
    C.v741303 δ' (Z.v455516 u.num 1 p)) →
  ∃ (w : v506607 n × ℂ → ℝ) (A : ℝ), Z.w815218 w ∧ ∀ p ∈ Z.w715738, w p ≤ A + (1 + δ) * Real.log (1 + w142498 p.1) -
    ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (w142498 (Z.v455516 u.num 1 p))

end w439130.w772194.v795747
