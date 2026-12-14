import P.M61201

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open MeasureTheory Metric

section
variable (D : w063846)
def v974390 (y x : w295602 D.n ℝ) : ℝ := w770535 D y (x - y)
def w687699 (x y : w295602 D.n ℝ) : ℝ := v376252 D x * v376252 D y / ‖D.w825404 (w595371 D y) x‖ ^ 2
def w321856 (k : ℕ) (f : w295602 D.n ℝ → ℂ) (y x : w295602 D.n ℝ) : ℂ := f x * D.w825404 (w595371 D y) x ^ k / √(v376252 D y ^ k)
def w917840 (g : w427199 D.n ℝ) (x : w295602 D.n ℝ) : ℂ := D.w825404 (g.map ofReal) x
def v601406 (t : w427199 D.n ℝ) (y : w295602 D.n ℝ) : Prop := w379299 D t ∧ t * t = 1 ∧ t *ᵥ y = y ∧ y ∈ D.X
def w140045 (y : w295602 D.n ℝ) (A : Set (w295602 D.n ℝ)) (f : w295602 D.n ℝ → ℂ) : Prop :=
  ∃ φ, DifferentiableOn ℂ φ (D.co y '' A) ∧ ∀ x ∈ A, f x = φ (D.co y x)
end
def w741866 (P : ℕ → w063846 → Prop) : Prop := ∀ n, ∃ c : ℕ, 0 < c ∧ ∀ D : w063846, D.n ≤ n → P c D

def w975152 : Prop := ∀ (D₁ D : w063846) g, w945785 D₁ D g → Set.BijOn (g *ᵥ ·) D₁.X D.X ∧ (∀ y v, w770535 D (g *ᵥ y) (g *ᵥ v) = w770535 D₁ y v) ∧
  (∀ y x, D.co (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ D₁.co y x) ∧ (∀ f, D.w750543 f ↔ D₁.w750543 fun x => f (g *ᵥ x)) ∧
  ∃ j ∈ D₁.w414667, (fun x => (j x)⁻¹) ∈ D₁.w414667 ∧ (∀ x ∈ D₁.X, ‖j x‖ ^ 2 * v376252 D (g *ᵥ x) = v376252 D₁ x ∧ ∀ y ∈ D₁.X,
    D.w825404 (w595371 D (g *ᵥ y)) (g *ᵥ x) * j x * star (j y) = D₁.w825404 (w595371 D₁ y) x) ∧ ∀ h₁ h, h * g = g * h₁ → (w379299 D h ↔ w379299 D₁ h₁) ∧
      (h ∈ w997872 D ↔ h₁ ∈ w997872 D₁) ∧ (w379299 D h → ∀ x ∈ D₁.X, w917840 D h (g *ᵥ x) * j x = j (h₁ *ᵥ x) * w917840 D₁ h₁ x)
def w738794 : Prop := ∀ D : w063846, ∀ y ∈ D.X, (∀ f, D.w750543 f ↔ w140045 D y D.X f) ∧ D.w825404 (w595371 D y) y = v376252 D y ∧ (∀ x ∈ D.X,
  D.w825404 (w595371 D y) x = star (D.w825404 (w595371 D x) y) ∧ D.w825404 (w595371 D y) x ≠ 0 ∧ v974390 D y x = v974390 D x y ∧ ∀ g, w379299 D g →
    D.w825404 (w595371 D (g *ᵥ y)) (g *ᵥ x) * w917840 D g x * star (w917840 D g y) = D.w825404 (w595371 D y) x) ∧ ∀ θ : ℝ, ∀ x ∈ D.X,
      D.co y (NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ x) = exp (-(θ * I)) • D.co y x
def v508713 : Prop := ∀ D : w063846, IsClosed (w997872 D) ∧ (∀ x, NormedSpace.exp (ad D.L ℝ x) ∈ w997872 D) ∧
  (∀ g ∈ w997872 D, w379299 D g ∧ g⁻¹ ∈ w997872 D ∧ ∀ h ∈ w997872 D, g * h ∈ w997872 D) ∧
  (∀ O ∈ nhds 0, (fun x => NormedSpace.exp (ad D.L ℝ x)) '' O ∈ nhdsWithin 1 {g | N.v298013 D g}) ∧ ∀ y ∈ D.X,
    (∀ R, IsCompact {g ∈ w997872 D | v974390 D y (g *ᵥ y) ≤ R}) ∧ IsPreconnected {g ∈ w997872 D | g *ᵥ y = y} ∧
    (∀ x ∈ D.X, ∃ v ∈ D.pp y, x = NormedSpace.exp (ad D.L ℝ v) *ᵥ y ∧ ∀ t, w379299 D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v) ∧
    ∀ t, v601406 D t y → ∀ O ∈ nhds (1 : w427199 D.n ℝ), ∀ᶠ l in nhds t, N.v298013 D l → l * l = 1 → ∃ u ∈ w997872 D ∩ O, l * u = u * t
def w181703 : Prop := w741866 fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < w687699 D x y ∧ w687699 D x y * (1 + v974390 D y x / c) ≤ 1 ∧
  1 ≤ w687699 D x y * (1 + v974390 D y x) ^ c ∧ (∀ v, w770535 D x v ≤ (1 + √(v974390 D y x)) ^ c * w770535 D y v) ∧
  (∀ T : ℝ, (∀ v, w770535 D x v ≤ T * w770535 D y v) → 0 ≤ T → v974390 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.w569409 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (v974390 D y x) ∧ w770535 D y y ≤ c ∧
  ∀ v w, w770535 D y (ad D.L ℝ v *ᵥ w) ≤ w770535 D y v * w770535 D y w ∧ (v ⬝ᵥ w825663 D.L ℝ *ᵥ w) ^ 2 ≤ w770535 D y v * w770535 D y w
structure w151962 (c : ℕ) (D : w063846) (t : w427199 D.n ℝ) (y : w295602 D.n ℝ) {d : ℕ} (β : (Fin d → ℂ) →L[ℂ] w295602 D.n ℂ)
    (χ : (Fin d → ℂ) → w295602 D.n ℝ) : Prop where
  w370625 : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ
  pt : ∀ a ∈ ball 0 1, χ a ∈ w409063 D t ∧ D.co y (χ a) = β a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ^ 2 ≤ c * v974390 D (χ a) (χ b) ∧
    v974390 D (χ a) (χ b) ≤ ‖a - b‖ ^ 2
  w069986 : χ 0 = y ∧ ∀ x ∈ w409063 D t, c * v974390 D y x < 1 → x ∈ χ '' ball 0 1
  w224517 : ∀ a ∈ ball 0 1, χ (-a) = N.w456816 D y *ᵥ χ a
def w786125 : Prop := w741866 fun c D => ∀ t y, v601406 D t y → ∃ d ≤ v426578 D, (t = 1 → d = v426578 D) ∧ ∃ β χ, w151962 c D t y (d := d) β χ
def w879153 : Prop := ∀ n (Q : w427199 n ℝ) (R : ℝ) (s : Finset (w295602 n ℝ)), Q.PosDef → 0 ≤ R → (∀ v ∈ s, v ⬝ᵥ Q *ᵥ v ≤ R ^ 2 ∧
  ∀ w ∈ s, v ≠ w → 1 ≤ (v - w) ⬝ᵥ Q *ᵥ (v - w)) → (s.card : ℝ) ≤ (2 * R + 1) ^ n
def w322320 : Prop := w738794 → w181703 → w786125 → w770704
def w484133 : Prop := w741866 fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (w295602 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ v974390 D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ v974390 D y y') →
    ∑ y ∈ s, √(w687699 D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
def w383423 : Prop := w738794 → w181703 → w879153 → w484133
def w264673 : Prop := w139441 fun c D X => ∀ (M Z : ℕ) y, w739545 D Z y → (∃ P : w473129 D.n, ∀ i, w770535 D y (w729349 (w684624 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.w499190 M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * v974390 D y (v089970 γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + v974390 D y (v089970 γ y)) ^ c
def w199617 : Prop := w738794 → w181703 → w484133 → w264673 → w642604

abbrev w523590 (n : ℕ) := Fin n → Fin n → ℝ
def v880193 (D : w063846) (ν : Measure (w523590 D.n)) : Prop := ν (w997872 D)ᶜ = 0 ∧ (∀ h ∈ w997872 D, ν.map (fun g => (h * of g : w427199 D.n ℝ)) = ν) ∧
  ∀ r > 0, 0 < ν {g | v974390 D D.y₀ (of g *ᵥ D.y₀) ≤ r} ∧ ν {g | v974390 D D.y₀ (of g *ᵥ D.y₀) ≤ r} < ⊤
def w311168 : Prop := v508713 → ∀ D, ∃ ν, v880193 D ν
def w220639 : Prop := ∀ D ν, v880193 D ν → ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c,
  let w := fun g : w523590 D.n => v376252 D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ C * ∫ g, w g ∂ν ∧
    ∫ g in {g | R ≤ k * v974390 D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ ε * ∫ g, w g ∂ν
def w867153 : Prop := w738794 → v508713 → w181703 → w879153 → w220639
def w394847 : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε
def w934137 (D : w063846) (t : Fin 2 → w427199 D.n ℝ) : Prop := (∀ i, v601406 D (t i) D.y₀) ∧ ∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0
def w633236 : Prop := ∀ D t, w934137 D t → ∃ C : ℝ, ∀ᶠ u in nhds (1 : Fin 2 → w427199 D.n ℝ), (∀ i, u i ∈ w997872 D) → ∃ x,
  (∀ i, x ∈ (u i *ᵥ ·) '' w409063 D (t i)) ∧ v974390 D D.y₀ x ≤ C * ∑ i, v974390 D D.y₀ (u i *ᵥ D.y₀)
def w535948 (D : w063846) (t : Fin 2 → w427199 D.n ℝ) (η : ℝ) (k : ℕ)
    (P : ∀ {ι : Type}, (ι → w427199 D.n ℝ) → (ι → w295602 D.n ℝ → ℂ) → w295602 D.n ℝ → Prop) (r : ℝ) : Prop :=
  ∀ Ω (ι : Type) s l K (f : ι → w295602 D.n ℝ → ℂ), w261951 D t Ω η (1 / k) s l K →
    (∀ a, D.w750543 (f a) ∧ ∀ y ∈ w409063 D (l a), w225675 D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∀ y ∈ D.X, (∀ x, w056596 D r x y → x ∈ Ω) → P l f y
def w998247 : Prop := ∀ D t η, w934137 D t → 0 < η → ∀ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, w535948 D t η k (fun l f y => ∀ a b,
  ∀ x ∈ w409063 D (l a), ∀ x' ∈ w409063 D (l b), k ^ 2 * v974390 D y x ≤ C → k ^ 2 * v974390 D y x' ≤ C →
    ‖w321856 D k (f a) y x - w321856 D k (f b) y x'‖ ≤ ε) 0
def w912202 : Prop := w975152 → w738794 → v508713 → w181703 → w786125 → w633236 → w998247
def w848034 : Prop := ∀ D t η, w934137 D t → 0 < η → ∀ R : ℝ, ∃ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, w535948 D t η k (fun l f y => ∃ φ,
  w140045 D y {x ∈ D.X | k * v974390 D y x < R} φ ∧ ∀ x ∈ D.X, k * v974390 D y x < R → ‖φ x‖ ≤ C ∧
    ∀ a, x ∈ w409063 D (l a) → ‖w321856 D k (f a) y x - φ x‖ ≤ ε) 1
def w400875 : Prop := w975152 → w738794 → v508713 → w181703 → w786125 → w394847 → w998247 → w848034
def w240200 : Prop := ∀ D : w063846, ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c, ∀ Φ : w523590 D.n → ℂ, Measurable Φ → (∀ g, ‖Φ g‖ ≤ 1) →
  ∃ u, D.w750543 u ∧ ∀ h ∈ w997872 D, w225675 D k u (h *ᵥ D.y₀) ≤ C ∧
    ((∀ g ∈ w997872 D, Φ (h * g : w427199 D.n ℝ) = Φ g) → ∀ y ∈ D.X, u (h *ᵥ y) = w917840 D h y ^ k * u y) ∧ ∀ φ (δ : ℝ),
      w140045 D D.y₀ {x ∈ D.X | k * v974390 D D.y₀ x < R} φ → (∀ g ∈ w997872 D, k * v974390 D D.y₀ (g *ᵥ D.y₀) < R →
        ‖Φ (h * g : w427199 D.n ℝ) * w917840 D g D.y₀ ^ k - φ (g *ᵥ D.y₀)‖ ≤ δ) →
      ‖u (h *ᵥ D.y₀) / w917840 D h D.y₀ ^ k - φ D.y₀‖ ≤ δ + ε * (1 + ‖φ D.y₀‖)
def w271413 : Prop := w738794 → v508713 → w181703 → w311168 → w220639 → w240200
def w006954 : Prop := w975152 → w738794 → v508713 → w181703 → w786125 → w848034 → w240200 → w710748

def w113447 {n j : ℕ} (Q : w427199 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) : ℝ := (Bᵀ * Q * B).det
def w041642 : Prop := ∀ n j (Q S : w427199 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  w113447 Q B ^ 2 ≤ w113447 (Q * S) B * w113447 (Q * S⁻¹) B ∧ (w113447 (Q * S) B * w113447 (Q * S⁻¹) B ≤ w113447 Q B ^ 2 → ∃ A : w427199 j ℝ, S * B = B * A)
def w894435 {n : ℕ} (Q : w427199 n ℝ) (j : ℕ) : ℝ := ⨅ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j}, w113447 Q (B.1.map Int.cast)
def w347849 : Prop := ∀ n, ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : w427199 n ℝ, Q.PosDef → ∃ (P : w473129 n) (χ : Fin n → ℝ), Monotone χ ∧
  w810138.w654877 c⁻¹ ((w810138.w163463 P.1)ᵀ * Q * w810138.w163463 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * w894435 Q j ∧
    w894435 Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : w427199 n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → w894435 Q' j ≤ T ^ j * w894435 Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        w894435 Q' j = w113447 Q' ((w810138.w163463 P.1).submatrix id (Fin.castLE h)))
def w631695 : Prop := ∀ (D : w063846) (t P : w427199 D.n ℝ), v601406 D t D.y₀ → (∀ W : Submodule ℝ (w295602 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧
  x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P * P = P →
  (∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P) → ∀ c d β χ, w151962 c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧
    0 < η ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * w825663 D.L ℝ * B = 0 → (∃ A : w427199 j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, w113447 (D.w569409 (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * w113447 (D.w569409 D.y₀) B ^ (-s : ℝ)
def w771553 : Prop := v508713 → w041642 → w631695
def w175548 : Prop := w139441 fun c D X => IsField (Algebra.adjoin ℚ (w137743 D)) ∧ ∃ S : Set (w427199 D.n ℤ),
  (Submodule.span ℚ (w692049.w277309 '' S) : Set (w427199 D.n ℚ)) = w137743 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    w770535 D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * w770535 D y v
def w610074 : Prop := w975152 → w738794 → v508713 → w181703 → w786125 → w347849 → w631695 → w175548 → w278384

end w581521.w926680
