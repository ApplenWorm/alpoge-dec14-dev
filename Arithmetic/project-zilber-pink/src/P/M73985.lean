import P.M76108
import P.M39408
import P.M31363

set_option autoImplicit false
noncomputable section
namespace w399838.w059462
open Matrix Complex MeasureTheory Metric w581521 w581521.w926680
open W (w225675 w093127 w039537 w739545 w409063 w997872 w945785 v699051 w748115 w213904 w137743 v426578)
open w964983 (v376252)
open w569026 (Lift)

def X (k : ℕ) (R : ℝ) : ℝ := Real.exp^[k] R
def w373012 (c : ℕ) (D : w063846) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < w687699 D x y ∧ w687699 D x y * (1 + v974390 D y x / c) ≤ 1 ∧
  1 ≤ w687699 D x y * (1 + v974390 D y x) ^ c ∧ (∀ v, w770535 D x v ≤ (1 + √(v974390 D y x)) ^ c * w770535 D y v) ∧
  (∀ T : ℝ, (∀ v, w770535 D x v ≤ T * w770535 D y v) → 0 ≤ T → v974390 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.w569409 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (v974390 D y x) ∧ w770535 D y y ≤ c ∧
  ∀ v w, w770535 D y (ad D.L ℝ v *ᵥ w) ≤ w770535 D y v * w770535 D y w ∧ (v ⬝ᵥ w825663 D.L ℝ *ᵥ w) ^ 2 ≤ w770535 D y v * w770535 D y w
def w757551 (c : ℕ) (D : w063846) : Prop := ∀ t y, v601406 D t y → ∃ d ≤ v426578 D, (t = 1 → d = v426578 D) ∧ ∃ β χ, w151962 c D t y (d := d) β χ
theorem w488365 : w181703 = w741866 w373012 := rfl
theorem w727305 : w786125 = w741866 w757551 := rfl
def w102596 (R n : ℕ) : Prop := 8192 ≤ R ∧ n ≤ R ∧ ∃ c ≤ R, ∃ c' ≤ R, 0 < c ∧ ∀ D : w063846, D.n ≤ n → w373012 c D ∧ w757551 c' D
def w119097 : Prop := ∀ n R, 8192 * (n + 1) ^ 2 ≤ R → w102596 R n
def w394847 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
def v522024 {n : ℕ} (Q A : w427199 n ℝ) (r : ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ r ^ 2 * (v ⬝ᵥ Q *ᵥ v)
def w108477 : Prop := ∀ n (Q : w427199 n ℝ) (K : Set (w427199 n ℝ)) (ρ ε : ℝ) (v : w427199 n ℝ → ℂ), Q.PosDef → IsPreconnected K → (∀ p ∈ K, v522024 Q p 1) →
  0 < ρ → ρ ≤ 1 → (∀ p ∈ K, ∀ q ∈ K, v522024 Q (p - q) ρ → ‖v p - v q‖ ≤ ε) → ∀ p ∈ K, ∀ q ∈ K, ‖v p - v q‖ ≤ (4 * (n + 1) / ρ) ^ (n ^ 2 + 1) * ε
def w220639 : Prop := ∀ (D : w063846) ν (R : ℕ), v880193 D ν → w102596 R D.n → ∀ k : ℕ, X 2 R ≤ k →
  let w := fun g : w523590 D.n => v376252 D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ X 2 R * ∫ g, w g ∂ν ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    ∫ g in {g | ρ ≤ k * v974390 D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ X 2 R / ρ * ∫ g, w g ∂ν
def w056814 {n : ℕ} {K : Type} [CommRing K] (R : ℕ) (T : w427199 n K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval T P = 0
def w883580 : Prop := ∀ (D : w063846) y (t : Fin 2 → w427199 D.n ℝ) (η : ℝ) (R c : ℕ), w102596 R D.n → (∀ i, v601406 D (t i) y) →
  (∀ v ∈ D.pp y, (∀ i, t i *ᵥ v = -v) → v = 0) → w056814 R (1 + t 0 + (1 + t 1)) → 1 ≤ R * η → X 6 R ≤ c → w569026.Std.w612121 c η D y t
def w049642 : Prop := w964983.w731612 → v783488.w832119 → w975152 → w738794 → v508713 → w311168 → w394847 → w108477 → w220639 → w883580
def w753264 : Prop := ∀ n R (T : w427199 n ℚ), w524132 R → n ≤ R → (∀ i j, (T i j).den ≤ R ∧ |(T i j).num| ≤ R) → w056814 (A 1 R) T
def w492672 : Prop := ∀ D₀ D ι N Y R (s : w427199 _ ℚ) (T : w427199 _ ℚ), w748115 D₀ D ι N Y → T * ι = ι * s → (∀ ω ∈ w137743 D, ω * T = T * ω) → w056814 R s →
  w056814 R (w093127 T)

section
variable (b : ℝ) (D : w063846) (y : w295602 D.n ℝ) (t P : w427199 D.n ℝ)
def w641319 : Prop := ∀ W : Submodule ℝ (w295602 D.n ℝ), W ≠ ⊥ → (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0) →
  ∃ v ∈ D.pp y, t *ᵥ v = v ∧ w770535 D y v ≤ 1 ∧ ∃ x ∈ W, w770535 D y x ≤ 1 ∧ ∀ z ∈ W, 1 ≤ b * w770535 D y (ad D.L ℝ v *ᵥ x - z)
def v413950 : Prop := P ≠ 0 ∧ P * P = P ∧ ∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P
end
def w812906 (R : ℕ) (D : w063846) : Prop := D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R
def w728931 (F : ℕ → ℕ) : Prop := ∀ (D : w063846) y t P R, w524132 R → w812906 R D → w436018 ℝ R y → w436018 ℝ R t → y ∈ D.X → v413950 D P →
  (∀ W : Submodule ℝ (w295602 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) →
    W = ⊥) → ∃ P', v413950 D P' ∧ w641319 (F R) D y t P'
def w764964 : Prop := ∀ D₀ D ι N Y b y (s : w427199 _ ℚ) (t : w427199 _ ℚ) P, v699051 D₀ → v699051 D → w748115 D₀ D ι N Y → y ∈ D₀.X → t * ι = ι * s →
  (∀ ω ∈ w137743 D₀, ω * s = s * ω) → (∀ ω ∈ w137743 D, ω * t = t * ω) → v413950 D₀ P → w641319 b D₀ y (w093127 s) P →
    ∃ P', v413950 D P' ∧ w641319 b D (w039537 ι y) (w093127 t) P'
def w680175 : Prop := ∀ n j (Q S : w427199 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) (T δ : ℝ) (u : w295602 j ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  0 < T → (T • Q - Q * S).PosSemidef → (B *ᵥ u) ⬝ᵥ Q *ᵥ B *ᵥ u ≤ 1 → 0 ≤ δ →
  (∀ z, T ^ 2 * δ ≤ (S *ᵥ B *ᵥ u - B *ᵥ z) ⬝ᵥ Q *ᵥ (S *ᵥ B *ᵥ u - B *ᵥ z)) → (1 + δ) * w113447 Q B ^ 2 ≤ w113447 (Q * S) B * w113447 (Q * S⁻¹) B
def w631695 : Prop := ∀ (D : w063846) (t P : w427199 D.n ℝ) (R c : ℕ) d β χ, w102596 R D.n → v601406 D t D.y₀ → v413950 D P → w641319 R D D.y₀ t P → c ≤ R → d ≤ R →
  w151962 c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 1 ≤ X 2 R * s ∧ s ≤ 1 ∧ 1 ≤ X 2 R * η ∧ η ≤ 1 ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * w825663 D.L ℝ * B = 0 → (∃ A : w427199 j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, w113447 (D.w569409 (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * w113447 (D.w569409 D.y₀) B ^ (-s : ℝ)
def w771553 : Prop := w041642 → w680175 → w631695
def w646213 (c : ℝ) (n : ℕ) : Prop := 1 ≤ c ∧ ∀ Q : w427199 n ℝ, Q.PosDef → ∃ (P : w473129 n) (χ : Fin n → ℝ), Monotone χ ∧
  w810138.w654877 c⁻¹ ((w810138.w163463 P.1)ᵀ * Q * w810138.w163463 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * w894435 Q j ∧
    w894435 Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : w427199 n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → w894435 Q' j ≤ T ^ j * w894435 Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        w894435 Q' j = w113447 Q' ((w810138.w163463 P.1).submatrix id (Fin.castLE h)))
def w290879 (c : ℕ) (D : w063846) (Y : ℕ) : Prop := IsField (Algebra.adjoin ℚ (w137743 D)) ∧ ∃ S : Set (w427199 D.n ℤ),
  (Submodule.span ℚ (w692049.w277309 '' S) : Set (w427199 D.n ℚ)) = w137743 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    w770535 D y (ω.map Int.cast *ᵥ v) ≤ (Y + 2) ^ c * w770535 D y v
theorem w934023 : w347849 = ∀ n, ∃ c, w646213 c n := rfl
theorem w461506 : w175548 = w139441 w290879 := rfl
def w278384 : Prop := ∀ (D : w063846) y (l P : w427199 D.n ℝ) (R c c' Y Z k : ℕ) (m : ℝ) f, w102596 R D.n → m ≤ R → w646213 m D.n → c' ≤ R → w290879 c' D Y →
  v699051 D → |(w825663 D.L ℤ).det| ≤ Y → v601406 D l y → v413950 D P → w641319 R D y l P → X 4 R ≤ c → 0 < k → D.w750543 f →
  (∀ x ∈ w409063 D l, w225675 D k f x ≤ 1) → ∀ x ∈ w409063 D l, w739545 D Z x →
    ∃ x' ∈ w409063 D l, w739545 D ((Y + 2) ^ c) x' ∧ w225675 D k f x ≤ (Y + Z + 2) ^ (c * k) * w225675 D k f x'
def w610074 : Prop := w975152 → w738794 → v508713 → w347849 → w631695 → w278384
def w084672 : Prop := ∀ (D : w063846) b y t l P α, N.v298013 D α → l * α = α * t → v413950 D P → w641319 b D y t P →
  v413950 D (α * P * α⁻¹) ∧ w641319 b D (α *ᵥ y) l (α * P * α⁻¹)
def w572879 : Prop := ∀ (D : w063846) y (g g' : w427199 D.n ℝ), y ∈ D.X → N.v298013 D g → gᵀ * D.w569409 y = D.w569409 y * g' → g * g' = g' * g →
  (∀ v, v ≠ 0 → 0 < v ⬝ᵥ D.w569409 y *ᵥ g *ᵥ v) → g ∈ w997872 D
def w584885 (F : ℕ → ℕ) : Prop := ∀ (D : w063846) m (ρ : Fin D.n → w427199 m ℚ) ψ a y z t e R, w524132 R → w812906 R D → m ≤ R → w436018 ℝ R y →
  w436018 ℝ R (fun i => w093127 (ρ i), w093127 ψ, w093127 a, fun i => w093127 (t i), fun i => w093127 (e i)) → w704127 ρ ψ a y z t e →
  ∃ p ∈ Algebra.adjoin ℝ {w093127 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → _) (A : Fin 2 → w427199 m ℝ), (∀ i, g i ∈ w997872 D ∧
    Lift ρ ψ a (g i) (A i) ∧ ∀ u, F R * w770535 D y ((g i * w093127 (t i) * (g i)⁻¹ - w093127 (t i)) *ᵥ u) ≤ w770535 D y u) →
    (A 0 * w093127 (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * w093127 (e 1) * (A 1)⁻¹ * (A 0 * w093127 (e 0) * (A 0)⁻¹ * p)).rank + 2

end w399838.w059462
