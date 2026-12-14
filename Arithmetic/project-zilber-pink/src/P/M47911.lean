import P.M75164
import P.M54694

set_option autoImplicit false
noncomputable section
namespace w581521.N
open Matrix Complex Filter Topology w581521.w063846
variable (D : w063846)

def w059037 (R : Type) [CommRing R] (x x' : w295602 D.n R) : w295602 D.n R := ad D.L R x *ᵥ x'
def v298013 {R : Type} [CommRing R] (g : w427199 D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def w165337 (g : w427199 D.n ℂ) (x y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ D.v132842 y *ᵥ (v337716 y - g *ᵥ v337716 x) = v337716 y - g *ᵥ v337716 x
def w456816 (y : w295602 D.n ℝ) : w427199 D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2
abbrev w523590 (n : ℕ) := Fin n → Fin n → ℂ

def w722121 : Prop := ∀ D : w063846, (∀ y₁ ∈ D.X, ContinuousOn (D.co y₁) D.X ∧ ∀ y ∈ D.X, D.pm y₁ *ᵥ D.co y₁ y = D.co y₁ y ∧
    D.w062698 (D.co y₁ y) y₁ y ∧ (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 ∧
    ∀ O ∈ 𝓝[D.X] y, D.co y₁ '' O ∈ 𝓝[{ξ | D.pm y₁ *ᵥ ξ = ξ}] D.co y₁ y) ∧
  ∀ Z : w295602 D.n ℝ, v298013 D (NormedSpace.exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, NormedSpace.exp (ad D.L ℝ Z) *ᵥ y ∈ D.X
def w781405 : Prop := ∀ D : w063846, (∀ Z, ad D.L ℂ Z ^ 3 = 0 → v298013 D (D.e2 Z)) ∧
  (∀ (a : D.w498032) z z', D.e2 (a.w366591 (z + z')) = D.e2 (a.w366591 z) * D.e2 (a.w366591 z')) ∧ ∀ x ∈ D.X, v298013 D (w456816 D x) ∧
    (∀ ξ, D.pm x *ᵥ ξ = ξ → ad D.L ℂ ξ ^ 3 = 0) ∧
    (∀ v : w427199 D.n ℝ, D.w746031 (v.map ofReal) x → v * ad D.L ℝ x = ad D.L ℝ x * v) ∧ ∀ g y, v298013 D g → w165337 D g x y →
      (∀ y', w165337 D g x y' → y' = y) ∧ (∀ g' y', v298013 D g' → (w165337 D g' y y' ↔ w165337 D (g' * g) x y')) ∧
      ∀ v, D.w746031 v y ↔ D.w746031 (g⁻¹ * v * g) x
def w943397 : Prop := ∀ D : w063846, ∀ y₀ ∈ D.X, ∀ y₁ ∈ D.X, ∃ Φ : w523590 D.n → w295602 D.n ℂ, AnalyticAt ℂ Φ (1 : w427199 D.n ℂ) ∧
  (∀ Z, y₀ = y₁ → fderiv ℂ Φ (1 : w427199 D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z) ∧ ∀ O ∈ 𝓝[D.X] y₁,
    ∀ᶠ g in 𝓝 (1 : w427199 D.n ℂ), v298013 D g → ∃ y ∈ O, w165337 D g y₁ y ∧ D.co y₀ y = Φ g
def w164586 : Prop := w722121 → w781405 → w943397
def w252701 : Prop := ∀ (D : w063846) (a : D.w498032), ∀ x₀ ∈ D.X, ∃ (k : ℕ) (ξ : Fin k → w295602 D.n ℂ), (∀ i, D.pm x₀ *ᵥ ξ i = ξ i) ∧
  (∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.X] x₀, ∃ p ∈ O,
    w165337 D (D.e2 (a.w366591 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x) ∧
  ∃ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ p ∈ O, ∀ p' ∈ O, ∀ x,
    w165337 D (D.e2 (a.w366591 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x → w165337 D (D.e2 (a.w366591 p'.1) * D.e2 (∑ i, p'.2 i • ξ i)) x₀ x → p = p'
def w308198 : Prop := w722121 → w781405 → w943397 → w252701
def w637107 {D : w063846} (a : D.w498032) (B : ℝ) : Set (w295602 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ a.K,
  D.w062698 (a.w366591 fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def w912355 : Prop := ∀ (D : w063846) (a : D.w498032), ∃ B, a.set ⊆ w637107 a B
def w268837 : Prop := w911354 fun D M κ _ θ => ∀ a : D.w498032, ∀ x₀ ∈ a.K, ∃ η : ℝ, 0 < η ∧
  ∃ Θ : (Fin a.m → ℂ) × w295602 D.n ℂ → κ → ℂ, AnalyticOnNhd ℂ Θ (Metric.ball 0 (Real.exp (Real.pi * η / M)) ×ˢ
    Metric.ball (D.co D.y₀ x₀) η) ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.w062698 (a.w366591 z) x y →
      w810138.w478944 (Θ (fun j => w810138.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
def w549177 : Prop := w810138.v028199.w239087 → w810138.F.w738794 → w781405 → w943397 → w252701 → w912355 → w268837 → w859593

def w417707 : Prop := ∀ (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ), ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
  (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
    (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop)
structure w560912 (W : ℤ → w508236 D.n) : Prop where
  anti : Antitone W
  w076362 : ∃ b, W b = ⊥ ∧ W (-b) = ⊤
  w059037 : ∀ b c, ∀ x ∈ W b, ∀ x' ∈ W c, w059037 D ℚ x x' ∈ W (b + c)
  dual : ∀ b x, x ∈ W (-b) ↔ ∀ x' ∈ W (b + 1), x ⬝ᵥ w825663 D.L ℚ *ᵥ x' = 0
structure w565168 (W : ℤ → w508236 D.n) (y H : w295602 D.n ℝ) (f : ℤ →₀ w295602 D.n ℝ) : Prop where
  mem : y ∈ D.X ∧ H ∈ D.pp y
  w779923 : ∀ b, ∀ x ∈ w398963 (W b), w059037 D ℝ H x - (b : ℝ) • x ∈ w398963 (W (b + 1))
  cmp : (f.sum fun _ x => x) = y ∧ ∀ b, w059037 D ℝ H (f b) = (b : ℝ) • f b
def w162231 : Prop := ∀ (D : w063846) P (c : ℝ) (𝒰 : Ultrafilter (w295602 D.n ℝ)), 0 < c → (∀ᶠ y in (𝒰 : Filter _), D.v035323 P c y) →
  ∃ W y₁ H f, w560912 D W ∧ w565168 D W y₁ H f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in (𝒰 : Filter _), ∃ Z ∈ w398963 (W 0), ‖Z‖ < ε ∧
    ∃ φ : ℤ → ℝ, MonotoneOn φ (insert 0 f.support) ∧ (∀ b, φ (-b) = -φ b) ∧
      y = NormedSpace.exp (ad D.L ℝ Z) *ᵥ f.sum fun b x => Real.exp (φ b) • x
def w524110 : Prop := w810138.v532899 → w722121 → w781405 → w943397 → w417707 → w162231
structure w693728 (y : w295602 D.n ℝ) {ι : Type} [Fintype ι] (e : ι → w295602 D.n ℝ) : Prop where
  w067924 : ∀ i j, w059037 D ℝ (e i) (e j) = 0 ∧ (i ≠ j → w059037 D ℝ (e i) (w456816 D y *ᵥ e j) = 0)
  w433116 : ∀ i, w059037 D ℝ (y - ∑ j, (e j + w456816 D y *ᵥ e j)) (e i) = 0
  sl2 : ∀ i, w059037 D ℝ (w059037 D ℝ (e i) (w456816 D y *ᵥ e i)) (e i) = -(2 : ℝ)⁻¹ • e i
  nil : ∀ s t : Finset ι, Disjoint s t → ad D.L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, w456816 D y *ᵥ e i) ^ 3 = 0
def w701412 : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∀ H ∈ D.pp y, ∃ (r : ℕ) (e : Fin r → w295602 D.n ℝ) (l : Fin r → ℝ), StrictAnti l ∧
  (∀ i, 0 < l i ∧ e i ≠ 0) ∧ w693728 D y e ∧ H = ∑ i, (-2 * l i) • w059037 D ℝ (e i) (w456816 D y *ᵥ e i)
def w310994 : Prop := ∀ (D : w063846) (ι : Type) [Fintype ι] (e : ι → w295602 D.n ℝ), ∀ y ∈ D.X, w693728 D y e →
  ∀ (m : ι → ℝ) x, x ≠ 0 → (∀ i, w059037 D ℝ ((-4 : ℝ) • w059037 D ℝ (e i) (w456816 D y *ᵥ e i)) x = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, (∃ k : ℤ, m i = k) ∧ (m i < 0 → w059037 D ℝ (e i) x ≠ 0)
def w033972 : Prop := ∀ (D : w063846) (ι : Type) [Fintype ι] (e : ι → w295602 D.n ℝ) (t : ι → ℝ), ∀ y ∈ D.X, w693728 D y e →
  (∀ i, 0 < t i) → D.w062698 (I • v337716 (∑ i, (-2 * (t i - 1)) • e i)) y
    (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • w456816 D y *ᵥ e i))
def top {D : w063846} (f : ℤ →₀ w295602 D.n ℝ) (b : ℤ) : w295602 D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
def w184742 : Prop := ∀ (D : w063846) W y H f, w560912 D W → w565168 D W y H f → ∃ (U : ℤ → w508236 D.n) (η : ℝ), 0 < η ∧ Antitone U ∧
  (∀ x ∈ U 1, ∀ x' ∈ U 1, w059037 D ℚ x x' = 0 ∧ ∀ x'' ∈ U 1, ad D.L ℚ x * ad D.L ℚ x' * ad D.L ℚ x'' = 0) ∧
  (∀ b, 0 < b → top f b ∈ w398963 (U b) ∧ ∀ z ∈ W 0, ∀ x ∈ U b, w059037 D ℚ z x ∈ U b) ∧ ∀ Y ∈ PointedCone.hull ℝ
    {N | ∃ b, 0 < b ∧ N ∈ w398963 (U b) ∧ ‖N - top f b‖ < η}, ∀ Y' ∈ w398963 (U 1), ‖Y'‖ < η → ∃ y', D.w062698 (I • v337716 (Y + Y')) y y'
def w218760 : Prop := w781405 → w701412 → w310994 → w033972 → w184742
def w516646 : Prop := w722121 → w781405 → w943397 → w162231 → w701412 → w033972 → w184742 → ∀ (D : w063846) P (c : ℝ), 0 < c →
  ∃ (𝒞 : Set D.w498032) (B : ℝ), 𝒞.Finite ∧ ∀ y, D.v035323 P c y → ∃ a ∈ 𝒞, y ∈ w637107 a B

def w745613 : Prop := ∀ (n : ℕ) (s : Set (Fin n)) (R : ℝ) (f : (Fin n → ℂ) → ℂ),
  DifferentiableOn ℂ f {q ∈ Metric.ball 0 R | ∀ j ∈ s, q j ≠ 0} →
  (∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → ∀ j ∈ s, Tendsto (fun w => w * f (Function.update q j w)) (𝓝[≠] 0) (𝓝 0)) →
  ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧ ∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → F q = f q

end w581521.N
