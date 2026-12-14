import P.M85544
import P.M96860
import P.M35656

set_option autoImplicit false
noncomputable section
namespace w581521.w975152
open Matrix Complex Polynomial
open w245920 (w704041 w704268 v729306 w477691 ev w851953)
open w851932 (v050344 One w022064)
open w692049 (w793557)
open Lie (w059037 v298013)
open NormedSpace (exp)

def w773707 {V : Type} [Sub V] (B : V → V → V) : V → V → Prop := Relation.ReflTransGen fun x y => B x y = y - x ∨ B x y = x - y
variable {n m : ℕ}
abbrev v083616 (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := α.map Rat.cast
def v665522 (y : w295602 n ℝ) : w295602 n ℂ := -I • v337716 y
def v116123 (A : w427199 n ℂ) (z : ℂ) : w427199 n ℂ := 1 + (z - 1) • (2 : ℂ)⁻¹ • (A ^ 2 + A) + (z⁻¹ - 1) • (2 : ℂ)⁻¹ • (A ^ 2 - A)
def w382967 (Q : w704041 n ℂ) (A : w427199 n ℂ) : ℂ := MvPolynomial.eval (fun i => A i.1 i.2) Q
def v950947 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : w427199 n ℤ_[p]) : w427199 n ℂ := (v729306 a).map j
def w447817 (g : w427199 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
section
variable (L : w148367 n)
def w792351 (x : w295602 n ℂ) : Prop := ad L ℂ x ^ 3 = ad L ℂ x
def w300119 : Submonoid (w427199 n ℂ) := .closure (Set.range fun a => exp (ad L ℂ a))
def w381933 {r : ℕ} (e f : Fin r → w295602 n ℂ) (σ : ℂ ≃+* ℂ) (a : w295602 n ℂ) : Prop := ∀ i, w059037 L ℂ a (σ ∘ e i) = 0 ∧ w059037 L ℂ a (σ ∘ f i) = 0
structure w765278 (μ : w295602 n ℂ) (k : ℕ) {d : ℕ} (R : w427199 d (w704041 n ℂ)) (w214359 : w295602 n ℂ →ₗ[ℂ] w427199 d ℂ) : Prop where
  mul : ∀ g ∈ w300119 L, ∀ h, R.map (w382967 · (g * h)) = R.map (w382967 · g) * R.map (w382967 · h)
  lie : ∀ a b, w214359 (w059037 L ℂ a b) = w214359 a * w214359 b - w214359 b * w214359 a
  ex : ∀ a, R.map (w382967 · (exp (ad L ℂ a))) = exp (w214359 a)
  wt : ∀ (P P' : w427199 n ℂ) a x (q : ℂ[X]) h, P' * P = 1 → P * diagonal a * P' ∈ w300119 L → ad L ℂ h = P * diagonal x * P' →
    (∀ J : Fin k → Fin n, q.eval (∏ s, a (J s)) = ∑ s, x (J s)) → aeval (R.map (w382967 · (P * diagonal a * P'))) q = w214359 h
  top : (k : ℂ) ∈ spectrum ℂ (w214359 μ) ∧ ∀ x, w792351 L x → (ad L ℂ x ^ 2).trace = (ad L ℂ μ ^ 2).trace → (k : ℂ) ∈ spectrum ℂ (w214359 x) →
    w773707 (w059037 L ℂ) μ x
end

def w400799 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : w427199 n ℤ_[p]), (∀ i i', (2 * p : ℤ_[p]) ∣ (a - 1) i i') → w447817 (v950947 j a)
def w856818 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (𝒮 : Set (w427199 n ℤ_[p])) (Q : w704041 n ℂ), (∀ a ∈ 𝒮, w382967 Q (v950947 j a) = 0) →
  (∀ a, (∀ m : ℕ, ∃ b ∈ 𝒮, ∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') → w382967 Q (v950947 j a) = 0) ∧
  ∀ Θ, (∀ Q', (∀ a ∈ 𝒮, ev (RingHom.id _) Q' (v729306 a) = 0) → w477691 j Q' Θ) → ∀ t : ℂ, w382967 Q (exp (t • Θ)) = 0
def w751762 : Prop := ∀ (n : ℕ) (Φ : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ) (𝔞 : Ideal (MvPolynomial (Fin n) ℂ)) (c : ℕ ⊕ ℕ → ℂ),
  (∀ j, Φ (.inl j) = ∑ i, .X i ^ j) → (∀ F, MvPolynomial.aeval Φ F ∈ 𝔞 → MvPolynomial.eval c F = 0) →
  ∃ x, (∀ f ∈ 𝔞, MvPolynomial.eval x f = 0) ∧ ∀ s, MvPolynomial.eval x (Φ s) = c s
def w121271 : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ), Lie.w661643 A → ¬ (Aᵀ = A ∧ 2 ≤ r) → ∃ μ₀, ∀ μ, Lie.w301072 A μ → μ ≠ 0 → Lie.w464435 A μ μ₀

def w644069 : Prop := ∀ D : w063846, (∀ g ∈ w300119 D.L, v298013 D.L g ∧ g⁻¹ ∈ w300119 D.L ∧ ∀ x, w792351 D.L x → w773707 (w059037 D.L ℂ) x (g *ᵥ x)) ∧
  (∀ y ∈ D.X, w792351 D.L (v665522 y) ∧ w773707 (w059037 D.L ℂ) (v665522 D.y₀) (v665522 y)) ∧ ∀ x x', w773707 (w059037 D.L ℂ) x x' → w773707 (w059037 D.L ℂ) x' x ∧ (w792351 D.L x → w792351 D.L x')
def w007165 : Prop := ∀ (D : w063846) μ, w792351 D.L μ → ∃ k d R w214359, w765278 D.L μ k (d := d) R w214359
def w943086 : Prop := ∀ (D : w063846) g, v298013 D.L g → w447817 g → g ∈ w300119 D.L
def w447711 : Prop := ∀ (D : w063846) (d : ℕ) (w214359 : w295602 D.n ℂ →ₗ[ℂ] w427199 d ℂ) x x', (∀ a b, w214359 (w059037 D.L ℂ a b) = w214359 a * w214359 b - w214359 b * w214359 a) →
  (∀ Q, w245920.v601406 D Q → MvPolynomial.aeval x Q = MvPolynomial.aeval x' Q) → ∀ t : ℂ, (exp (t • w214359 x)).trace = (exp (t • w214359 x')).trace
def w145554 : Prop := ∀ (D D' : w063846) α, (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) → Function.Injective α.mulVec →
  Top.w042895 D' (LinearMap.range α.mulVecLin) → ∃ β : Matrix (Fin D.n) (Fin D'.n) ℂ, β * v083616 α = 1 ∧
    ∀ x, β * ad D'.L ℂ x = ad D.L ℂ (β *ᵥ x) * β
def w460411 : Prop := ∀ (D : w063846) E r A (P : Lie.w290982 D.L D.y₀ E (r := r) A ⊤), ¬ (Aᵀ = A ∧ 2 ≤ r) → ∀ x x', w792351 D.L x → w792351 D.L x' →
  (∀ σ, w381933 D.L P.e P.f σ x ↔ w381933 D.L P.e P.f σ x') → w773707 (w059037 D.L ℂ) x x'
def w945320 : Prop := w260135.w102575 → w644069 → w121271 → w460411
def w948085 : Prop := ∀ (D : w063846) E r A (P : Lie.w290982 D.L D.y₀ E (r := r) A ⊤), Lie.w296332 E → D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) →
  ∃ (D' : w063846) (α : _), Top.w925012 D D' α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (Top.v930451 D' E) ∧ Lie.v114827 D'.L ∧
    (∀ σ, ∃ K : Submodule ℂ (w295602 D'.n ℂ), (∀ x, ∀ y ∈ K, w059037 D'.L ℂ x y ∈ K) ∧ ∀ a, v083616 α *ᵥ a ∈ K ↔ w381933 D.L P.e P.f σ a) ∧
    ∀ c, ad D'.L ℂ c * v083616 α = 0 → (∀ b, ad D'.L ℂ b * v083616 α = 0 → w059037 D'.L ℂ c b = 0) → c = 0
def w401679 (D D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x h h', w792351 D'.L (v083616 α *ᵥ x) → w773707 (w059037 D'.L ℂ) (v083616 α *ᵥ x) h' →
  ad D'.L ℂ h' * v083616 α = v083616 α * ad D.L ℂ h → (∀ b, ad D'.L ℂ b * v083616 α = 0 → w059037 D'.L ℂ h' b = 0) → w773707 (w059037 D.L ℂ) x h
def w488032 : Prop := ∀ D : w063846, D.v970510 ⊤ D.y₀ → ∃ D' α U₀, D.Hom D' α ∧ Function.Injective α.mulVec ∧ Top.w488272 D' U₀ ∧
  (∀ x, α *ᵥ x ∈ U₀) ∧ w401679 D D' α
def w297445 : Prop := Lie.w725101 → Lie.w763747 → Lie.w832049 → Top.w710439 → Top.w335341 → w644069 → w145554 → w460411 → w948085 → w488032

def w524347 : Prop := (∀ (D : w063846) U y, D.v970510 U y → ∃ (D₁ : w063846) (α : _), w234091.w287700 D₁ D ⊤ α D₁.y₀ y ∧ Function.Injective α.mulVec ∧
    U = LinearMap.range α.mulVecLin) ∧ ∀ (D₁ D : w063846) (C₁ : D₁.v410370) (C : D.v410370) α y₁ y, w234091.w287700 D₁ D ⊤ α y₁ y →
  (∀ σ u₁ u, C₁.w180751 σ y₁ y₁ u₁ → C.w180751 σ y y u → w502244 u₁ u α α) ∧
  ∀ k, (Function.Injective α.mulVec → C.w231743 k y → ∃ k', k ≤ k' ∧ C₁.w231743 k' y₁) ∧
    (D₁.Hom D α → y = w343542 α *ᵥ y₁ → C₁.w231743 k y₁ → ∃ k', k ≤ k' ∧ C.w231743 k' y)
def v692238 : Prop := ∀ (D : w063846) (C : D.v410370) k y (l : ℕ) [Fact l.Prime], C.w231743 k y → ∃ ρ : (ℂ ≃+* ℂ) → w427199 D.n ℤ_[l],
  (∀ σ, v050344 k σ → (∀ a, w704268 C σ y y a ↔ a = ρ σ) ∧ v298013 D.L (ρ σ) ∧ (∀ i : ℕ, ρ (σ ^ i) = ρ σ ^ i) ∧
    ∀ u, C.w180751 σ y y u → ∀ j i i', (l : ℤ_[l]) ^ j ∣ ρ σ i i' - u (l ^ j) i i') ∧
  ∀ (k' : Top.w559729) (r m : ℕ) σ, FiniteDimensional ℚ k' → k ≤ k' → 0 < r → v050344 k' σ → ∃ (q : ℕ) (v : w793557 q), ¬ q ∣ r ∧ One v k' ∧
    ∀ i i', (l : ℤ_[l]) ^ m ∣ ρ σ i i' - ρ v.σ i i'
def w778952 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, w306800.w943200 D r₀ y → (S.C D).w231743 k y →
  ∃ (c r : ℕ) (k' : Top.w559729), 0 < r ∧ FiniteDimensional ℚ k' ∧ ∀ q (v : w793557 q), ¬ q ∣ r → One v k' → ∃ (e N : ℕ) (δ : w427199 D.n ℚ),
    0 < e ∧ 0 < N ∧ v298013 D.L (v083616 δ) ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ w022064 δ, ‖b‖ = 1 ∧ IsIntegral ℤ (q ^ c * b)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ) a, l ≠ q → w704268 (S.C D) v.σ y y a → ∃ W ∈ w300119 D.L, W * v083616 δ ^ e = v950947 j a ^ N * W
def w624765 : Prop := w234091.w276988 → w851932.w851079 → w851932.w383877 → w851932.w101002 → w400799 → w943086 → ∀ S, w293723.w021439 S → w778952 S
def w365185 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, w306800.w943200 D r₀ y → (S.C D).w231743 k y →
  ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ h, w773707 (w059037 D.L ℂ) (v665522 y) h ∧ ∀ Q,
    (∀ σ a, v050344 k σ → w704268 (S.C D) σ y y a → w382967 Q (v950947 j a) = 0) → ∀ z, z ≠ 0 → w382967 Q (v116123 (ad D.L ℂ h) z) = 0
def w187891 : Prop := w851932.w383877 → w851932.w896733 → w400799 → w856818 → w751762 → w644069 → w007165 → w943086 → w447711 → v692238 → ∀ S, w778952 S → w851953 S → w365185 S
def w983257 (S : w911996) : Prop := ∀ D y k, (S.C D).w231743 k y → ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ (s : ℕ) (Z : Fin s → w295602 D.n ℂ)
  (g : w427199 D.n ℂ), (∀ i, Z i ∈ Submodule.span ℂ (v337716 '' (w398963 (D.v804134 y) : Set (w295602 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : w427199 D.n ℚ) (Q : w704041 D.n ℂ), (∀ a, A *ᵥ a ∈ D.w107538 (D.v804134 y)) →
    (∀ σ a, v050344 k σ → w704268 (S.C D) σ y y a → w382967 Q (v950947 j a * v083616 A) = 0) →
    ∀ z : ℂ, z ≠ 0 → w382967 Q (g * (1 + (z - 1) • D.v132842 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * v083616 A) = 0
def w489584 : Prop := w234091.w792789 → w234091.w276988 → w700457 → w306800.w659548 → w644069 → w524347 → v692238 → w488032 → ∀ S, w365185 S → w983257 S
def w502080 : Prop := ∀ S, w983257 S → w306800.w917669 S

end w581521.w975152
