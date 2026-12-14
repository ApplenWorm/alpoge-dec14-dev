import P.M57602
import P.M07519

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)

abbrev w295602 (n : ℕ) (R : Type) := Fin n → R
abbrev w427199 (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev w508236 (n : ℕ) := Submodule ℚ (w295602 n ℚ)
abbrev w473129 (n : ℕ) := GL (Fin n) ℤ
structure w063846 where
  n : ℕ
  L : w148367 n
  y₀ : w295602 n ℝ
  mem : y₀ ∈ w715738 L
section
variable {n n' : ℕ}
def w729349 (x : w295602 n ℚ) : w295602 n ℝ := fun i => x i
def w684624 (x : w295602 n ℤ) : w295602 n ℚ := fun i => x i
def v337716 (y : w295602 n ℝ) : w295602 n ℂ := fun i => y i
def w398963 (U : w508236 n) : Submodule ℝ (w295602 n ℝ) := Submodule.span ℝ (w729349 '' (U : Set (w295602 n ℚ)))
def w217210 (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def w059429 (Γ : Subgroup (w473129 n)) (S : Set (w295602 n ℝ)) : Set (w295602 n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = v089970 γ y'}
def w502244 (u₁ : ℕ → w427199 n ℤ) (w188269 : ℕ → w427199 n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → w217210 N (w188269 N * A) (B * u₁ N)
def v743419 (u : ℕ → w427199 n ℤ) (U U' : w508236 n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, w684624 a ∈ U → ∃ b, w684624 b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace w063846
variable (D : w063846)
abbrev X : Set (w295602 D.n ℝ) := v202846 D.L D.y₀
def Sub (U : w508236 D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def w496948 (U : w508236 D.n) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ w729349 x ∈ w398963 U
def w668408 (U : w508236 D.n) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ w398963 U
def v460018 (U : w508236 D.n) (y : w295602 D.n ℝ) : Set (w295602 D.n ℝ) := {y' ∈ D.X | y' - y ∈ w398963 U}
def pp (y : w295602 D.n ℝ) : Submodule ℝ (w295602 D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def w457948 (U : w508236 D.n) (y : w295602 D.n ℝ) : ℕ := Module.finrank ℝ ↥(w398963 U ⊓ D.pp y) / 2
def v970510 (U : w508236 D.n) (y : w295602 D.n ℝ) : Prop := D.w496948 U y ∧ ∀ U', D.Sub U' → w398963 U ⊓ D.pp y ≤ w398963 U' → U ≤ U'
def v804134 (y : w295602 D.n ℝ) : w508236 D.n := sInf {U | D.Sub U ∧ y ∈ w398963 U}
def sd (y : w295602 D.n ℝ) : ℕ := D.w457948 (D.v804134 y) y
def v699124 (U : w508236 D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, w684624 b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • w684624 a - w684624 b) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0
def w499190 (M : ℕ) : Subgroup (w473129 D.n) := Subgroup.closure {γ | w323984 D.L D.y₀ γ ∧ w217210 M γ.1 1}
def w569409 (y : w295602 D.n ℝ) : w427199 D.n ℝ := -(w825663 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def w046811 (y : w295602 D.n ℝ) : w427199 D.n ℂ := ad D.L ℂ (v337716 y)
def pm (y : w295602 D.n ℝ) : w427199 D.n ℂ := (2 : ℂ)⁻¹ • (I • D.w046811 y - D.w046811 y ^ 2)
def v132842 (y : w295602 D.n ℝ) : w427199 D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.w046811 y + D.w046811 y ^ 2))
def co (y₁ y : w295602 D.n ℝ) : w295602 D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ v337716 y₁))
def e2 (Z : w295602 D.n ℂ) : w427199 D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def w062698 (Z : w295602 D.n ℂ) (x y : w295602 D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.v132842 y *ᵥ (v337716 y - D.e2 Z *ᵥ v337716 x) = v337716 y - D.e2 Z *ᵥ v337716 x
def w750543 (f : w295602 D.n ℝ → ℂ) : Prop :=
  ∃ φ : w295602 D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def w676963 (y : ℂ → w295602 D.n ℝ) : Prop := w810138.w750543 (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def w746031 (v : w427199 D.n ℂ) (y : w295602 D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.v132842 y) * v * D.v132842 y = 0
def w414667 : Set (w295602 D.n ℝ → ℂ) := {f | D.w750543 f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def w825404 (g : w427199 D.n ℂ) (y : w295602 D.n ℝ) : ℂ := (D.v132842 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.v132842 D.y₀ + (1 - D.v132842 D.y₀)).det
def w387038 (M k : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop := f ∈ D.w414667 ∧
  ∀ γ ∈ D.w499190 M, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def v463352 (D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure w498032 where
  m : ℕ
  N : Fin m → w295602 D.n ℤ
  K : Set (w295602 D.n ℝ)
  w115587 : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  w067924 : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.w062698 (∑ j, z j • fun i => (N j i : ℂ)) x y
  w236842 : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.w062698 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def w498032.w366591 (c : D.w498032) (z : Fin c.m → ℂ) : w295602 D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def w498032.set (c : D.w498032) : Set (w295602 D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.w062698 (c.w366591 fun j => I * t j) x y}
def w498032.Ext (c : D.w498032) (M : ℕ) {κ : Type} [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × w295602 D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.w062698 (c.w366591 z) x y →
      w478944 (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  w499379 : ∀ i, (fun y => θ y i) ∈ D.w414667
  full : ∃ k, 0 < k ∧ ∀ j f, D.w387038 M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : w810138.F.v827334 D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, w478944 (θ y) (θ y') ↔ ∃ γ ∈ D.w499190 M, y' = v089970 γ y
  w729444 : ∀ y, D.w676963 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.w498032, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.w498032, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.w499190 M, ∃ c ∈ 𝒞, v089970 γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev w704268 := (ℂ ≃+* ℂ) → w295602 D.n ℝ → w295602 D.n ℝ → (ℕ → w427199 D.n ℤ) → Prop
structure v410370 where
  r : ℕ → ℕ
  θ : ∀ M, w295602 D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  w180751 : D.w704268
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, w180751 σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ w217210 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      w217210 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, w180751 σ y y' u ∧ w217210 M (u M) 1) ∧
    ∀ y y' u, w180751 σ y y' u → w217210 M (u M) 1 → w810138.F.v089376 D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, w180751 (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.w499190 3, y' = v089970 γ y ∧ ∀ N, 0 < N → w217210 N (u N) γ.1
  inv : ∀ σ y y' u, w180751 σ y y' u → ∃ u', w180751 σ.symm y' y u' ∧ ∀ N, 0 < N → w217210 N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', w180751 σ y y' u → w180751 σ' y' y'' u' → w180751 (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → w180751 σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, w180751 σ x x' v ∧ w217210 M (v M) (u M)) ∧
      ∀ x' v, w180751 σ x x' v → w217210 M (v M) (u M) → w478944 (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end w063846

structure w911996 where
  C : ∀ D : w063846, D.v410370

end w581521
