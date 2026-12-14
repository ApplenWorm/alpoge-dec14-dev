import P.M41079
import P.M91625
import P.M19799
import P.M93254

set_option autoImplicit false
noncomputable section
namespace w581521.E
open Matrix Complex NumberField Filter Topology
open w692049 (w793557 w277309 w962158 Eqv v080436)
open W (w039537 w748115 v699051 v782114 w076074 w381933 w289150 v033979 w134706)
abbrev w870640 := IntermediateField ℚ ℂ

variable {D : w063846} (C : D.v410370)
def v419327 (k : w870640) (y : w295602 D.n ℝ) (u : ℕ → w427199 D.n ℤ) : Prop := ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) ∧ C.w180751 σ y y u
def w102596 (D : w063846) : Prop := ∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 a = 0) → a = 0
def w689164 (D : w063846) : Prop := v699051 D ∧ v782114 D ∧ w076074 D
variable (S : w911996)

def w248785 : Prop := ∀ D, Top.w976102 D → ∃ c : ℕ, ∀ y k η, (S.C D).w231743 k y → (S.C D).v489348 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).w180751 σ y y u → w217210 N (u N) 1
def w009005 : Prop := ∀ D₁ : w063846, v699051 D₁ → (¬ ∃ g m, Nonempty (w174642.v748001 D₁.L D₁.y₀ g m)) →
  ∃ (D : w063846) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), Top.w488272 D (LinearMap.range ι.mulVecLin) ∧ w689164 D ∧ w748115 D₁ D ι 1 X
def w678753 : Prop := ∀ (D D' : w063846) α, D.Hom D' α → ∃ c : ℕ, ∀ y k η, (S.C D).w231743 k y → (S.C D).v489348 k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (S.C D').w231743 k' (w039537 α y) ∧
    (S.C D').v489348 k' (w039537 α y) ((Module.finrank ℚ k + η + 2) ^ c)
def w298318 : Prop := ∀ (D : w063846) U y, Minimal (fun V => D.v970510 V y ∧ V ≠ ⊥) U → ∃ (D₁ : w063846) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ),
  v699051 D₁ ∧ Lie.v200799 D.L D₁.L φ ∧ (∀ x, w684624 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - Lie.w041377 φ *ᵥ D₁.y₀) * Lie.w041377 φ = 0 ∧
    ∀ k, (S.C D).w231743 k y → ∃ k', k ≤ k' ∧ (S.C D₁).w231743 k' D₁.y₀ ∧ ∀ σ u u₁, (∀ a ∈ k', σ a = a) → (S.C D).w180751 σ y y u →
      (S.C D₁).w180751 σ D₁.y₀ D₁.y₀ u₁ → ∀ N, 0 < N → w217210 N (u N * φ) (φ * u₁ N)
def w424432 : Prop := ∀ D₀ : w063846, v699051 D₀ → ∀ f, ∃ c : ℕ, ∀ (F : w870640) [NumberField F] [IsTotallyReal F] (j : w427199 D₀.n ℚ → F),
  Module.finrank ℚ F ≤ f → j 1 = 1 → (∀ a ∈ W.w137743 D₀, ∀ b ∈ W.w137743 D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) →
  ∃ (D : w063846) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* w427199 D.n ℚ), v699051 D ∧ D.n ≤ c ∧ w748115 D₀ D ι 1 X ∧
    X ≤ ((discr F).natAbs + 2) ^ c ∧ Set.range ω = W.w137743 D ∧ (∀ a ∈ W.w137743 D₀, ι * a = ω (j a) * ι) ∧
    Set.range w684624 = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : w295602 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ w684624 x} : Set (w295602 D.n ℚ))
def v405171 (D : w063846) (M w : ℕ) {r : ℕ} (z : w295602 D.n ℝ → Fin r → ℂ) (Δ : ℕ) : Prop :=
  (∀ y ∈ D.X, ∀ y' ∈ D.X, w810138.w478944 (z y) (z y') → ∃ γ ∈ D.w499190 M, y' = v089970 γ y) ∧
  (∀ M' k f, 0 < M' → D.w387038 M' (w * k) f → ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ D.X, P.eval₂ (MvPolynomial.eval (z y)) (f y) = 0) ∧
  ∀ k m (f : Fin m → w295602 D.n ℝ → ℂ), (∀ i, D.w387038 M k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
    m ≤ Δ * (k + 1) ^ w293545 D.L D.y₀
def w265044 : Prop := ∀ D₀, w689164 D₀ → ∀ n, ∃ (c : ℕ) (r : w063846 → ℕ → ℕ)
  (z : ∀ D M, w295602 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ v405171 D M w (z D M) ((X + 2) ^ c) ∧ w381933 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, w289150 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', v699051 D' → w748115 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ w134706 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.w750543 j ∧ v033979 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (w039537 α y)) (z D' M')

def w488489 : Prop := ∀ (n l : ℕ) [Fact l.Prime], ∃ c : ℕ, ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
  (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
    (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0

section
variable {𝔤 𝔰 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔰] [LieAlgebra ℂ 𝔰] (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤)
def w075903 : Submodule ℂ 𝔤 := ⨅ y : 𝔰, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 (f y))
def w479701 {r : ℕ} (e : Fin r → 𝔤) (𝓜 : Set 𝔤) : Set (Fin r → ℤ) := {μ | ∃ x ∈ 𝓜, ∀ i, ⁅x, e i⁆ = μ i • e i}
end
def w512857 : Prop := Lie.w142417 fun {𝔤 _ _ H _} b => Lie.w142417 fun {𝔰 _ _ H' _} b' => ∀ (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤) (𝓜 : Set 𝔤), f ≠ 0 →
  H'.map f ≤ H → (∀ x ∈ 𝓜, x ∈ H ∧ LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x ∧ x ∈ f.range.normalizer) →
  (∃ x ∈ 𝓜, x ∉ w075903 f) → ¬ Lie.Ab b'.A (w479701 (fun i => f (b'.e i)) 𝓜) →
  b.A.IsSymm ∧ 4 ≤ Module.finrank ℂ H' ∧ H ≤ f.range.normalizer ∧
    (∀ y, (∀ x ∈ H', ⁅f x, y⁆ = 0) → y ∈ f.range.toSubmodule ⊔ w075903 f) ∧ ∃ μ ∈ 𝓜, ∃ ν ∈ H, Lie.v062926 ν = ⊤ ∧
      Module.finrank ℂ ↥(w075903 f ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) <
        Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) ∧
      ((μ ∈ f.range ∧ Lie.v062926 ((2 : ℂ)⁻¹ • ν) = f.range.toSubmodule ⊔ w075903 f) ∨
        (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 ν) = f.range.toSubmodule ⊔ H.toSubmodule ∧ Module.finrank ℂ H ≤ 7))

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def w625294 (ε : ℝ) (A B : w427199 n ℚ_[l]) : Prop := ∀ i j, ‖(A - B) i j‖ < ε
def v734540 (α : w427199 n ℚ) : w427199 n ℚ_[l] := α.map Rat.cast
end
def w265173 (D : w063846) (l M : ℕ) : Set (w427199 D.n ℚ) := {α | D.Hom D α ∧ (∃ j, w962158 (l ^ j) α) ∧ Eqv l M α 1}
def w122920 : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime], ∀ Γ ≤ D.w499190 3,
  (∀ x, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = w277309 γ.1 - 1}) → ∃ ε > 0, ∀ g : w427199 D.n ℚ_[l], Lie.v298013 D.L g →
    w625294 ε g 1 → ∀ ε' > 0, ∃ γ ∈ Γ, w625294 ε' (v734540 (w277309 γ.1)) g
def w589770 : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : w427199 D.n ℚ_[l]) (a : w295602 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.v298013 D.L s → (minpoly ℚ_[l] (ad D.L ℚ_[l] a)).Separable → (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ w265173 D l M, ∃ (j : ℕ) (v v' : w427199 D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, w039537 τ x = x) ∧ Lie.v298013 D.L v ∧ Lie.v298013 D.L v' ∧ w625294 ε v 1 ∧ w625294 ε v' 1 ∧ v734540 τ * v = v * s ^ j * v' ∧
        s * v' = v' * s
def w416950 : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : w295602 D.n ℚ_[l]), w102596 D → 0 < M → M.Coprime l →
  IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0, ∃ α ∈ w265173 D l M, w625294 ε (v734540 α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))

def w973962 : Prop := w476069.v783589 fun {n _} H _ _ => ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) ϖ, w476069.v886995 O ϖ →
  ∃ c : ℕ, ∀ Δ ≤ w476069.G H ⊤ (⊤ : Subring K), (∀ g ∈ Δ, g⁻¹ ∈ Δ) → (∃ j : ℕ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ j * g a b ∈ O) →
    ∃ h ∈ w476069.U H (⊤ : Subring K) Set.univ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ c * (h⁻¹ * g * h : w427199 n K) a b ∈ O

def w415104 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y k η, (S.C D).w231743 k y → (S.C D).v489348 k y η → ∃ (k₀ : w870640) (_ : NumberField k₀),
  k₀ ≤ k ∧ (S.C D).w231743 k₀ y ∧ (S.C D).v489348 k₀ y (Module.finrank ℚ k * η) ∧
    Real.log |(discr k₀ : ℝ)| ≤ (Module.finrank ℚ k + η + 2) ^ c
def w137743 (D : w063846) (U : w508236 D.n) (z : w427199 D.n ℤ) : Prop := ∀ a, w684624 a ∈ U → w684624 (z *ᵥ a) ∈ U ∧
  ∀ b, w684624 b ∈ U → z *ᵥ ad D.L ℤ a *ᵥ b = ad D.L ℤ a *ᵥ z *ᵥ b
def w101002 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y k η, (S.C D).w231743 k y → (S.C D).v489348 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ p (v : w793557 p), ¬ p ∣ r → (∀ a ∈ k, v.σ a = a) → w306800.w767388 (S.C D) v y
def w007594 : Prop := ∀ D, w689164 D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → w962158 N δ → x ∈ D.X → (∀ y ∈ D.X, w039537 δ y = y ↔ y = x) →
  ∃ k, (S.C D).w231743 k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).v489348 k x ((N + 2) ^ c)
def w202300 (D : w063846) (U : w508236 D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U ⊔ D.w481399 U
def w290982 (D : w063846) (V : w508236 D.n) (t : w295602 D.n ℤ) (x : w295602 D.n ℝ) : Prop :=
  w684624 t ∈ V ∧ ∀ a ∈ V, ad D.L ℚ a *ᵥ w684624 t = 0 → ad D.L ℝ x *ᵥ w729349 a = 0
def w209483 : Prop := ∀ D, w689164 D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η → D.v970510 U y →
  D.v699124 U B → w202300 D U → x ∈ D.v460018 (D.w481399 U) y → w290982 D (D.w481399 U) t x → |t ⬝ᵥ w825663 D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).w231743 k' x ∧ (S.C D).v489348 k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).w180751 σ y y u → (S.C D).w180751 σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, w684624 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def w258227 : Prop := ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : w793557 p) y γ, w306800.w943200 D r₀ y → w217210 r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  w306800.w767388 (S.C D) v y → (S.C D).w180751 v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → w473129 D.n) (δ η : w427199 D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, w039537 η x = x) ∧ (∃ j, w962158 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, v080436 p M → w M ∈ D.w499190 3 ∧ (∀ M', v080436 p M' → M ∣ M' → w217210 M (w M).1 (w M').1) ∧
      Eqv p M (w277309 (w M).1 * δ) (w277309 (γ M ^ e * (w M).1))
def w767836 (D : w063846) (U : w508236 D.n) (y : w295602 D.n ℝ) : Prop := D.v970510 U y ∧ U ≤ D.v804134 y ∧
  ∀ U' ≤ U, U' ≠ ⊥ → ∀ (g : ℕ) (ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ) τ, ¬ Real D U' ρ y τ
def w771037 : Prop := ∀ (D : w063846) y k U, (S.C D).w231743 k y → w767836 D U y → ∀ l (v : w793557 l) (e : w427199 D.n ℂ) (Z : w295602 D.n ℂ),
  e * e = e → (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) → (∀ z, w137743 D ⊤ z → ∃ t : ℂ, e * z.map (Int.cast : ℤ → ℂ) = t • e) →
  Z ∈ Submodule.span ℂ (v337716 '' (w398963 U : Set (w295602 D.n ℝ))) → (e * ad D.L ℂ Z) ^ 3 = 0 →
  ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ, (∀ u, v419327 (S.C D) k y u → Tendsto (fun j => v.ν (MvPolynomial.eval
    (fun i => (e * (u (l ^ j)).map (Int.cast : ℤ → ℂ)) i.1 i.2) Q)) atTop (𝓝 0)) →
    MvPolynomial.eval (fun i => (e * D.e2 Z) i.1 i.2) Q = 0
def w238084 : Prop := ∀ (D : w063846) y k U, (S.C D).w231743 k y → w767836 D U y → ∀ l : ℕ, l.Prime → ∀ e : ℕ → w427199 D.n ℤ,
  (∀ j, w137743 D U (e j) ∧ w217210 (l ^ j) (e (j + 1)) (e j) ∧ ∀ z, w137743 D U z → ∃ t : ℤ, ∀ a, w684624 a ∈ U →
    ∀ i, (l : ℤ) ^ j ∣ (e j *ᵥ (z *ᵥ a - t • a)) i) →
  ∃ m : ℕ, ∀ j ≥ m, ∀ a, w684624 a ∈ U → ∃ u, v419327 (S.C D) k y u ∧ ∀ b, w684624 b ∈ U →
    ∀ i, (l : ℤ) ^ (2 * j - m) ∣ (e (2 * j) *ᵥ (u (l ^ (2 * j)) - 1 - (l : ℤ) ^ j • ad D.L ℤ a) *ᵥ b) i
def w621591 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y k η U, (S.C D).w231743 k y → (S.C D).v489348 k y η → w767836 D U y →
  ∃ N, D.v699124 U N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
structure Ext : Prop where
  fr : w883958 ∧ w112019 ∧ w655437 ∧ w288750 ∧ v286093 ∧ w573373 ∧ w365847 ∧ w700457
  lie : Lie.w725101 ∧ Lie.w264051 ∧ Lie.w876214 ∧ Lie.w410146 ∧ Lie.w763747 ∧ Lie.w696546 ∧ Lie.v824674 ∧ Lie.w677806 ∧ Lie.w473844 ∧ w512857 ∧ w424432
  w996693 : w009005 ∧ w678753 S ∧ w298318 S ∧ Top.w024916
  w265582 : w306800.w659548 ∧ w306800.w021439 S ∧ w306800.w870567 S ∧ w306800.w917669 S ∧ w306800.w804866 S ∧ w248785 S
  w : w265044 S ∧ W.w200049
def w190504 : Prop := w280036 → w306800.w021439 S → w258227 S
def w564473 : Prop := Ext S → w722121 → v019152 → w963937 → w122920 → w589770 → w416950 → w973962 → w415104 S → w101002 S → w007594 S → w771037 S
def w481746 : Prop := Ext S → v019152 → w209483 S
def w939202 : Prop := Ext S → w771037 S → w238084 S
def w169808 : Prop := Ext S → w280036 → w722121 → w275654 → v019152 → w963937 → w488489 → w370804 → w416950 → w415104 S → w101002 S → w007594 S → w209483 S →
  w258227 S → w771037 S → w238084 S → w621591 S
end w581521.E
