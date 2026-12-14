import P.M83427
import P.M80093
import P.M61201
import P.M58596

set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix Complex NumberField Filter Topology
open w692049 (w793557 w277309 w962158 Eqv v080436 v166931 v155653)
open W (w039537 w748115 v699051)
open w926680 (v782114 w871141)
open E hiding w248785 w258227 w007594 w209483 w009005 Ext w190504 w564473 w939202 w481746 w169808 w771037 w238084 w265044 w689164 v405171
open Top (w976102 w488272)
variable (S : w911996)

def w248785 : Prop := ∀ D, Top.w976102 D → ∃ c n : ℕ, ∀ y k η, (S.C D).w231743 k y → (S.C D).v489348 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).w180751 σ y y u → w217210 N (u N) 1
def w009005 : Prop := ∀ D₁ : w063846, v699051 D₁ → (¬ ∃ g m, Nonempty (w174642.v748001 D₁.L D₁.y₀ g m)) →
  ∃ (D : w063846) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), w488272 D (LinearMap.range ι.mulVecLin) ∧ v782114 D ∧ w748115 D₁ D ι 1 X
def w258227 : Prop := ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : w793557 p) y γ, w293723.w686899 v → w306800.w943200 D r₀ y → w217210 r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  w306800.w767388 (S.C D) v y → (S.C D).w180751 v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → w473129 D.n) (δ η : w427199 D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, w039537 η x = x) ∧ (∃ j, w962158 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, v080436 p M → w M ∈ D.w499190 3 ∧ (∀ M', v080436 p M' → M ∣ M' → w217210 M (w M).1 (w M').1) ∧
      Eqv p M (w277309 (w M).1 * δ) (w277309 (γ M ^ e * (w M).1))
def w007594 : Prop := ∀ D, v782114 D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → w962158 N δ → x ∈ D.X → (∀ y ∈ D.X, w039537 δ y = y ↔ y = x) →
  ∃ k, (S.C D).w231743 k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).v489348 k x ((N + 2) ^ c)
def w209483 : Prop := ∀ D, v782114 D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η → D.v970510 U y →
  D.v699124 U B → w202300 D U → x ∈ D.v460018 (D.w481399 U) y → w290982 D (D.w481399 U) t x → |t ⬝ᵥ w825663 D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).w231743 k' x ∧ (S.C D).v489348 k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).w180751 σ y y u → (S.C D).w180751 σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, w684624 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def w361079 : Prop := ∀ (D : w063846) U y (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : w295602 D.n ℚ_[l]), D.v970510 U y → 0 < M → M.Coprime l →
  Z ∈ Submodule.span ℚ_[l] ((fun (x : w295602 D.n ℚ) i => (x i : ℚ_[l])) '' (U : Set _)) → IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0,
    ∃ α ∈ w265173 D l M, (∀ a ∈ D.w481399 U, α *ᵥ a = a) ∧ U.map α.mulVecLin = U ∧ w625294 ε (v734540 α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))
structure Ext : Prop where
  lie : Lie.w763747 ∧ Lie.w696546 ∧ Lie.v824674 ∧ Lie.w677806 ∧ Lie.w473844 ∧ w512857 ∧ w424432
  w996693 : w009005 ∧ w678753 S ∧ w298318 S ∧ Top.w024916
  w265582 : w306800.w659548 ∧ w293723.w021439 S ∧ w380013.w870567 S ∧ w306800.w917669 S ∧ w306800.w804866 S ∧ w248785 S
  w : w926680.w926431 S ∧ w926680.w303248 ∧ w926680.w624951 ∧ w926680.w727806
  ar : w280036 ∧ w722121 ∧ w415104 S ∧ w101002 S ∧ w122920 ∧ w589770 ∧ w416950 ∧ w361079

section
variable {l : ℕ} [Fact l.Prime] {D : w063846}
def w977758 {n : ℕ} (u : ℕ → w427199 n ℤ) (g : w427199 n ℚ_[l]) : Prop := Tendsto (fun j => (u (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) atTop (𝓝 g)
def w435135 {n : ℕ} (L : w148367 n) (g : w427199 n ℚ_[l]) (a : w295602 n ℚ_[l]) : Prop := ∃ m : ℕ, 0 < m ∧
  Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (m * l ^ j) - 1)) atTop (𝓝 (ad L ℚ_[l] a))
variable (l) in
def v056009 (C : D.v410370) (k : w870640) (y : w295602 D.n ℝ) : Submodule ℚ_[l] (w295602 D.n ℚ_[l]) := Submodule.span ℚ_[l]
  {b | ∃ ω ∈ W.w137743 D, ∃ u g a, v419327 C k y u ∧ w977758 u g ∧ w435135 D.L g a ∧ b = v734540 ω *ᵥ a}
end
def w275183 : Prop := ∀ (D : w063846) y k U, (S.C D).w231743 k y → w767836 D U y → ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U,
  (fun i => (x i : ℚ_[l])) ∈ v056009 l (S.C D) k y

section
variable (D : w063846) (Γ : Subgroup (w473129 D.n))
def w212964 (k : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop := f ∈ D.w414667 ∧
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def w816164 (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ D.w499190 M ≤ Γ ∧ Γ ≤ D.w499190 3
def w518530 (Z : ℕ) (Ξ : Finset (w295602 D.n ℝ)) : Prop := ∀ y ∈ Ξ, y ∈ D.X ∧ ∀ y' ∈ Ξ, ∀ γ ∈ Γ,
  Z * ((v089970 γ y' - y) ⬝ᵥ D.w569409 y *ᵥ (v089970 γ y' - y)) < 1 → γ = 1 ∧ y' = y
def w426908 (U : w508236 D.n) (x : w295602 D.n ℝ) (δ : ℕ) : Prop := D.w496948 U x ∧ D.w457948 U x < w293545 D.L D.y₀ ∧
  ∀ (k : ℕ) (f : Fin (δ * (k + 1) ^ D.w457948 U x + 1) → w295602 D.n ℝ → ℂ), (∀ i, w212964 D Γ k (f i)) →
    ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.v460018 U x, ∑ i, a i * f i y = 0
def v523025 (Ξ : Set (w295602 D.n ℝ)) (δ : ℕ) : Prop := ∃ (m : ℕ) (U : Fin m → w508236 D.n) (x : Fin m → w295602 D.n ℝ) (d : Fin m → ℕ),
  ∑ i, d i ≤ δ ∧ (∀ i, w426908 D Γ (U i) (x i) (d i)) ∧ ∀ y ∈ Ξ, ∃ i, y ∈ w059429 Γ (D.v460018 (U i) (x i))
end

abbrev w271790 (D₀ D : w063846) := Matrix (Fin D.n) (Fin D₀.n) ℚ
section
variable {D₀ D : w063846} (Γ : Subgroup (w473129 D.n)) (M : ℕ) (A : Finset (w271790 D₀ D))
abbrev w141995 (D₀ : w063846) (M : ℕ) := Submonoid (w427199 D₀.n (ZMod (M ^ 3)))
def w397177 (𝒢 : w141995 D₀ M) : Prop := ∀ γ₀ ∈ D₀.w499190 3, γ₀.1.map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢 →
  ∀ α ∈ A, ∃ β ∈ A, ∃ γ ∈ Γ, α * w277309 γ₀.1 = w277309 γ.1 * β
def w460300 (n : ℕ) (X : ℝ) : Prop := v699051 D ∧ D.n ≤ n ∧ w816164 D Γ M ∧ 2 ≤ X ∧ Real.log M ≤ X ∧ Real.log A.card ≤ X ∧
  ∃ (ι : w271790 D₀ D) (Y : ℕ), w748115 D₀ D ι Y Y ∧ (Y : ℝ) ≤ X ∧ ∀ α ∈ A, w748115 D₀ D α M Y ∧ (∀ i j, (α i j).den ∣ M) ∧
    (∀ ω ∈ W.w137743 D₀, ∃ ω' ∈ W.w137743 D, α * ω = ω' * α ∧ ι * ω = ω' * ι) ∧
    ∀ a, (M : ℚ) • w684624 a ∈ Submodule.span ℤ {v | ∃ z x, w137743 D ⊤ z ∧ v = w277309 z *ᵥ α *ᵥ w684624 x}
def w806778 (𝒢 : w141995 D₀ M) (k : w870640) (X : ℝ) (y : w295602 D₀.n ℝ) : Prop := (S.C D₀).w231743 k y ∧ (S.C D₀).v489348 k y X ∧
  (Module.finrank ℚ k : ℝ) ≤ X ∧ ∀ u, v419327 (S.C D₀) k y u → (u (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def w934757 (p p' E Z R : ℕ) (x : w295602 D₀.n ℝ) : Prop := ∀ g : w271790 D₀ D → w427199 D₀.n ℚ, (∀ α, ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧
  D₀.Hom D₀ (g α) ∧ w962158 (p ^ a * p' ^ b) (g α) ∧ Eqv (p * p') (M ^ 3) (g α) 1) →
    ∃ Ξ : Finset _, R ≤ Ξ.card ∧ w518530 D Γ Z Ξ ∧ ∀ b ∈ Ξ, ∃ α ∈ A, b = w039537 (α * g α) x
end
def w448263 : Prop := ∀ D₀, v782114 D₀ → ∀ n, ∃ c : ℕ, ∀ D X Γ M (A : Finset (w271790 D₀ D)) 𝒢 k x y x' p p' (v : w793557 p) (v' : w793557 p')
  (E Z δ R : ℕ), w460300 Γ M A n X → w397177 Γ M A 𝒢 → w806778 S M 𝒢 k X x → w806778 S M 𝒢 k X y → w806778 S M 𝒢 k X x' → p ≠ p' →
  M.Coprime (p * p') → (E + Z + p + p' : ℝ) ≤ X → v155653 (S.C D₀) v E (M ^ 3) x y → v155653 (S.C D₀) v' E (M ^ 3) y x' →
  v523025 D Γ {b | ∃ α ∈ A, b = w039537 α x} δ → w934757 Γ M A p p' E Z R x' → (R : ℝ) ≤ δ * X ^ c

def w914793 {ι : Type} (x : ι → ℂ) : Prop := ∀ i, IsIntegral ℤ (x i)
section
variable (D : w063846)
def v657442 (U : w508236 D.n) : w508236 D.n := Submodule.span ℚ {b | ∃ ω ∈ W.w137743 D, ∃ a ∈ U, b = ω *ᵥ a}
def w525304 (U : w508236 D.n) (t : w295602 D.n ℤ) : w508236 D.n := D.w481399 U ⊓ LinearMap.ker (ad D.L ℚ (w684624 t)).mulVecLin
structure w997872 (y : w295602 D.n ℝ) (U : w508236 D.n) (t : w295602 D.n ℤ) (B : ℕ) : Prop where
  w336717 : w767836 D U y ∧ ∃ N ≤ B, D.v699124 (v657442 D U) N
  w524655 : w290982 D (D.w481399 U) t y ∧ (∀ i, |t i| ≤ B) ∧ ∀ a ∈ w525304 D U t, ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0
def w107230 (U : w508236 D.n) (e : w427199 D.n ℂ) : Prop := e * e = e ∧ eᵀ * w825663 D.L ℂ = w825663 D.L ℂ * e ∧ Minimal (fun V : Submodule ℂ _ =>
  V ≠ ⊥ ∧ V ≤ v015092 (v657442 D U) ∧ ∀ a ∈ v657442 D U, ∀ b ∈ V, w871141 (ad D.L ℚ a) *ᵥ b ∈ V) (LinearMap.range e.mulVecLin)
structure v261831 (y : w295602 D.n ℝ) (U : w508236 D.n) (t : w295602 D.n ℤ) (E : ℕ) (x : w295602 D.n ℝ) (𝔱 : w508236 D.n) (δ : w427199 D.n ℚ) : Prop where
  tor : D.w668408 𝔱 x ∧ D.w481399 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  reg : D.Hom D δ ∧ (∃ N ≤ E, w962158 N δ) ∧ (minpoly ℚ δ).Separable ∧ D.n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  sub : x ∈ D.v460018 (v657442 D U) y ∧ 𝔱 ≤ v657442 D U ⊔ w525304 D U t
def w346320 (K : w870640) (e : w427199 D.n ℂ) (𝔱 : w508236 D.n) : Prop := ∀ ν ∈ v015092 𝔱, e *ᵥ ν = ν → ν ≠ 0 →
  (∀ z ∈ spectrum ℂ (ad D.L ℂ ν), ∃ q : ℚ, z = q) → ∀ a ∈ v015092 𝔱,
    e *ᵥ a ∈ Submodule.span ℂ {b | ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) ∧ b = σ ∘ ν}
def v208099 {G : Type} [Group G] (ρ : G → ℕ → w427199 D.n ℤ) : Prop := ∀ g, w217210 3 (ρ g 3) 1 ∧ ∀ N, 0 < N → w217210 N (ρ 1 N) 1 ∧
  (∀ N', N' ∣ N → w217210 N' (ρ g N') (ρ g N)) ∧ (∀ h, w217210 N (ρ (g * h) N) (ρ g N * ρ h N)) ∧
  (∀ a, w217210 N (ρ g N * ad D.L ℤ a) (ad D.L ℤ (ρ g N *ᵥ a) * ρ g N)) ∧ ∀ z, w137743 D ⊤ z → w217210 N (ρ g N * z) (z * ρ g N)
end
def w570455 {n : ℕ} (V : w508236 n) (u : ℕ → w427199 n ℤ) : Prop := ∀ N : ℕ, 0 < N → ∀ a, w684624 a ∈ V → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i
section
variable {D D' : w063846} (ψ : Matrix (Fin D'.n) (Fin D.n) ℂ)
structure v033979 (U : w508236 D.n) (U' : w508236 D'.n) (β : w271790 D D') (e : w427199 D.n ℂ) (e' : w427199 D'.n ℂ) : Prop where
  fac : w107230 D U e ∧ w107230 D' U' e'
  iso : U.map β.mulVecLin = U' ∧ ∀ a ∈ U, (β *ᵥ a = 0 → a = 0) ∧ ∀ b ∈ U, β *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (β *ᵥ a) *ᵥ β *ᵥ b
  psi : ψ * e = ψ ∧ ∀ a ∈ v015092 U, ψ *ᵥ a = e' *ᵥ w871141 β *ᵥ a
def w420888 (p E : ℕ) (δ : w427199 D.n ℚ) : Prop := ∃ q ≤ E, 0 < q ∧ ∃ j : ℕ, ∀ π ∈ Algebra.adjoin ℂ {w871141 δ}, π * π = π →
  ∀ a, w914793 (ψ *ᵥ a) → w914793 (((q * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)
def w599269 (q N : ℕ) : Prop := 0 < N ∧ ∃ j : ℕ, ∀ i, w914793 ((((N * q ^ j : ℕ) : ℂ) • ψ) i)
end
def w558999 (Q : ℕ → ∀ {D D' : w063846}, Matrix (Fin D'.n) (Fin D.n) ℂ → w427199 D.n ℂ → w295602 D.n ℝ → w508236 D.n → w295602 D.n ℤ → ℝ → Prop) : Prop :=
  ∀ D U₀ D' w804857, w488272 D U₀ → v782114 D → w488272 D' w804857 → ∃ c : ℕ, ∀ y ∈ w398963 U₀, ∀ y' ∈ w398963 w804857, ∀ k η U U' t (B : ℕ) β e e' ψ,
    (S.C D).w231743 k y → (S.C D).v489348 k y η → (S.C D').w231743 k y' → (S.C D').v489348 k y' η → w997872 D y U t B → w767836 D' U' y' →
    (∃ N ≤ B, D'.v699124 (v657442 D' U') N) → v033979 ψ U U' β e e' → (∀ σ u u', (∀ a ∈ k, σ a = a) → (S.C D).w180751 σ y y u →
      (S.C D').w180751 σ y' y' u' → w234091.w693517 u u' U β β) → Q c ψ e y U t (Module.finrank ℚ k + η + B + 2)
def w282952 : Prop := w558999 S fun c _ _ ψ _ _ _ _ X => ∃ N, w599269 ψ 1 N ∧ (N : ℝ) ≤ X ^ c
def w262011 : Prop := ∀ f : ℕ, w558999 S fun c D _ ψ e y U t X => ∀ (K : w870640) [NumberField K] (r : ℕ), Module.finrank ℚ K ≤ f → 0 < r →
  ∃ (p : ℕ) (v : w793557 p) (E : ℕ) (P : Polynomial ℚ), ¬ p ∣ r ∧ (p + E : ℝ) ≤ (X + Real.log |(discr K : ℝ)| + Real.log r) ^ c ∧
    ∀ M, v080436 p M → ∃ x 𝔱 δ, minpoly ℚ δ = P ∧ v261831 D y U t E x 𝔱 δ ∧ w420888 ψ p E δ ∧ w346320 D K e 𝔱 ∧
      v155653 (S.C D) v E M x y ∧ v155653 (S.C D) v E M y x
def w811879 : Prop := ∀ D D' : w063846, v782114 D → ∃ n : ℕ, ∀ j : ℕ, ∃ c : ℕ, ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  w997872 D y U t B → w767836 D' U' y' → (∃ N ≤ B, D'.v699124 (v657442 D' U') N) → v033979 ψ U U' β e e' → ∃ (K : w870640) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → v261831 D y U t E x 𝔱 δ → w420888 ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' w123008 δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → v261831 D y U t E x' w123008 δ' →
    w420888 ψ p' E δ' → w346320 D K e w123008 → IsLeast {N | w599269 ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : w063846) (Γ : _) (M : ℕ) (A : Finset (w271790 D D₁)) (𝒢 : _) (Y d R : ℕ), w460300 Γ M A n Y ∧ w397177 Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ v523025 D₁ Γ {b | ∃ α ∈ A, b = w039537 α x} d ∧ w934757 Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', v208099 D (G := G) ρ → ((∀ g, w570455 𝔱 (ρ g)) ∨ (∀ g, w570455 w123008 (ρ g)) ∨ (v208099 D' ρ' ∧
          ∀ g, v743419 (ρ g) U U ∧ w570455 (w525304 D U t) (ρ g) ∧ w234091.w693517 (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def w588463 : Prop := ∀ D U₀, w488272 D U₀ → ∃ c : ℕ, ∀ y ∈ w398963 U₀, ∀ k η U, (S.C D).w231743 k y → (S.C D).v489348 k y η → w767836 D U y →
  ∃ N, D.v699124 (v657442 D U) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def w101737 : Prop := ∀ (D : w063846) U y, w767836 D U y → w202300 D (v657442 D U) ∧ ∀ e V x 𝔱, w107230 D U e → D.w668408 V y → (∀ a ∈ V, ∀ b ∈ v657442 D U, ad D.L ℚ a *ᵥ b ∈ v657442 D U) →
  x ∈ D.v460018 V y → D.w668408 𝔱 x → D.w481399 𝔱 = 𝔱 → 𝔱 ≤ V → let H := LinearMap.range e.mulVecLin
  let C := ⨅ a ∈ H, LinearMap.ker (ad D.L ℂ a).mulVecLin
  let w := fun a (z : ℂ) => Module.End.eigenspace (ad D.L ℂ a).mulVecLin z
  4 ≤ Module.finrank ℂ ↥(H ⊓ v015092 𝔱) ∧ ∃ (ε : w427199 D.n ℂ) (σ : ℂ ≃+* ℂ) (μ ν : _), ε * ε = ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (w871141 '' W.w137743 D) ∧ (∀ ω ∈ W.w137743 D, ∃ z : ℂ, ε * w871141 ω = z • ε) ∧ μ = ε *ᵥ (σ ∘ (-I • v337716 x)) ∧
    (∀ a b c, ε *ᵥ a = a → (∀ s ∈ v015092 𝔱, (∃ z, a ∈ w s z) ∧ ∃ z, b ∈ w s z) → a ∉ v015092 𝔱 → c = ad D.L ℂ a *ᵥ b → c ∉ v015092 𝔱 →
      ad D.L ℂ a *ᵥ c = 0) ∧ ν ∈ v015092 𝔱 ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, w ν i = ⊤ ∧
    Module.finrank ℂ ↥(C ⊓ w μ 1) < Module.finrank ℂ ↥(H ⊓ w μ 1) ∧ ((μ ∈ H ∧ ⨆ i : ℤ, w ν (2 * i) = H ⊔ C) ∨
      ((w ν 0).map ε.mulVecLin = H ⊔ (v015092 𝔱).map ε.mulVecLin ∧ Module.finrank ℂ ((v015092 𝔱).map ε.mulVecLin) ≤ 7))

def w190504 : Prop := Ext S → w258227 S
def w799856 : Prop := Ext S → w101737
def w481746 : Prop := w926680.w926431 S → w209483 S
def w869455 : Prop := w209483 S → w007594 S
def w091783 : Prop := Ext S → w007594 S → w101737 → w275183 S
def w350914 : Prop := Ext S → w258227 S → w275183 S → w101737 → w588463 S
def w422882 : Prop := Ext S → w258227 S → w275183 S → w101737 → w262011 S
def w170018 : Prop := Ext S → w101737 → w811879
def w185417 : Prop := Ext S → w448263 S
def w378878 : Prop := w007594 S → w262011 S → w811879 → w448263 S → w282952 S
def w058167 : Prop := Ext S → w101737 → w209483 S → w588463 S → w282952 S → w621591 S
theorem w120893 (x : Ext S) (h1 : w190504 S) (h2 : w799856 S) (h3 : w481746 S) (h4 : w869455 S) (h5 : w091783 S) (w911673 : w350914 S)
    (h7 : w422882 S) (w376869 : w170018 S) (w004267 : w185417 S) (w754179 : w378878 S) (w206190 : w058167 S) : w621591 S :=
  have r := h5 x (h4 (h3 x.w.1)) (h2 x)
  w206190 x (h2 x) (h3 x.w.1) (w911673 x (h1 x) r (h2 x)) (w754179 (h4 (h3 x.w.1)) (h7 x (h1 x) r (h2 x)) (w376869 x (h2 x)) (w004267 x))
end w581521.w209888
