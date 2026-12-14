import P.M35656
import P.M83427
import P.M58596

set_option autoImplicit false
noncomputable section
namespace w581521.w260135
open Matrix Complex
open Lie (w059037)
open E (w870640 v419327 w767836)

structure v921748 (l : ℕ) [Fact l.Prime] where
  j : ℚ_[l] →+* ℂ
  O : ValuationSubring ℂ
  int : ∀ a, j a ∈ O ↔ ‖a‖ ≤ 1
  alg : ∀ z : ℂ, IsAlgebraic j.fieldRange z
def w977758 {l : ℕ} [Fact l.Prime] {ι : Type} (u : ℕ → Matrix ι ι ℤ) (g : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ k a b, ‖g a b - u (l ^ k) a b‖ ≤ ((l : ℝ) ^ k)⁻¹
def w581013 (r : ℕ) (a : ℂ) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → (∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1) → σ a = a
section
variable {D : w063846} (C : D.v410370) (k : w870640) (y : w295602 D.n ℝ) {l : ℕ} [Fact l.Prime] (P : v921748 l)
def w476996 : w508236 D.n := D.v804134 y ⊓ D.w481399 (D.v804134 y)
def v750528 : w943200 D.n ℂ := Submodule.span ℂ {z | ∃ u g x, v419327 C k y u ∧ w977758 u g ∧ w435135 g (ad D.L ℚ_[l] x) ∧ z = P.j ∘ x}
def w833695 : w943200 D.n ℂ := v015092 (D.w107538 (D.v804134 y)) ⊓ (v750528 C k y P ⊔ v015092 (w476996 y))
variable (U : w508236 D.n)
def w060384 {m : ℕ} (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ) : Prop := ∀ x ∈ v015092 U, (∀ x' ∈ v015092 U, σ (w059037 D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.v132842 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
def w070497 (𝔢 : w508236 D.n) : Prop := w767836 D 𝔢 y ∧ D.v970510 U y ∧ 𝔢 ⊔ U = D.w107538 (D.v804134 y) ∧ 𝔢 ≤ D.w481399 U ∧
  ∃ (m : ℕ) (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ), w060384 y U σ ∧ Set.InjOn σ (v015092 U)
variable {g : ℕ} (ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ)
def ext (R : Type) [Field R] [CharZero R] (x : w295602 D.n R) : w810138.v460876 g R := ∑ i, x i • (ρ (Pi.single i 1)).map Rat.cast
structure w265173 (τ : w810138.w300491 g) (i : w810138.v460876 g ℚ) : Prop where
  re : Real D U ρ y τ
  im : i * i = -1 ∧ w810138.w238469 i ∧ ∀ x ∈ U, i * ρ x = ρ x * i
  un : ∀ m (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ), w060384 y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • i.map Rat.cast) *
    FreeAlgebra.lift ℂ (fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (v337716 (w729349 x))) p = 0
  w040329 : ∀ a ∈ w398963 U, y - a ∈ w398963 (D.w481399 U) → w810138.w040329 τ ∈ Algebra.adjoin ℝ {ext ρ ℝ a, w810138.toR i}
def w082618 (r : ℕ) : Prop := 0 < r ∧ ∀ A ∈ Algebra.adjoin ℚ (ρ '' U), (∀ x ∈ U, A * ρ x = ρ x * A) →
  ∀ a ∈ spectrum ℂ (A.map (Rat.cast : ℚ → ℂ)), w581013 r a
def v942538 (u : ℕ → w427199 D.n ℤ) (v : ℕ → w810138.v460876 g ℤ) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : w810138.v460876 g ℤ),
  w684624 a ∈ U → w684624 b ∈ U → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → w810138.v886128 A = (d : ℚ) • ρ (w684624 a) →
    w810138.v886128 B = (d : ℚ) • ρ (w684624 b) → w810138.w217070 N (v N * A) (B * v N)
end
variable (S : w911996)
def w225957 (Q : ∀ (D : w063846) (_ : w295602 D.n ℝ) (_ : w870640) (l : ℕ) [Fact l.Prime], v921748 l → Prop) : Prop :=
  ∀ (D : w063846) y k (l : ℕ) [Fact l.Prime] (P : v921748 l), (S.C D).w231743 k y → Q D y k l P
def w300491 (Q : ∀ D : w063846, w295602 D.n ℝ → w870640 → ℝ → Prop) : Prop := ∀ D U₀, Top.w488272 D U₀ → ∃ c : ℕ, ∀ y ∈ w398963 U₀, ∀ k η,
  (S.C D).w231743 k y → (S.C D).v489348 k y η → Q D y k ((Module.finrank ℚ k + η + 2) ^ c)
def w840135 {D : w063846} (y : w295602 D.n ℝ) (V : w943200 D.n ℂ) : Prop := V ≤ v015092 (D.v804134 y) ∧ ∀ (s : ℕ) (m : Fin s → ℤ) (w : Fin s → w295602 D.n ℂ)
  (ω : Fin s → w295602 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, w i ≠ 0 ∧ ∀ z ∈ v015092 (w476996 y), w059037 D.L ℂ z (w i) = ω i z • w i) →
    (∀ z ∈ v015092 (w476996 y) ⊓ (V ⊔ v015092 (D.w107538 (D.v804134 y))), ∑ i, m i * ω i z = 0) → ∀ z ∈ v015092 (w476996 y), ∑ i, m i * ω i z = 0

def w065527 : Prop := w225957 S fun D y k _ _ P => Top.w976102 D → D.w296332 y → w840135 y (v750528 (S.C D) k y P)

def w435401 : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (v921748 l) ∧ ∀ (P : v921748 l) (τ : ℂ ≃+* ℂ), ∃ v : w692049.w793557 l,
  ∀ a, v.ν (τ (P.j a)) = ‖a‖
def w240711 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y ∈ D.X, (∃ 𝔢 U, w070497 y U 𝔢) ∧ D.v804134 y = w476996 y ⊔ D.w107538 (D.v804134 y) ∧
  v015092 (w476996 y) ≤ Submodule.span ℂ {z ∈ v015092 (w476996 y) | w873665 c (ad D.L ℂ z)} ∧ ∀ 𝔢 U, w070497 y U 𝔢 → w322339 D.L (v015092 𝔢) ∧ w322339 D.L (v015092 U) ∧
    ∀ N N' N'', D.v699124 (w476996 y) N → D.v699124 𝔢 N' → D.v699124 U N'' → D.w632472 y (N * N' * N'')
def w310641 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y U 𝔢, w070497 (D := D) y U 𝔢 → ∃ g ≤ c, ∃ ρ, ∃ (τ : w810138.w300491 g), ∃ i r, w265173 y U ρ τ i ∧ w082618 U ρ r
def Over {g : ℕ} (k : w870640) (τ : w810138.w300491 g) : Prop := FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) →
  ∃ v, w810138.w180751 σ τ τ v
def w350496 : Prop := ∀ g, ∃ c : ℕ, ∀ (k : w870640) (τ : w810138.w300491 g) (𝔩 : w810138.Lie g), Over k τ → w810138.v970510 𝔩 τ → 𝔩 ≤ w810138.v804134 τ →
  ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ w810138.v699124 (𝔩 : Set (w810138.v460876 g ℚ)) b ∧ ∀ A, w810138.v886128 A ∈ 𝔩 → ∀ N, 0 < N →
    ∃ B ∈ AddSubgroup.closure {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ w810138.w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1 ∧ w = v N},
      w810138.w217070 N (b • A) B
def w309577 : Prop := ∀ (D : w063846) g, ∃ c : ℕ, ∀ y k U N ρ (τ : w810138.w300491 g) i r, (S.C D).w231743 k y → w265173 y U ρ τ i → w082618 U ρ r → D.v699124 U N →
  ∃ g' ≤ c, ∃ ρ', ∃ (τ' : w810138.w300491 g'), ∃ i', ∃ k' : w870640, w265173 y U ρ' τ' i' ∧ k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * c ^ N.primeFactors.card * (r + 2) ^ c ∧
    (∀ a, w684624 a ∈ U → ∃ A, w810138.v886128 A = (c.factorial : ℚ) • ρ' (w684624 a)) ∧ ∀ σ u, (∀ a ∈ k', σ a = a) →
      (S.C D).w180751 σ y y u → ∃ v, w810138.w180751 σ τ' τ' v ∧ w810138.w217070 3 (v 3) 1 ∧ v942538 U ρ' u v
def w086137 : Prop := w225957 S fun D y k _ _ P => w840135 y (v750528 (S.C D) k y P) ∧ Lie.Sub D.L (v750528 (S.C D) k y P) ∧
  ∀ k', k ≤ k' → FiniteDimensional ℚ k' → v750528 (S.C D) k' y P = v750528 (S.C D) k y P
def w802107 : Prop := w225957 S fun D y k _ _ P => ∀ U 𝔢, w070497 y U 𝔢 → let 𝔰 := w833695 (S.C D) k y P
  w322339 D.L 𝔰 ∧ 𝔰 ≤ v750528 (S.C D) k y P ∧ (∀ a, w697109 D.L a (v015092 (w476996 y) ⊔ v015092 𝔢 ⊔ 𝔰) → w697109 D.L a (v015092 U)) ∧
    ∀ m (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ), w060384 y U σ → ∀ x ∈ v015092 U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(v015092 U ⊓ (𝔰 ⊔ v015092 𝔢)))
def w804198 : Prop := w300491 S fun D y k X => ∀ p₀, ∃ (p b : ℕ) (s : Set ℂ), p.Prime ∧ p ≠ p₀ ∧ 0 < b ∧ (p * b : ℝ) ≤ X ∧
  (∀ a ∈ s, IsAlgebraic ℚ a ∧ w581013 b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : v921748 l), l ≠ p → ∃ e,
    v261831 D.L P.O b (v015092 (w476996 y)) (w833695 (S.C D) k y P) e ∧ ∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)
def w663842 : Prop := w300491 S fun _ y _ X => ∀ U 𝔢 g ρ (τ : w810138.w300491 g), w070497 y U 𝔢 → Real _ U ρ y τ → ∃ r : ℕ, w082618 U ρ r ∧ (r : ℝ) ≤ X
def w258227 : Prop := w300491 S fun D y _ X => ∃ N, D.v699124 (w476996 y) N ∧ (N : ℝ) ≤ X
def w867876 : Prop := w300491 S fun D y _ X => ∀ U 𝔢, w070497 y U 𝔢 → ∃ N, D.v699124 U N ∧ (N : ℝ) ≤ X

def w880438 : Prop := w006683 → w834153 → w183055 → w234091.w706953 → w309577 S
def w023149 : Prop := w938007 → w573373 → w365847 → w700457 → w234091.w706953 → Top.w009005 → w065527 S → w086137 S
def w240160 : Prop := w006683 → w588692 → w693383 → w938007 → w435401 → w240711 → w310641 → w350496 → w183055 → w234091.w833556 → w306800.w917669 S → E.w771037 S → w309577 S →
  w086137 S → w802107 S
def w880199 : Prop := w938007 → E.w722121 → E.w488489 → w306800.w659548 → E.w248785 S → E.w415104 S → E.w101002 S → E.w258227 S → w240711 → w086137 S → w802107 S → w804198 S
def w232696 : Prop := w006683 → w435401 → w802107 S → w804198 S → w663842 S
def w190504 : Prop := w435401 → w240711 → w804198 S → w258227 S
def w917507 : Prop := w435401 → w240711 → w310641 → w350496 → w025473 → w234091.w706953 → E.w621591 S → w309577 S → w802107 S → w804198 S → w663842 S → w867876 S
def w860021 : Prop := w240711 → E.w621591 S → w258227 S → w867876 S → Top.w415423 S

end w581521.w260135
