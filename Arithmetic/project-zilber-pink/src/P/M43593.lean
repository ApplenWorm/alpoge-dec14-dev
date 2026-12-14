import P.M58780
import P.M21339

set_option autoImplicit false
noncomputable section
namespace w581521.Top
open Matrix Complex MvPolynomial

abbrev w559729 := IntermediateField ℚ ℂ
structure v930451 (D : w063846) (E : w559729) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → w508236 D.n
  P : ∀ j, Lie.w290982 D.L D.y₀ E (A j) (U j)
  cm : Lie.w296332 E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.w481399 (U j)
  w698839 : ∀ j, (P j).v359527 ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def v930451.v783589 {D : w063846} {E : w559729} (p : v930451 D E) : Prop :=
  ∀ j σ μ, Lie.w464435 (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def w976102 (D : w063846) : Prop := ∃ E, ∃ p : v930451 D E, p.v783589
def w565168 (r n : ℕ) (E : w559729) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def w042895 (D : w063846) (U₀ : w508236 D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : w427199 D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def w488272 (D : w063846) (U₀ : w508236 D.n) : Prop := w042895 D U₀ ∧ ∃ E, ∃ p : v930451 D E, p.v783589 ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ w565168 r (Module.finrank ℚ U₀) E
structure w925012 (D D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : w295602 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  w481399 : ad D'.L ℝ z * w343542 α = 0 ∧ D'.w107538 (D'.v804134 z) = ⊥
  mem : ∀ y ∈ D.X, w343542 α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 x = 0
def w462683 (S : w911996) (D : w063846) (O : Set (w295602 D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).w231743 k y → (S.C D).v489348 k y η →
  ∃ N, D.w632472 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def w415423 (S : w911996) : Prop := ∀ D U₀, w488272 D U₀ → w462683 S D (w398963 U₀)

def w836032 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : w148367 n)
  (e : 𝔤 ≃ₗ[ℚ] w295602 n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def w024916 : Prop := ∀ D : w063846, ∃ (m : ℕ) (F : Fin m → w063846) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.v114827 (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 x = 0
def w950166 : Prop := ∀ (D : w063846) E r A (P : Lie.w290982 D.L D.y₀ E (r := r) A ⊤), Lie.w296332 E → P.v359527 → D.y₀ ≠ 0 →
  Lie.Ab A (Set.range P.μ) → ∃ D' α z, w925012 D D' α z ∧ Nonempty (v930451 D' E)
def w710439 : Prop := ∀ (s : Finset w559729) (n : ℕ), (∀ E ∈ s, Lie.w296332 E) → ∃ (r : ℕ) (E : w559729), r.Prime ∧ 3 < r ∧ Lie.w296332 E ∧ w565168 r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def w956105 : Prop := ∀ (m : ℕ) (F : Fin m → w063846), ∃ (D : w063846) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, w295602 (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, w295602 (F j).n ℝ, ∑ j, w343542 (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.w296332 E → (∀ j, ∃ p : v930451 (F j) E, p.v783589) → ∃ p : v930451 D E, p.v783589
def w335341 : Prop := ∀ (D : w063846) E', Nonempty (v930451 D E') → ∃ n : ℕ, ∀ E, Lie.w296332 E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, w925012 D D' α 0 ∧ w042895 D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : v930451 D' E, p.v783589
def w009005 : Prop := ∀ D : w063846, ∃ D' α z U₀, w925012 D D' α z ∧ w488272 D' U₀ ∧ ∀ y ∈ D.X, w343542 α *ᵥ y + z ∈ w398963 U₀
def w410345 : Prop := Lie.w725101 → Lie.w264051 → Lie.w763747 → Lie.w745613 → Lie.w832049 → w024916 → w950166 → w710439 → w956105 → w335341 → w009005

def w811979 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : w559729) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : w559729) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def w705812 : Prop := ∀ (D D' : w063846) (C : D.v410370) (C' : D'.v410370) α z, w925012 D D' α z → ∃ c : ℕ, ∀ y k η, C.w231743 k y → C.v489348 k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.w231743 k' (w343542 α *ᵥ y + z) ∧
    C'.v489348 k' (w343542 α *ᵥ y + z) (c * (η + 1))
def w906669 : Prop := ∀ (D D' : w063846) α z, w925012 D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.w632472 (w343542 α *ᵥ y + z) N' →
  ∃ N, D.w632472 y N ∧ N ≤ (N' + 2) ^ c
def w801354 : Prop := w009005 → w705812 → w906669 → ∀ S, w415423 S → v116446 S

end w581521.Top
