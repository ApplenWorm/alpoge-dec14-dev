import P.M75164

set_option autoImplicit false
noncomputable section
namespace w581521.H
open Matrix Complex MvPolynomial w581521.w063846 NumberField
abbrev w870640 := IntermediateField ℚ ℂ
variable (D : w063846) {κ : Type} [Fintype κ]

def w987572 (θ : w295602 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) (y : w295602 D.n ℝ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖
def v481252 (α : w427199 D.n ℚ) (y : w295602 D.n ℝ) : w295602 D.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def w802580 (q : ℕ) (α : w427199 D.n ℚ) : Prop := D.v463352 D α ∧ ∀ i j, (α i j).den ∣ q

def w930260 (S : w911996) : Prop := ∀ D : w063846, ∃ (k : ℕ) (B₀ : w196953 D.L D.y₀), 0 < k ∧ w012146 D.L D.y₀ D.y₀ B₀ ∧ ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X,
  ∀ g : w427199 (w293545 D.L D.y₀) ℂ, γ.1.map (Int.cast : ℤ → ℂ) * (D.e2 (D.co D.y₀ y) * of B₀) =
    D.e2 (D.co D.y₀ (v089970 γ y)) * of B₀ * g → (S.C D).θ 3 (v089970 γ y) = g.det ^ k • (S.C D).θ 3 y
def w355539 : Prop := ∀ (D : w063846) (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ m : ℕ,
  ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ y ∈ D.X, ∃ α, w802580 D q α ∧ c * w987572 D θ 𝒯 y ≤ w987572 D θ 𝒯 (v481252 D α y) ^ m
def w216846 : Prop := w911354 fun D _ _ _ θ => ∀ W, w810138.F.w989219 D.X (w810138.F.w357546 θ) W → ∃ U y, ∃ B ⊆ W, y ∈ B ∧ D.v970510 U y ∧
  B ⊆ D.v460018 U y ∧ (∀ f ∈ w810138.F.w357546 θ, (∀ x ∈ B, f x = 0) → ∀ x ∈ W, f x = 0) ∧ ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.v460018 U y, eval (D.co D.y₀ x) P = 0

def w888092 : Prop := ∀ f : Polynomial ℤ, f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom ℚ)).Separable → ∃ c : ℕ,
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l : ℕ) (a : ℤ), l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧
    |a| ≤ Z ^ c ∧ f.eval a ≠ 0 ∧ (l : ℤ) ∣ f.eval a
def w762566 : Prop := ∀ (σ A : Type) [Fintype σ] [DecidableEq σ] [CommRing A] (T : σ → A) (d : σ → Derivation ℤ A A) (𝔞 : Ideal A)
  (P : MvPolynomial σ ℤ) (ν : σ →₀ ℕ), (∀ i j, d i (T j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ 𝔞, d i a ∈ 𝔞) →
  aeval T P ∈ 𝔞 → ν.degree = P.totalDegree → (((∏ i, (ν i).factorial : ℕ) * P.coeff ν : ℤ) : A) ∈ 𝔞
def w102268 : Prop := ∀ (h : ℕ → ℝ) (H a b C : ℝ) (i J : ℕ), 0 < J → 0 ≤ C → -a ≤ h 0 → h (J * i) ≤ b →
  (∀ j < J, H ≤ C * (h ((j + 1) * i) - h (j * i))) → H ≤ C * (a + b) / J

variable {D} (C : D.v410370)
def w481345 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (w427199 D.n ℚ)),
  l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ (∀ α ∈ 𝒜, w802580 D q α ∧ ∀ γ ∈ D.w499190 3, α * γ.1.map Int.cast ∈ 𝒜) ∧
  (∀ γ ∈ D.w499190 3, (∀ α ∈ 𝒜, ∃ δ ∈ D.w499190 3, α * γ.1.map Int.cast = δ.1.map Int.cast * α) → w217210 l γ.1 1) ∧
  ∀ y ∈ D.X, ∀ i, ∃ (w : Fin ((S.C D).r 3) → ℕ) (e : ℕ) (P : Fin (e + 1) → MvPolynomial (Fin ((S.C D).r 3)) ℤ),
    (∀ j, w j ≤ Z ^ c) ∧ e ≤ Z ^ c ∧ (∀ j, (P j).IsHomogeneous (Z ^ c) ∧ ∀ ν, |(P j).coeff ν| ≤ 2 ^ Z ^ c) ∧
    aeval ((S.C D).θ 3 y) (P (Fin.last e)) ≠ 0 ∧ ∀ α ∈ 𝒜, ∀ x ∈ D.X, ∑ j : Fin (e + 1), aeval ((S.C D).θ 3 x) (P j) *
      (S.C D).θ 3 (v481252 D α x) i ^ (j : ℕ) * (∑ a, w a * (S.C D).θ 3 (v481252 D α x) a) ^ (e - j) = 0
def w839332 (y : w295602 D.n ℝ) (O : ValuationSubring ℂ) : Prop := ∃ c₀, (∀ i, C.θ 3 y i / C.θ 3 y c₀ ∈ O) ∧ C.θ 3 y c₀ ≠ 0 ∧
  ∀ T ∈ C.𝒯 3, O.valuation (∏ i ∈ T, C.θ 3 y i / C.θ 3 y c₀) < 1
def w022940 (k : w870640) [NumberField k] (y : w295602 D.n ℝ) (R : ℝ) : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
  ((p : ℤ) ∣ discr k ∨ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ w839332 C y O)) → ∑ p ∈ s, Real.log p ≤ R
def v893965 (k : w870640) (y : w295602 D.n ℝ) : Prop := C.w231743 k y ∧ ∀ k', C.w231743 k' y → k ≤ k'
def w621237 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y (k : w870640) [NumberField k] (R : ℝ), (S.C D).w231743 k y → w022940 (S.C D) k y R →
  (S.C D).v489348 k y ((Module.finrank ℚ k + 2) ^ c * (R + 1))
def w460792 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y (k : w870640) [NumberField k] (N : ℕ) (η A : ℝ), v893965 (S.C D) k y → D.w632472 y N →
  (S.C D).v489348 k y η → Module.finrank ℚ k + Real.log (3 * N) + 2 ≤ A → w022940 (S.C D) k y (η / A + A ^ c) ∨
    ∃ (U : w508236 D.n) (X : ℕ), U ≠ ⊥ ∧ D.v970510 U y ∧ U ≤ D.v804134 y ∧ D.v699124 U X ∧ (X : ℝ) ≤ A ^ c
def w582107 : Prop := w883958 → w149537 → w288750 → w365847 → w216846 → w888092 → ∀ S, w930260 S → w481345 S
def w395385 : Prop := w883958 → w149537 → w288750 → w655437 → w365847 → w216846 → w355539 → w762566 → w102268 → ∀ S, w930260 S → w621237 S
def w807701 : Prop := w883958 → w149537 → w112019 → w288750 → v286093 → w216846 → w365847 → w573373 → w762566 → ∀ S, w481345 S → v116446 S → w460792 S
def w196864 : Prop := ∀ S, w621237 S → w460792 S → w527224 S
end w581521.H
