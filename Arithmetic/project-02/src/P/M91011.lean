module
public import P.M71087

@[expose] public section

namespace w351061

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w586998 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (w856042 (∏ j, a j).natAbs : ℝ) ^ (1 + ε)

def w356657 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  w501751 : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  w107538 : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def w667821 (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

def w317210 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.w667821 b)) (y : P.K) : Prop :=
  ∃ s : P.w667821 b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.w667821 b

def w000290 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.w667821 b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.w317210 b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.w317210 b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

noncomputable def w965591 (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.w107538 j (u i) / u i).det

def w248041 (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.w317210 b q (c a)) ∧ (∀ a e i, P.w000290 b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.w965591 (u a e)

noncomputable def w372658 {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

structure w743066 {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  w548865 : ∀ i, P.x i ∈ A
  w339672 : ∀ i, f i ∈ A

def w983143 (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.w743066 f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.w339672 i⟩) / d ≤ m * P.w372658 (fun i => φ ⟨P.x i, U.w548865 i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.w548865 i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair

def w477406 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.w743066 f) (C : ℝ), P.w983143 m k U d ε fun L => C * (1 + L)

def w620450 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ ε > 0, ∃ U : P.w743066 f, ∀ d, ∃ C : ℝ, P.w983143 m k U d ε fun L => C * (1 + L)

def w818979 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.w743066 f) (C : ℝ), P.w983143 m k U d ε fun L => m * (L / d) + C

def w610495 : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.w248041 m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.w743066 f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.w372658 fun i => φ ⟨P.x i, U.w548865 i⟩

end w351061
