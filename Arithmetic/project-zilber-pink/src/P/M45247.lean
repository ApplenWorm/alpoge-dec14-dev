import P.M10022

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open MvPolynomial

def w153745 {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (X : ℕ) : Prop :=
  p.Monic ∧ p.natDegree ≤ X ∧ ∀ k, w418758 (p.coeff k) X (2 ^ X)

def w047994 : Prop := ∀ (σ : Type) [Fintype σ] (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), w418758 f D B →
  f.totalDegree ≤ D ∧ ∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B
def w260135 : Prop := ∀ (σ : Type) [Fintype σ] (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), f.totalDegree ≤ D →
  (∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B) → w418758 f D (((D : ℝ) + 1) ^ Fintype.card σ * B)
def w645496 : Prop := ∀ (σ : Type) (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) (i : σ),
  (w418758 f D B → w418758 (pderiv i f) D (2 ^ D * B)) ∧ (∀ m : ℕ, w418758 (X i ^ m * f) D B → w418758 f D B) ∧
  (f ≠ 0 → ∃ (a : ℕ) (J : MvPolynomial σ ℤ), f = X i ^ a * J ∧ ¬ X i ∣ J)
def w046919 : Prop := ∀ (ρ μ : Type) [Fintype μ] (A : ρ → μ → ℤ) (B : ℕ), 1 ≤ B → (∀ i k, |A i k| ≤ B) →
  (∃ x : μ → ℚ, x ≠ 0 ∧ ∀ i, ∑ k, (A i k : ℚ) * x k = 0) →
  ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ i, ∑ k, A i k * x k = 0) ∧ ∀ k, |x k| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ)
def w929370 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] (y : σ → L), AlgebraicIndependent ℚ y →
  AlgebraicIndependent ℚ (fun i => (y i)⁻¹) ∧ ∀ (G : MvPolynomial σ ℚ) (D : ℕ), (∀ i, G.degreeOf i ≤ D) ↔
    ∃ G' : MvPolynomial σ ℚ, aeval y G * (∏ i, (y i)⁻¹) ^ D = aeval (fun i => (y i)⁻¹) G'
def w113473 : Prop := ∀ (σ : Type) [Fintype σ] (P : MvPolynomial σ ℤ), P ≠ 0 → ∃ (c : σ → ℕ) (N : ℤ), N ≠ 0 ∧
  (∀ i, 1 ≤ c i ∧ c i ≤ P.totalDegree + 1) ∧
  let Q : Polynomial (MvPolynomial σ ℤ) :=
    aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) P
  Q.natDegree = P.totalDegree ∧ Q.coeff P.totalDegree = C N ∧
  ∀ (D : ℕ) (B : ℝ), w418758 P D B → ∀ k, w418758 (Q.coeff k) D (((D : ℝ) + 2) ^ D * B)

def w745613 : Prop := ∀ (A B F : Type) [CommRing A] [CommRing B] [Field F] [IsAlgClosed F] (j : A →+* B) (φ : A →+* F),
  j.IsIntegral → RingHom.ker j ≤ RingHom.ker φ → ∃ ψ : B →+* F, ψ.comp j = φ
def v019152 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F],
  (∀ t : σ → F, ∃ φ : w377109 T →+* F, ∀ i, val φ (T i) = t i) ∧
  ∀ (φ : w377109 T →+* F) (p : Polynomial L) (x : F), p.Monic → (∀ k, p.coeff k ∈ w377109 T) →
    ∑ k ∈ Finset.range (p.natDegree + 1), val φ (p.coeff k) * x ^ k = 0 →
    ∃ a ∈ w377109 T, p.eval a = 0 ∧ val φ a = x
def w478572 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ a ∈ w455416 T, ∃ p : Polynomial (MvPolynomial σ ℤ), p.Monic ∧ p.natDegree = v957260 T a ∧
    p.map (w059768 T) = (minpoly (v436134 T) a).map (algebraMap (v436134 T) L) ∧
    ∀ (D : ℕ) (B : ℝ), 1 ≤ B → w357067 T a D B → ∀ k, w418758 (p.coeff k) ((v957260 T a - k) * D) ((2 * B) ^ v957260 T a)
def w836303 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (a : L) (D : ℕ) (B : ℝ), 1 ≤ B →
  (a ∈ v436134 T → w357067 T a D B → ∃ f : MvPolynomial σ ℤ, aeval T f = a ∧ w418758 f D B) ∧
  (∀ p : Polynomial L, p.Monic → p.eval a = 0 → (∀ k < p.natDegree, w357067 T (p.coeff k) ((p.natDegree - k) * D) B) →
    w357067 T a D (p.natDegree * B)) ∧
  ∀ (i : σ) (m : ℕ), a ∈ w455416 T → w357067 T (T i ^ m * a) D B → w357067 T a D (v957260 T a * (2 * B) ^ v957260 T a)
def w009958 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (a : L) (D : ℕ) (B : ℝ), 1 ≤ B →
  (w357067 T a D B → ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (T i) ≤ γ) →
    O.valuation a ≤ γ ^ D) ∧
  ∀ (F k : Type) [Field F] [Field k] (φ : w377109 T →+* F) (e : k →+* F) (t : σ → k) (x : k),
    (∀ i, e (t i) = val φ (T i)) → e x = val φ a →
    (∀ ν : AbsoluteValue k ℝ, IsNonarchimedean ν →
      (a ∈ w455416 T → (∀ i, ν (t i) ≤ 1) → ν x ≤ 1) ∧
      (w357067 T a D B → ∀ ρ : ℝ, 1 ≤ ρ → (∀ i, ν (t i) ≤ ρ) → ν x ≤ ρ ^ D)) ∧
    (w357067 T a D B → ∀ (ψ : k →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖ψ (t i)‖ ≤ ρ) → ‖ψ x‖ ≤ B * ρ ^ D)
def w907405 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (F : Type) [Field F] (ev : w377109 T →+* F) (a : L) (D Y n Z : ℕ), Indep (fun j => val ev (T j)) Z →
    w357067 T a D (2 ^ Y) → v957260 T a ≤ n → n * D ≤ Z → n * (Y + 1) ≤ Z → val ev a = 0 → a = 0
def w053640 : Prop := ∀ (K L κ : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [Fintype κ] (x : κ → L), ∃ c : κ → ℕ,
  (∀ i, c i ≤ Module.finrank K (IntermediateField.adjoin K (Set.range x)) ^ 2) ∧
  IntermediateField.adjoin K {∑ i, (c i : L) * x i} = IntermediateField.adjoin K (Set.range x)
def w771909 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (u : L) (D : ℕ) (B : ℝ), 1 ≤ B → w357067 T u D B → w357067 T (w301269 T u) (v957260 T u * D) ((2 * B) ^ v957260 T u) ∧
  ∃ Δ : MvPolynomial σ ℤ, Δ ≠ 0 ∧ w418758 Δ (v957260 T u ^ 2 * D) ((2 * B) ^ v957260 T u ^ 2) ∧
    (∃ b, w357067 T b (v957260 T u ^ 2 * D) ((2 * B) ^ v957260 T u ^ 2) ∧ w301269 T u * b = aeval T Δ) ∧
    ∀ p : Polynomial (MvPolynomial σ ℤ), p.map (w059768 T) = (minpoly (v436134 T) u).map (algebraMap (v436134 T) L) →
      ∃ a b : Polynomial (MvPolynomial σ ℤ), a * p + b * Polynomial.derivative p = Polynomial.C Δ
def w779861 : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ κ R F : Type) [Fintype σ] [Fintype κ] [CommRing R] [IsDomain R] [Field F]
  [CharZero F] [IsAlgClosed F] (T : σ → R) (x : κ → R) (p : κ → Polynomial (MvPolynomial σ ℤ)) (ev : R →+* F)
  (f : MvPolynomial (σ ⊕ κ) ℤ) (X Z : ℕ), Fintype.card κ ≤ m → 2 ≤ X → X ^ c ≤ Z → Indep (fun i => ev (T i)) Z →
  AlgebraicIndependent ℤ T → (∀ j, w153745 (p j) X ∧
    (p j).eval₂ (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom (x j) = 0) → w418758 f X (2 ^ X) →
  ev (aeval (Sum.elim T x) f) = 0 → aeval (Sum.elim T x) f = 0

def w725296 : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : w377109 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ v827334 S X (X ^ C) T ξ ev N
def w197067 : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : w377109 T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ v827334 S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, w418758 Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def w435746 : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (κ F : Type) [Fintype κ] [Field F] [CharZero F] [IsAlgClosed F] (S : κ → F)
  (i₀ : κ) (P : ℕ), Fintype.card κ ≤ m → S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial κ ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n Y N a : ℕ) (G : Fin (n + 1) → MvPolynomial κ ℤ) (Q : MvPolynomial κ ℤ)
    (p : κ → Polynomial (MvPolynomial (Fin (n + 1)) ℤ)) (J : MvPolynomial (Fin (n + 1)) ℤ),
    n < m ∧ P ≤ Y ∧ Y ≤ P ^ C' ∧ 0 < N ∧ N ≤ 2 ^ Y ∧ (∀ j, w418758 (G j) Y (2 ^ Y)) ∧ w418758 Q Y (2 ^ Y) ∧
    Indep (fun j => aeval S (G j)) (Y ^ C) ∧ aeval S (G 0) = S i₀ * aeval S Q ∧
    ¬ X 0 ∣ J ∧ w418758 J Y (2 ^ Y) ∧ a ≤ Y ∧
    ∀ j, w153745 (p j) Y ∧ (p j).eval₂ (w059768 fun i => aeval S (G i)) (N * S j) = 0 ∧
      ∃ A B : Polynomial (MvPolynomial (Fin (n + 1)) ℤ),
        A * p j + B * Polynomial.derivative (p j) = Polynomial.C (X 0 ^ a * J)

def w192061 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ w : σ → L, ∃ δ : Derivation ℤ L L, ∀ i, δ (T i) = w i
def w431109 : Prop := ∃ c : ℕ, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → w357067 T u X (2 ^ X) → v957260 T u ≤ X →
    w418758 q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    w357067 T (w301269 T u ^ (2 * Λ.card) * w026565 δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)

def w565843 : Prop := ∀ (R L : Type) [CommRing R] [Field L] (j : R →+* L) (π : R), Function.Injective j → Prime π →
  ∃ O : ValuationSubring L, Over j π O
def w092639 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (w216463 : IntermediateField (v436134 T) L) (B : Finset (w216463 →ₐ[v436134 T] L)),
    w216463 = IntermediateField.adjoin (v436134 T) (Set.range x) → Module.finrank (v436134 T) w216463 = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, w357067 T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    v405171 T w216463 (T 0 * aeval T J) → Over (w059768 T) (X 0) O → v795985 O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : w216463, ψ ≠ 0 ∧ w357067 T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M
def w848034 : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O : ValuationSubring L) (w216463 : IntermediateField (v436134 T) L) [FiniteDimensional (v436134 T) w216463] (𝔪 : Ideal (w455416 T))
    (f : w216463) (k : ℕ), 𝔪.IsPrime → Over (w059768 T) (X 0) O → T 0 ^ k * f ∈ w455416 T →
    (∀ ι : w216463 →ₐ[v436134 T] L, (∀ (b : w216463) (h : (b : L) ∈ w455416 T), O.valuation (ι b) < 1 → ⟨b, h⟩ ∈ 𝔪) → ι f ∈ O) →
    ∃ (α : w216463) (h : (α : L) ∈ w455416 T), ⟨α, h⟩ ∉ 𝔪 ∧ (α : L) * f ∈ w455416 T
def w437480 : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O O' : ValuationSubring L) (w216463 : IntermediateField (v436134 T) L) [FiniteDimensional (v436134 T) w216463],
    Over (w059768 T) (X 0) O → Over (w059768 T) (X 0) O' → ∃ ι : w216463 →ₐ[v436134 T] L, ∀ a : w216463, (a : L) ∈ O' ↔ ι a ∈ O
def w453838 : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O : ValuationSubring L) (a : L), Over (w059768 T) (X 0) O → a ≠ 0 →
    ∃ (e : ℕ) (k : ℤ), 1 ≤ e ∧ e ≤ v957260 T a ∧ O.valuation a ^ e = O.valuation (T 0) ^ k

end w810138.w250134
