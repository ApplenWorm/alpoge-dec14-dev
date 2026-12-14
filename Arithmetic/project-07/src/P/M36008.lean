module
public import P.M70680
public import P.M78596

@[expose] public section

noncomputable section
namespace w387988.w295499
open NumberField Module Real w351061 IntermediateField w439130.V.w618655
open w387988.w897473 w387988.w113691 w387988.w233111

def w911438 (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def w457166 (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def w602133 : Prop := ∀ G G' : ℕ → ℕ, v383889 1 G G' → w607234 G → w101778 G →
  w174758 G → w911438 (G' 0) ∧ w457166 (G' 0)

def w142955 : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
  ht z ≤ ht (v629579 a b c z) + 10 * (1 + ht a + ht b + ht c)

def w249015 : Prop := ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 100 * a * (1 + ht z + J)

def w891021 (G : ℕ → ℕ) : Prop := ∀ (k M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K)
  (T : Set K), M ≤ k → finrank ℚ K ≤ k → w757361 e → w757361 e' → G k < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
    w481695 e e' x ≤ (ht x + w616154 e + w616154 e' + log |(discr K : ℝ)|) / (k + 1) + G k

def w391739 (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → w661919 σ S → w895957 σ S B → G B < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
      (∀ i, P.degreeOf i ≤ G B) ∧ {z ∈ v629579 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ G B

def w178355 : Prop := ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    w887255 G t y → w027929 G n → w027929 φ n → w030724 k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) →
        w236986 k E ≤ (n + 2) ^ 9

def w390786 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (P : Polynomial (Polynomial F))
  (T : Set (F × F)), Irreducible P → 2 ≤ P.natDegree → w027929 P n → (∀ p ∈ T, P.evalEval p.1 p.2 = 0) →
    (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ G (n + finrank ℚ F)

def w357445 (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → w661919 σ S → w895957 σ S B → S.encard ≤ G B

def w426177 : Prop := ∀ B : ℕ,
  (∀ f : Polynomial ℚ, f.natDegree = 6 → Squarefree f → (w622199 2 f).encard ≤ B) →
    ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), w377823 S → T ⊆ S → (B + 3 : ℕ) < T.encard →
      (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
        ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def w784505 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w607234 G → w891021 G'
def w955678 : Prop := w348369 → w142955 → w249015 → w486105 → w020434 →
  ∀ G G' : ℕ → ℕ, Lift G G' → w171614 G → w891021 G → w391739 G'
def w451284 : Prop := w187995 → w178355
def w272003 : Prop := w169889 → w060531 → w178355 → ∀ G G' : ℕ → ℕ, Lift G G' →
  w101778 G → w390786 G'
def w799614 : Prop := w348369 → ∀ G G' : ℕ → ℕ, Lift G G' → w391739 G → w390786 G →
  w357445 G'
def w969898 : Prop := w545559 → w964185 → w500844 → w426177 →
  ∀ G G' : ℕ → ℕ, Lift G G' → w174758 G → w357445 G → w911438 (G' 0)
def w370677 : Prop := ∀ N, 8 ≤ N → w911438 N → w457166 N

end w387988.w295499
