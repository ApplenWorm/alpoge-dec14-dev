import P.M49248
import P.M19262
import P.M48933

noncomputable section

namespace w439130.w034418

open w902588 w647378 IntermediateField
open scoped NNReal

def v943885 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (X : Frame Ω F),
  10 ^ 20 ≤ w236986 Ω F → w546972 X → ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e →
  Submodule.span Ω (Set.range e) = X.R 2 0 → ∃ (P N : Finset Ω) (c : Ω) (w : ℕ) (ε : ℝ), c ≠ 0 ∧ 0 < ε ∧
    (∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω), v696127 L t → ∀ (b : w267866 L t) (p : ℝ), w324035 L X b.1 p →
      w094945 b.1 P N c ≤ w * (w553964 (w907786 Ω (w460837 X 2 b.1) e) - p)) ∧
    w065363 X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : v861911 L F' t, C.X = X' → ε * C.w488808 ≤ ht L t i P - ht L t i N

def w524132 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (X : Frame Ω F), 2 ≤ w236986 Ω F →
  ∃ (χ : Finset Ω) (c : ℝ), 0 < c ∧ (∀ d : Derivation ℤ Ω Ω, (∀ a ∈ χ, d a = 0) → Flat F d) ∧
    w065363 X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : v861911 L F' t, C.X = X' → ht L t i χ ≤ c * C.w488808

def v633830 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [w030724 Ω F],
  2 ≤ w236986 Ω F → ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra (algebraicClosure (w817327 k Ω F) Ω) F₀)
    (_ : w030724 (algebraicClosure (w817327 k Ω F) Ω) F₀) (j : F₀ →+* F),
      w856400 (algebraMap (algebraicClosure (w817327 k Ω F) Ω) Ω) j

structure w192698 (k Ω F : Type) {K : Type} [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] {r : ℕ} (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K) : Prop where
  card : r + 4 = 3 * w236986 Ω F
  basis : IsTranscendenceBasis k x
  dual : ∀ i j, δ i (x j) = if i = j then 1 else 0
  fg : (⊤ : IntermediateField k K).FG
  alg : Algebra.IsAlgebraic K Ω
  lifts : ∀ σ : Ω ≃ₐ[K] Ω, v113175 F σ
  w199536 : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω (algebraMap k K c)) = 0) → Flat F d → d = 0

def w698374 (p : ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] [w030724 Ω F] (r : ℕ) (_ : Fin (r + 1) → K), (Fin (r + 1) → Derivation k K K) → Prop) : Prop :=
  ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω] [Algebra Ω F] [w030724 Ω F]
    (r : ℕ) (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K), w192698 k Ω F x δ → 10 ^ 20 ≤ w236986 Ω F →
      p k Ω F K r x δ

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

structure v612059 (O : ValuationSubring K) (z : Fin r → K) : Prop where
  const : ∀ a, algebraMap k K a ∈ O
  proper : O ≠ ⊤
  mem : ∀ i, z i ∈ O
  free : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

variable {k} in
def w399938 (δ : Fin (r + 1) → Derivation k K K) (t : K) (z : Fin r → K) : K :=
  (Matrix.of fun i j => δ j (Matrix.vecCons t z i)).det

end

def w323612 : Prop := w698374 fun k Ω F K _ _ _ _ _ _ _ _ r _ δ =>
  ∃ (X : Frame Ω F) (e : Fin (r + 1) → F) (J : Ω), w546972 X ∧ LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = X.R 2 0 ∧ J ≠ 0 ∧ ∀ (O : ValuationSubring K) (z : Fin r → K), v612059 k O z →
      ∃ (t : K) (L : Subfield Ω) (b : w267866 L (algebraMap K Ω t)), t ∈ O ∧ v696127 L (algebraMap K Ω t) ∧
        (∀ c, algebraMap K Ω (algebraMap k K c) ∈ L) ∧ w399938 δ t z ≠ 0 ∧ (∀ a, b.1 (algebraMap K Ω a) ≤ 1 → a ∈ O) ∧
        ∀ σ : Ω ≃ₐ[K] Ω, ∃ b' : w267866 L (algebraMap K Ω t), b.w492574 σ b' ∧ w324035 L X b'.1
          (w553964 (w907786 Ω (w460837 X 2 b'.1) e) - w553964 (b'.1 (J / algebraMap K Ω (w399938 δ t z))))

def v234420 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (X : Frame Ω F),
  3 ≤ w236986 Ω F → w546972 X → ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), v696127 L t →
    ∀ i : Ω →+* Ω', ∃ (F' : Type) (_ : Field F') (_ : Algebra Ω' F') (_ : w030724 Ω' F') (C : v861911 L F' t)
      (j : F →+* F'), w856400 i j ∧ C.X.x = j X.x

def v703907 : Prop := w698374 fun k _ _ K _ _ _ _ _ _ _ _ r x δ => ∃ (f : K) (n : ℕ), f ≠ 0 ∧
  ∀ (O : ValuationSubring K) (z : Fin r → K), v612059 k O z →
    ∃ t ∈ O, w399938 δ t z ≠ 0 ∧ f / w399938 δ t z ^ n ∈ O ∧ ∀ i, x i * (f / w399938 δ t z ^ n) ∈ O

def w631523 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [w030724 Ω F] (r : ℕ),
  r + 4 = 3 * w236986 Ω F → Algebra.trdeg k (w817327 k Ω F) = (r + 1 : ℕ) →
    ∃ (Ω₀ F₀ : Type) (_ : Field Ω₀) (_ : Field F₀) (_ : Algebra (w817327 k Ω F) Ω₀) (_ : Algebra Ω₀ F₀)
      (_ : w030724 Ω₀ F₀) (x : Fin (r + 1) → w817327 k Ω F) (δ : Fin (r + 1) → Derivation k _ _),
        w192698 k Ω₀ F₀ x δ

end w439130.w034418
