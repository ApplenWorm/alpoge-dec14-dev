module
public import P.M70680

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Polynomial IntermediateField
open w387988.w897473 w387988.w295499

def w302314 : Prop :=
  ∀ (k : Type) [Field k] (g : (PowerSeries k)[X]) (b : k),
    PowerSeries.constantCoeff (g.eval (PowerSeries.C b)) = 0 →
      PowerSeries.constantCoeff (g.derivative.eval (PowerSeries.C b)) ≠ 0 →
        ∃ s : PowerSeries k, PowerSeries.constantCoeff s = b ∧ g.eval s = 0

def w974758 : Prop := w302314 → w169889

def w175181 : Prop :=
  ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (φ : K →ₐ[k] LaurentSeries k) (f : K) (r : E)
    (s : PowerSeries k) (q : k), K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
      φ f = (s : LaurentSeries k) → PowerSeries.constantCoeff s = q ^ 2 → q ≠ 0 →
        ∃ ψ : E →ₐ[k] LaurentSeries k, ∀ x : K, ψ (algebraMap K E x) = φ x

def w850810 : Prop := w302314 → w175181

def w108508 : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (ψ : E →ₐ[k] LaurentSeries k),
    (∀ x : E, IsAlgebraic k x → ∃ c : k, algebraMap k E c = x) ∧
      ∃ O ∈ v566686 k E, ∀ (x : E) (s : PowerSeries k), ψ x = (s : LaurentSeries k) →
        O.valuation (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1

def w135718 : Prop :=
  ∀ (k : Type) [Field k] (G : k[X][X]), Irreducible G → 0 < G.natDegree →
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), w887255 G t y

def w756882 {k : Type} [Field k] (G : k[X][X]) (x : k) : Prop :=
  (G.map (evalRingHom x)).natDegree = G.natDegree ∧ (G.map (evalRingHom x)).Separable

def w924157 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]) (n : ℕ), Irreducible G → 2 ≤ G.natDegree →
    w027929 G n → (∀ x : k, {y : k | G.evalEval x y = 0}.encard ≤ n) ∧
      (∀ y : k, {x : k | G.evalEval x y = 0}.encard ≤ n) ∧
      {x : k | ¬ w756882 G x}.encard ≤ (3 * n ^ 2 : ℕ)

def w075731 : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y : K) (x : k) (h : k[X]), w887255 G t y →
      Irreducible G → 0 < h.natDegree → h ∣ G.map (evalRingHom x) →
        ∃ O : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ O) ∧ algebraMap K E y ∈ O ∧
          O.valuation (algebraMap K E t - algebraMap k E x) < 1 ∧
          O.valuation (aeval (algebraMap K E y) h) < 1

def w446560 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : v354052 k K),
    (∀ l, IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l)) ∧
      ∃ Δ : k[X], Δ ≠ 0 ∧ Δ.natDegree ≤ 2 * ∑ l, 𝓑.d l ∧ ∀ s : K,
        (∀ l, (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) ∈ Algebra.adjoin k {𝓑.t}) →
          ∃ c : Fin (𝓑.m + 1) → k[X], aeval 𝓑.t Δ * s = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l

def w097882 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (p : k[X]),
    Transcendental k t → FiniteDimensional k⟮t⟯ K →
      (∀ s : K, (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
          (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}) →
        IsIntegral (Algebra.adjoin k {t}) (aeval t p * s)) →
      ∀ (c : k) (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) →
        O.valuation y < 1 → O.valuation (t - algebraMap k K c) < O.valuation y → p.eval c = 0

def w660241 : Prop :=
  w394520 → w389901 → w446560 → w097882 → w060531

def w709595 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K), Transcendental k t →
    FiniteDimensional k⟮t⟯ K → Function.Surjective fun s : K => s • KaehlerDifferential.D k K t

def w630446 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (ι : Type) [Fintype ι]
    (b : ι → K) (N : ℕ), Transcendental k t → Submodule.span k⟮t⟯ (Set.range b) = ⊤ →
      (∀ i, IsIntegral (Algebra.adjoin k {t}) (b i)) →
      (∀ i, IsIntegral (Algebra.adjoin k {t⁻¹}) (b i / t ^ N)) → w236986 k K ≤ Fintype.card ι * N

def w342564 : Prop := w187995 → w709595 → w630446

def w492717 {k K : Type} [Field k] [Field K] [Algebra k K] (φ : k[X][X]) (t y : K) : K :=
  φ.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y

def w812731 : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y f : K) (r : E) (n : ℕ), w887255 G t y →
      G.natDegree ≤ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
        Transcendental k (algebraMap K E t) ∧
          Submodule.span k⟮algebraMap K E t⟯ (Set.range fun p : Fin n × Fin 2 =>
            algebraMap K E y ^ (p.1 : ℕ) * r ^ (p.2 : ℕ)) = ⊤

def w686055 : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (G φ : k[X][X]) (t y r : E) (n i j : ℕ),
    t ≠ 0 → G ≠ 0 → w027929 G n → w027929 φ n → w492717 G t y = 0 → r ^ 2 = w492717 φ t y →
      i < n → j < 2 →
        IsIntegral (Algebra.adjoin k {t})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j) ∧
          IsIntegral (Algebra.adjoin k {t⁻¹})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j /
              t ^ (2 * n ^ 2))

def w685978 : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G φ : k[X][X]) (t y : K) (r : E), w887255 G t y →
      w027929 G n → w027929 φ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E (w492717 φ t y) →
        w236986 k E ≤ 4 * n ^ 3

def w394011 : Prop := w812731 → w686055 → w630446 → w685978

def w405496 {k : Type} [Field k] {b : ℕ} (G : k[X][X]) (p : Fin b → k × k) : Prop :=
  (∀ i, G.evalEval (p i).1 (p i).2 = 0 ∧ w756882 G (p i).1) ∧
    ∀ i j, i ≠ j → G.evalEval (p i).1 (p j).2 ≠ 0

def w190338 : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G : k[X][X]) (t y : K) (r : E)
    (p : Fin (4 * n + 1) → k × k), w887255 G t y → Irreducible G → 2 ≤ G.natDegree →
      G.natDegree ≤ n → w405496 G p → w030724 k E → K⟮r⟯ = ⊤ →
        r ^ 2 = algebraMap K E
          (∏ i, (t - algebraMap k K (p i).1) * (y - algebraMap k K (p i).2)) → 2 ≤ w236986 k E

def w416464 : Prop := w812731 → w075731 → w060531 → w190338

def w541641 (c d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    w030724 F K → 2 ≤ w236986 F K → w236986 F K ≤ c → (v566686 F K).encard ≤ U

def w555244 (n d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (p : Fin (4 * n + 1) → F × F),
    finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → w027929 G n → w405496 G p →
      {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U

def w195343 : Prop :=
  w135718 → w169889 → w175181 → w108508 → w812731 → w190338 →
    w685978 → ∀ n d U : ℕ, w541641 (4 * (4 * n + 1) ^ 3) d U →
      w555244 n d U

def w390786 (n d N : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (T : Set (F × F)), finrank ℚ F = d →
    Irreducible G → 2 ≤ G.natDegree → w027929 G n → (∀ p ∈ T, G.evalEval p.1 p.2 = 0) →
      (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def w806049 (n U : ℕ) : ℕ := 3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) + U

def w272003 : Prop :=
  w924157 → ∀ n d U : ℕ, w555244 n d U → w390786 n d (w806049 n U)

end w387988.w623502
