module
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

def w906681 : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def w061301 (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

abbrev w260135 : Type := ℚ[X][X]

def ev (f : w260135) (z : ℚ × ℚ) : ℚ := f.evalEval z.1 z.2

structure w209440 (K : Type) [Field K] [CharZero K] where
  x : K
  y : K
  D₁ : Derivation ℚ K K
  D₂ : Derivation ℚ K K
  independent : AlgebraicIndependent ℚ ![x, y]
  w363672 : ∀ z : K, IsAlgebraic ℚ⟮x, y⟯ z
  dual : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1

section Defs
variable {K : Type} [Field K] [CharZero K]

def w209440.v511422 (P : w209440 K) (u v : K) : K := P.D₁ u * P.D₂ v - P.D₂ u * P.D₁ v

def w209440.v688623 (P : w209440 K) (g : w260135) : K := aevalAeval P.x P.y g

def v810589 (O : ValuationSubring K) (z : K) : Prop := ∀ p : ℚ[X], p ≠ 0 → O.valuation (aeval z p) = 1

def w534333 (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ z, v810589 O z

def w209440.w317210 (P : w209440 K) (O : ValuationSubring K) (m : ℕ) (φ : K) : Prop :=
  ∃ u ∈ O, ∃ v ∈ O, ∃ c ∈ O, φ = c * P.v511422 u v ^ m

def w209440.v939668 (P : w209440 K) (O : ValuationSubring K) (φ : K) : Prop := ∃ (n : ℕ) (c u v : Fin n → K),
  (∀ i, O.valuation (c i) < 1) ∧ φ = ∑ i, c i * (P.v511422 (u i) (v i) / (u i * v i))
end Defs

def v608009 (G : w260135) : w260135 := ∑ n ∈ G.support, monomial n (derivative (G.coeff n))

def v374654 (G : w260135) : Prop := ∃ p q r : w260135, p * v608009 G + q * derivative G + r * G = 1

def v570895 (G A : w260135) : Prop := A.natDegree < G.natDegree ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω]
  (O : ValuationSubring Ω) (x ρ : Ω), (∀ q : ℚ, (q : Ω) ∈ O) → x ∉ O → aevalAeval x ρ G = 0 →
    O.valuation (x * aevalAeval x ρ A / aevalAeval x ρ (derivative G)) < 1

def w767388 (f : w260135) (a : ℚ) : Prop := v374654 (f - C (C a)) ∧ ∃ A₁ A₂ : w260135, v570895 (f - C (C a)) A₁ ∧
  v570895 (f - C (C a)) A₂ ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (x ρ : Ω), aevalAeval x ρ f = (a : Ω) ∧
    Transcendental ℚ (aevalAeval x ρ A₂ / aevalAeval x ρ A₁)

abbrev E : Type := FractionRing w260135

def ι (g : w260135) : E := algebraMap w260135 E g

def v556251 (f : w260135) : Prop := ∀ z : E, IsAlgebraic ℚ⟮ι f⟯ z → z ∈ ℚ⟮ι f⟯

def w900403 (f : w260135) (O : ValuationSubring E) : Prop := (∀ c ∈ ℚ⟮ι f⟯, c ∈ O) ∧ ι (C X) ∉ O

def w287646 (f : w260135) (φ : Fin f.natDegree → w260135) : Prop := LinearIndependent ℚ⟮ι f⟯ (fun i => ι (φ i)) ∧
  (∃ i, φ i = C X) ∧ ∀ i O, w900403 f O → ι (φ i) / ι (C X) ∈ O

def w580133 (f A : w260135) : Prop := ∀ O, w900403 f O → O.valuation (ι (C X) * ι A / ι (derivative f)) < 1

def w342071 (f : w260135) (a b : ℚ) (H : w260135) : Prop := ∀ c : ℚ, c ≠ 0 →
  {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}.Finite

def w902384 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : w209440 K) (s : K) (m : ℕ) (φ : Fin 3 → K),
  ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] →
  (∀ i O, w534333 O → P.w317210 O m (φ i)) → ∃ H : w260135, H ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F],
    {p : Fin 3 → F | (∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
      MvPolynomial.aeval p R = 0) ∧ aevalAeval (p 0) (p 1) H ≠ 0}.Finite

def w306930 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M)
  (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) →
    ∀ z : M, IsAlgebraic K₀ z → D z / z ∈ O

def v209832 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (x : K), Transcendental k x →
  FiniteDimensional k⟮x⟯ K → (∀ z : K, IsAlgebraic k z → ∃ c : k, algebraMap k K c = z) →
  (∃ φ : Fin (Module.finrank k⟮x⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = x) ∧ ∀ i,
    IsIntegral (Algebra.adjoin k {x}) (φ i) ∧ IsIntegral (Algebra.adjoin k {x⁻¹}) (φ i / x)) ∨
  ∃ α : Fin 2 → K, LinearIndependent k α ∧ ∀ i, (∀ g : K, IsIntegral (Algebra.adjoin k {x}) g →
    (Algebra.trace k⟮x⟯ K (α i * g) : K) ∈ Algebra.adjoin k {x}) ∧ ∀ O : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ O) → x ∉ O → O.valuation (x * α i) < 1

def w487288 (A : ℕ) : Prop := ∀ (r : ℕ) (x : Fin r → ℤ), r = 3 ∨ r = 4 → ∑ i, x i = 0 →
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) → Finset.univ.gcd x = 1 →
    ∀ i, |(x i : ℝ)| ≤ Real.exp A * (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ 4

def w349447 : Prop := ∀ A : ℕ, w487288 A → w061301 (24 + 2 * A)

def w065918 : Prop := ∀ f : MvPolynomial (Fin 2) ℚ, (Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) →
  ∃ g : w260135, g.Monic ∧ 2 ≤ g.natDegree ∧ Function.Bijective (ev g)

def w068351 : Prop := ∀ R : w260135, R.Monic → (R.map (evalRingHom 0)).Separable →
  ∃ η : Fin R.natDegree → PowerSeries ℂ, (∀ i, aevalAeval PowerSeries.X (η i) R = 0) ∧ ∀ M : ℕ, ∃ B δ : ℝ, 0 < δ ∧
    ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ i, ‖θ - (PowerSeries.trunc M (η i)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ

def v501792 : Prop := ∀ (η : PowerSeries ℂ) (e D W : ℕ), 0 < D → (∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) →
  ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
    ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M η).eval (1 / l : ℂ)‖ ≤ B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1

def w018149 : Prop := ∀ R : w260135, R.Monic → (∀ q : ℚ[X], R.eval q ≠ 0) → {s : ℚ | ∀ θ, R.evalEval s θ ≠ 0}.Infinite

def w590787 : Prop := w068351 → v501792 → w018149

def w878502 : Prop := w018149 → ∀ f : w260135, Function.Surjective (ev f) → v556251 f

def w870039 : Prop := ∀ f : w260135, f.Monic → 1 ≤ f.natDegree → v556251 f → (∃ φ, w287646 f φ) ∨
  ∃ A : Fin 2 → w260135, LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) ∧ ∀ i, w580133 f (A i)

def w948294 : Prop := v209832 → w870039

def w208598 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℕ) (φ : Fin n → K),
  (∀ c : Fin n → K, (∀ i, D (c i) = 0) → ∑ i, c i * φ i = 0 → c = 0) ↔
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det ≠ 0

def w996916 : Prop := ∀ f : w260135, 1 ≤ f.natDegree → v556251 f → ∃ D : Derivation ℚ E E, D (ι (C X)) = 1 ∧
  (∀ g, D (ι g) * ι (derivative f) = ι (v608009 g * derivative f - derivative g * v608009 f)) ∧ ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯

def w147087 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (k : IntermediateField ℚ K) (n : ℕ)
  (φ : Fin (n + 1) → K), (∀ z, D z = 0 ↔ z ∈ k) → LinearIndependent k φ → ∃ c : Fin (n + 1) → K,
    (∀ j < n, ∑ i, c i * D^[j] (φ i) = 0) ∧ ∑ i, c i * D^[n] (φ i) ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
      (γ : Fin (n + 1) → Ω), γ ≠ 0 → (∀ i, IsAlgebraic k (γ i)) → ∑ i, algebraMap K Ω (c i) * γ i ≠ 0

def w407811 : Prop := w208598 → w147087

def w400183 : Prop := ∀ (f φ : w260135), f.Monic → 1 ≤ f.natDegree → (∀ O, w900403 f O → ι φ / ι (C X) ∈ O) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : E, algebraMap E Ω c ∈ O) → x ∉ O → aevalAeval x ρ f = algebraMap E Ω (ι f) →
      ∃ γ : Ω, IsAlgebraic ℚ⟮ι f⟯ γ ∧ O.valuation (aevalAeval x ρ φ / x - γ) < 1

def w921684 : Prop := ∀ (K : Type) [Field K] [CharZero K] (F Φ : K[X][X]), F.Monic →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : K, algebraMap K Ω c ∈ O) → x ∉ O → aevalAeval x ρ F = 0 → O.valuation (aevalAeval x ρ Φ / x) = 1) →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = F.natDegree

def v621234 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K), ∃ τ : K →+* PowerSeries K,
  ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial

def w605506 : Prop := ∀ (K : Type) [Field K] (F Φ : K[X][X]) (x : K) (η : PowerSeries K) (n : ℕ),
  aevalAeval (PowerSeries.C x + PowerSeries.X) η F = 0 →
  (derivative F).evalEval x (PowerSeries.constantCoeff η) ≠ 0 →
  (aevalAeval (PowerSeries.C x + PowerSeries.X) η Φ).order = n →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 →
  ∃ x' y' : K, F.evalEval x' y' = 0 ∧ (x', y') ≠ (x, PowerSeries.constantCoeff η)

def w040873 : Prop := ∀ (f : w260135) (φ : Fin f.natDegree → w260135), f.Monic → v556251 f → w287646 f φ →
  ¬ Function.Injective (ev f)

def w746519 : Prop := w996916 → w147087 → w400183 → w921684 → v621234 → w605506 → w040873

def w495065 : Prop := ∀ f : w260135, {a : ℚ | ¬ v374654 (f - C (C a))}.Finite

def v114827 : Prop := ∀ G : w260135, G.Monic → v374654 G → ∃ (w : ℚ[X]) (p q : w260135), w ≠ 0 ∧ p * G + q * derivative G = C w

def w535222 : Prop := ∀ f A : w260135, f.Monic → 1 ≤ f.natDegree → w580133 f A →
  {a : ℚ | ¬ v570895 (f - C (C a)) (A %ₘ (f - C (C a)))}.Finite

def w509989 : Prop := ∀ (f : w260135) (A : Fin 2 → w260135), f.Monic → 1 ≤ f.natDegree → v556251 f →
  LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) → (∀ i, w580133 f (A i)) → {a : ℚ | ¬ w767388 f a}.Finite

def w844582 : Prop := w996916 → w495065 → v114827 → w535222 → w509989

def Lift : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : w209440 K) (O : ValuationSubring K),
  ∃ (P' : w209440 (AlgebraicClosure K)) (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧
    P'.y = algebraMap K _ P.y ∧ O'.comap (algebraMap K _) = O ∧ ∀ z, P'.D₁ (algebraMap K _ z) = algebraMap K _ (P.D₁ z) ∧
      P'.D₂ (algebraMap K _ z) = algebraMap K _ (P.D₂ z)

def w970938 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : w209440 K) (O : ValuationSubring K) (z : K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → O ≠ ⊤ → v810589 O z → ∃ π : K, π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ w, O.valuation w < 1 → w / π ∈ O) ∧ ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w

def Frame : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : w209440 K) (O : ValuationSubring K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → w534333 O → ∃ u ∈ O, ∃ v ∈ O, ∃ (P' : w209440 (AlgebraicClosure K))
    (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧ P'.y = algebraMap K _ P.y ∧
      O'.comap (algebraMap K _) = O ∧ ∀ φ : K, P'.v939668 O' (algebraMap K _ φ) → ∃ c ∈ O, φ = c * P.v511422 u v

def w641749 : Prop := w306930 → Lift → w970938 → Frame

def w768047 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (P : w209440 M) (O : ValuationSubring M)
  (G A : w260135), G.Monic → v374654 G → v570895 G A → (∀ q : ℚ, (q : M) ∈ O) → ¬ v810589 O P.x → P.v939668 O (P.v688623 A / P.v688623 G)

def w147819 : Prop := v114827 → w768047

def w414980 : Prop := ∀ (M : Type) [Field M] [CharZero M] (P : w209440 M) (O : ValuationSubring M) (G A : w260135),
  G.Monic → v374654 G → v570895 G A → O ≠ ⊤ → v810589 O P.x → 1 ≤ O.valuation (P.v688623 G) → P.v939668 O (P.v688623 A / P.v688623 G)

def w636297 : Prop := v114827 → w414980

def w509112 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : w209440 K) (s : K) (f A₁ A₂ B : w260135) (a b : ℚ),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → f.Monic → a ≠ b → s ^ 3 * (P.v688623 f - b) = P.v688623 f - a → v374654 (f - C (C a)) →
  v374654 (f - C (C b)) → v570895 (f - C (C a)) A₁ → v570895 (f - C (C a)) A₂ → v570895 (f - C (C b)) B →
  ∀ O, w534333 O → P.w317210 O 3 (P.v688623 (A₁ * A₂ * B) / ((P.v688623 f - a) ^ 2 * (P.v688623 f - b)))

def w251718 : Prop := v114827 → Frame → w768047 → w414980 → w509112

def v748001 : Prop := ∀ (f : w260135) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → v374654 (f - C (C a)) →
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : w209440 K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
    FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.v688623 f - b) = P.v688623 f - a ∧ ∀ (F : Type) [Field F] [CharZero F]
      (p : Fin 3 → F), p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
        ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 → MvPolynomial.aeval p R = 0

def v754733 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] (P : w209440 K) (x ρ : Ω)
  (U V W : w260135), U ≠ 0 → aevalAeval x ρ U = 0 → Transcendental ℚ (aevalAeval x ρ V / aevalAeval x ρ W) →
    AlgebraicIndependent ℚ ![P.v688623 U / P.v688623 W, P.v688623 V / P.v688623 W]

def w376091 : Prop := ∀ (f : w260135) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → w767388 f a → w767388 f b →
  ∃ H : w260135, H ≠ 0 ∧ w342071 f a b H

def w800096 : Prop := w902384 → w509112 → v748001 → v754733 → w376091

def v661921 : Prop := ∀ (f G : w260135) (a b : ℚ), Irreducible G → a ≠ b → (ev f '' {z | ev G z = 0}).Finite ∨
  (ev f '' {z | ev G z = 0})ᶜ.Finite ∨ ∃ R : w260135, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
    {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite

def w549705 : Prop := ∀ (R : w260135) (c c' : ℚ) (q q' : ℚ[X]), R.Monic → Irreducible R → 2 ≤ R.natDegree → c ≠ 0 →
  c' ≠ 0 → aevalAeval (C c * X ^ 3) q R = 0 → aevalAeval (C c' * X ^ 3) q' R = 0 → ∃ r : ℚ, c = c' * r ^ 3

def v160468 : Prop := ∀ (f H : w260135) (a b : ℚ), a ≠ b → H ≠ 0 → w342071 f a b H → ¬ Function.Bijective (ev f)

def w386212 : Prop := w018149 → v661921 → w549705 → v160468

structure w836271 : Prop where
  w381272 : w065918
  w590686 : w068351
  w599225 : v501792
  w758097 : w590787
  w172972 : w878502
  w045436 : w948294
  w616948 : w208598
  w658798 : w996916
  w468530 : w407811
  w896423 : w400183
  w848376 : w921684
  taylor : v621234
  w714564 : w605506
  w763833 : w746519
  w769626 : w495065
  simple : v114827
  w809924 : w535222
  w765727 : w844582
  lift : Lift
  w495891 : w970938
  w482464 : w641749
  w402701 : w147819
  w377177 : w636297
  w009161 : w251718
  cover : v748001
  independent : v754733
  w306848 : w800096
  w151690 : v661921
  w684400 : w549705
  w916766 : w386212

theorem w836271.top (h : w836271) (L : w902384) (I : w306930) (R : v209832) : w906681 := by
  intro f hf
  obtain ⟨g, hm, hd, hb⟩ := h.w381272 f hf
  have hd' : 1 ≤ g.natDegree := by omega
  have hH := h.w758097 h.w590686 h.w599225
  have hc := h.w172972 hH g hb.2
  rcases h.w045436 R g hm hd' hc with ⟨φ, hφ⟩ | ⟨A, hA, hA'⟩
  · exact h.w763833 h.w658798 (h.w468530 h.w616948) h.w896423 h.w848376 h.taylor h.w714564
      g φ hm hc hφ hb.1
  · have hfin := h.w765727 h.w658798 h.w769626 h.simple h.w809924 g A hm hd' hc hA hA'
    obtain ⟨a, ha⟩ := hfin.exists_notMem
    obtain ⟨b, hb'⟩ := (hfin.insert a).exists_notMem
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, not_or, not_not] at ha hb'
    obtain ⟨H, h0, w837062⟩ := h.w306848 L (h.w009161 h.simple (h.w482464 I h.lift h.w495891)
      (h.w402701 h.simple) (h.w377177 h.simple)) h.cover h.independent g a b hm hd' (Ne.symm hb'.1) ha hb'.2
    exact h.w916766 hH h.w151690 h.w684400 g H a b (Ne.symm hb'.1) h0 w837062 hb

end w439130.v648205.w308999
