import P.M75986
import P.M78056

noncomputable section
namespace w439130.w285463
open w705092 Module IntermediateField Filter Polynomial TensorProduct KaehlerDifferential
open scoped LaurentSeries

section
variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K]

abbrev Over (W : ValuationSubring K) : Prop := ∀ c : R, algebraMap R K c ∈ W

def v911682 (t : K) : Subalgebra R K := (integralClosure (Algebra.adjoin R {t}) K).restrictScalars R

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure w967832 (A : Subalgebra k K) : Prop where
  finiteType : Algebra.FiniteType k A
  w535623 : IsDedekindDomain A
  fraction : IsFractionRing A K

def v665085 (A B : Subalgebra k K) : Prop := w967832 A ∧ w967832 B ∧
  ∀ W : ValuationSubring K, Over k W → (A : Set K) ⊆ W ∨ (B : Set K) ⊆ W

abbrev Quot (M N : Submodule k K) : Type := M ⧸ N.submoduleOf M

abbrev H (A B : Subalgebra k K) : Type := Quot (A ⊔ B).toSubmodule (A.toSubmodule ⊔ B.toSubmodule)

variable (k)

def v142819 (Q : ValuationSubring K) (τ : K) : Submodule k K := Submodule.span k {f | Q.valuation f ≤ Q.valuation τ}

def w479348 (Q : ValuationSubring K) (τ : K) : ℕ := finrank k (Quot (v142819 k Q 1) (v142819 k Q τ))

def w323972 (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) : Prop := (∀ Q ∈ S, Over k Q) ∧
  ∀ Q, Over k Q → τ Q ≠ 0 ∧ τ Q ∈ Q ∧ (Q.valuation (τ Q) < 1 ↔ Q ∈ S)

def v658004 (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K :=
  Submodule.span k {y | ∀ Q, Over k Q → τ Q ^ m * y ∈ Q}

def w903725 (t : K) : Prop := Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K

def w101243 (t s : K) : Prop := ∀ f ∈ v911682 k t, (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}

end

def w070431 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K], v510282 k K → P k K

def w281528 : Prop := w070431 fun k K _ _ _ => (∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) ∧
  (∃ t : K, w903725 k t) ∧ ∀ t : K, w903725 k t → Function.Bijective fun s : K => s • D k K t

def w654132 : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  (∀ C, A ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) → f ∈ C) ∧
  (∀ f, {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧ ∀ W : ValuationSubring K, (A : Set K) ⊆ W →
    (∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) ∧ (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)

def w710782 : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  ∀ (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K), (∀ P ∈ S, (A : Set K) ⊆ P) →
    ∃ f, (∀ P ∈ S, c * (f - a P) ∈ P) ∧ ∀ P ∉ S, (A : Set K) ⊆ P → f ∈ P

def w508443 : Prop := w070431 fun k K _ _ _ => ∀ t : K, Transcendental k t → v665085 (v911682 k t) (v911682 k t⁻¹) ∧
  (∀ W : ValuationSubring K, Over k W → ((v911682 k t : Set K) ⊆ W ↔ t ∈ W)) ∧
  (∀ f, f ∈ v911682 k t ⊔ v911682 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ v911682 k t) ∧
  (∀ m f, f ∈ w146028 k t m ↔ ∀ W : ValuationSubring K, Over k W → W.valuation f ≤ max 1 (W.valuation t) ^ m) ∧
  finrank k (Quot (v911682 k t).toSubmodule ((v911682 k t).toSubmodule.map (LinearMap.mulLeft k t))) = finrank k⟮t⟯ K

def w262670 : Prop := w070431 fun k K _ _ _ => (∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite) ∧
  (∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f) ∧
  FiniteDimensional k (algebraicClosure k K) ∧ ∀ W : ValuationSubring K, Over k W →
    (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧ ∀ τ : K, (∀ f, f ∈ v142819 k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Quot (v142819 k W 1) (v142819 k W τ)))

def v754733 : Prop := w070431 fun k K _ _ _ => ∀ A B A' B' : Subalgebra k K, v665085 A B → v665085 A' B' →
  Nonempty (H A B ≃ₗ[k] H A' B')

def v209832 : Prop := w070431 fun k K _ _ _ => w199692 k K → ∀ t : K, Transcendental k t →
  FiniteDimensional k (H (v911682 k t) (v911682 k t⁻¹)) ∧ ∀ᶠ m in atTop,
    finrank k (w146028 k t m) + finrank k (H (v911682 k t) (v911682 k t⁻¹)) = m * finrank k⟮t⟯ K + 1

def w507421 : Prop := w070431 fun k K _ _ _ => ∀ (t : K) (N : Submodule k K), w903725 k t →
  (∀ s, s ∈ N ↔ w101243 k t s ∧ w101243 k t⁻¹ (t ^ 2 * s)) → Nonempty (N ≃ₗ[k] Dual k (H (v911682 k t) (v911682 k t⁻¹)))

def v717933 : Prop := w070431 fun k K _ _ _ => ∀ (t : K) (W : ValuationSubring K), w903725 k t → Over k W →
  t ∈ W → ∃ x ∈ v911682 k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
    ∀ b ∈ v911682 k t, u * b ∈ Algebra.adjoin k {t, x}

def v100934 : Prop := w070431 fun k K _ _ _ => ∀ (t x : K) (W : ValuationSubring K) (f : k[X][X]), w903725 k t →
  Over k W → t ∈ W → x ∈ W → f.Monic → f.natDegree = finrank k⟮t⟯ K → aevalAeval t x f = 0 →
  (∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧ u * y ∈ Algebra.adjoin k {t, x}) →
    ∀ s : K, s • D k K t ∈ w334086 k (W : Set K) ↔ s * aevalAeval t x (derivative f) ∈ W

def w187995 : Prop := w070431 fun k K _ _ _ => ∀ t s : K, w903725 k t →
  (w101243 k t s ↔ ∀ W : ValuationSubring K, Over k W → t ∈ W → s • D k K t ∈ w334086 k (W : Set K))

def w734735 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ g, w782387 k K g ↔ w199692 k K ∧ finrank k (w097822 k K) = g) ∧ (w199692 k K →
    FiniteDimensional k (w097822 k K) ∧ ∀ A B : Subalgebra k K, v665085 A B →
      FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (w097822 k K))

def w964311 : Prop := w070431 fun k K _ _ _ => ∀ A : Subalgebra k K, w967832 A → Algebra.Smooth k A ∧
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)

def v775441 : Prop := w070431 fun k K _ _ _ => w199692 k K →
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (Ω ⊗[k] K)

def w538759 (P : ∀ (k K k' K' : Type) [Field k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'], Prop) : Prop :=
  ∀ (k K k' K' : Type) [Field k] [PerfectField k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'],
    w199692 k K → Algebra.IsAlgebraic k k' → adjoin k' (Set.range (algebraMap K K')) = ⊤ → P k K k' K'

def w505700 : Prop := w538759 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => Algebra.IsPushout k K k' K' ∧
  w199692 k' K' ∧ ∀ φ : K, Transcendental k φ →
    Transcendental k' (algebraMap K K' φ) ∧ finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K

def w309550 : Prop := w538759 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ g, w782387 k K g → w782387 k' K' g

def w400494 : Prop := ∀ (k K k' : Type) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k'],
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Algebra k' K') (_ : Algebra k K') (_ : IsScalarTower k K K')
    (_ : IsScalarTower k k' K'), adjoin k' (Set.range (algebraMap K K')) = ⊤

def w176860 : Prop := w070431 fun k K _ _ _ => w199692 k K → ∀ Q : ValuationSubring K, Over k Q → Q ≠ ⊤ →
  ∃ y ∉ Q, ∀ Q' ≠ Q, Over k Q' → y ∈ Q'

def v654409 : Prop := w070431 fun k K _ _ _ => ∃ c : ℕ, ∀ (τ : ValuationSubring K → K) S (m : ℕ), w323972 k τ S →
  FiniteDimensional k (v658004 k τ m) ∧ finrank k (v658004 k τ m) ≤ c + m * ∑ Q ∈ S, w479348 k Q (τ Q)

def w682621 : Prop := w070431 fun k K _ _ _ => w199692 k K → ∀ (τ : ValuationSubring K → K) S,
  w323972 k τ S → S.Nonempty → ∃ (e : ℕ) (y : K), 0 < e ∧ Transcendental k y ∧
    finrank k⟮y⟯ K ≤ e * ∑ Q ∈ S, w479348 k Q (τ Q) ∧ ∀ m, w146028 k y m = v658004 k τ (e * m)

def w384643 : Prop := w070431 fun k K _ _ _ => ∀ (ψ : K) (m : ℕ), Transcendental k ψ →
  FiniteDimensional k (w146028 k ψ m) ∧ (0 < m → finrank k⟮ψ ^ m⟯ K = m * finrank k⟮ψ⟯ K) ∧
    ∀ φ ∈ w146028 k ψ m, Transcendental k φ → finrank k⟮φ⟯ K ≤ m * finrank k⟮ψ⟯ K

def w847161 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], (∀ P ∈ w683356 k K,
  IsDiscreteValuationRing P → ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, ∃ P ∈ w683356 k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P

def w027929 : Prop := ∀ (k K κ L : Type) [Field k] [Field K] [Algebra k K] [Field κ] [Field L] [Algebra κ L]
  (V : ValuationSubring K) (ρ : V →+* L) (φ : V), Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range → Transcendental κ (ρ φ) → Transcendental k φ.1 ∧
    (FiniteDimensional k⟮φ.1⟯ K → FiniteDimensional κ⟮ρ φ⟯ L ∧ finrank κ⟮ρ φ⟯ L ≤ finrank k⟮φ.1⟯ K)

def v652689 : Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
  (g : ℕ), (w782387 k K' g → w782387 k K g) ∧
    (∀ w : AbsoluteValue k ℝ, w130293 K' g w → w130293 K g w) ∧
    ∀ j : K' →ₐ[k] k⸨X⸩, w801563 (j.comp (e : K →ₐ[k] K')) = w801563 j

def w159766 : Prop := ∀ (F K k L : Type) [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
  [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosure F k]
  (g : ℕ) (w : NumberField.FinitePlace F), adjoin k (Set.range (algebraMap K L)) = ⊤ → w782387 F K g →
  w130293 K g w.1 → ∃ (w091031 w084172 : Type) (_ : Field w091031) (_ : Field w084172) (_ : Algebra w091031 w084172) (_ : IsAlgClosed w091031)
    (W : ValuationSubring L) (ρ : W →+* w084172) (τ : W.comap (algebraMap k L) →+* w091031) (x : W), Function.Surjective ρ ∧
    Function.Surjective τ ∧ (∀ a : W.comap (algebraMap k L), ρ ⟨algebraMap k L a, a.2⟩ = algebraMap w091031 w084172 (τ a)) ∧
    (∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1) ∧ w782387 w091031 w084172 g ∧ x.1 ∈ (algebraMap K L).range ∧
    Transcendental w091031 (ρ x) ∧ finrank w091031⟮ρ x⟯ w084172 = finrank k⟮x.1⟯ L ∧
    adjoin w091031 (ρ '' {f | f.1 ∈ (algebraMap K L).range}) = ⊤

end w439130.w285463
