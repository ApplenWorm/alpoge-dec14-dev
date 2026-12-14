import P.M12134

noncomputable section
namespace w439130.w285463
open w705092 Module IntermediateField Polynomial TensorProduct KaehlerDifferential IsLocalRing

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def w449565 (B : Subalgebra R K) (z : K) : Prop :=
  IsFractionRing B K ∧ ∃ h : z ∈ B, (aeval (⟨z, h⟩ : B) : R[X] →ₐ[R] B).toRingHom.Etale

structure w731189 (𝒜 : Set (Subalgebra R K × K)) : Prop where
  w667821 : ∀ c ∈ 𝒜, w449565 c.1 c.2
  cover : ∀ W : ValuationSubring K, Over R W → ∃ c ∈ 𝒜, (c.1 : Set K) ⊆ W
  separated : ∀ W : ValuationSubring K, ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, (c.1 : Set K) ⊆ W → (c'.1 : Set K) ⊆ W →
    ∀ b ∈ c'.1, ∃ s ∈ c.1, W.valuation s = 1 ∧ s * b ∈ c.1

def w685947 (W : ValuationSubring K) (A : Set K) : Prop := A ⊆ W ∧ ∀ f ∈ A, W.valuation f = 1 → f⁻¹ ∈ A

def w148481 (ψ : K) (A : Subalgebra R K) (t : K) : Prop :=
  t ∈ A ∧ ∀ a ∈ A, (∃ c : R, c ≠ 0 ∧ c • (a * ψ) ∈ A) ↔ ∃ a' ∈ A, a = t * a'

end

structure v827334 : Type 1 where
  O : Type
  F : Type
  K : Type
  [ring : CommRing O]
  [domain : IsDomain O]
  [discrete : IsDiscreteValuationRing O]
  [small : Field F]
  [w865349 : Field K]
  [algebra₁ : Algebra O F]
  [algebra₂ : Algebra F K]
  [w642289 : Algebra O K]
  [w719260 : IsScalarTower O F K]
  [fraction : IsFractionRing O F]
  [w980365 : PerfectField F]
  [w077755 : PerfectField (ResidueField O)]
  function : w199692 F K
  w961102 : Set (Subalgebra O K × K)
  atlas : w731189 w961102

attribute [instance] v827334.ring v827334.domain v827334.discrete v827334.small v827334.w865349 v827334.algebra₁ v827334.algebra₂
  v827334.w642289 v827334.w719260 v827334.fraction v827334.w980365 v827334.w077755

abbrev v827334.v760515 (M : v827334) : Type := ResidueField M.O

structure w233111 (M : v827334) : Type 1 where
  V : ValuationSubring M.K
  L : Type
  [field : Field L]
  [algebra : Algebra M.v760515 L]
  ρ : V →+* L
  w069986 : Function.Surjective ρ
  base : Over M.O V
  const : ∀ a, ρ ⟨_, base a⟩ = algebraMap M.v760515 L (residue M.O a)
  w630204 : ∃ c ∈ M.w961102, (c.1 : Set M.K) ⊆ V ∧ ∃ z : V, z.1 = c.2 ∧ Transcendental M.v760515 (ρ z)

attribute [instance] w233111.field w233111.algebra

structure w214054 {M : v827334} (Γ : w233111 M) (Q : ValuationSubring Γ.L) (A : Subalgebra M.O M.K) : Prop where
  base : Over M.v760515 Q
  le : (A : Set M.K) ⊆ Γ.V
  image : Γ.ρ '' {f | f.1 ∈ A} = Q
  unit : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) = 1 → f.1⁻¹ ∈ A
  noetherian : IsNoetherianRing A
  w215269 : ∀ f ∈ Γ.V, ∀ a : M.O, a ≠ 0 → a • f ∈ A → f ∈ A
  normal : ∀ f, (∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → f ∈ P) → ∃ a : M.O, a ≠ 0 ∧ a • f ∈ A
  w667821 : ∃ c ∈ M.w961102, c.1 ≤ A ∧ ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1

def w138053 {M : v827334} (ψ : M.K) (A : Subalgebra M.O M.K) (x : M.K) : Prop :=
  ∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → ψ ∉ P → ψ * x ∈ P

structure v383891 {M : v827334} (Γ : w233111 M) (ψ : M.K) : Type where
  A : ValuationSubring Γ.L → Subalgebra M.O M.K
  t : ValuationSubring Γ.L → Γ.V
  S : Finset (ValuationSubring Γ.L)
  germ : ∀ Q, Over M.v760515 Q → w214054 Γ Q (A Q) ∧ w148481 ψ (A Q) (t Q).1
  divisor : w323972 M.v760515 (fun Q => Γ.ρ (t Q)) S

def w617566 : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [Field K]
  [Algebra R K] (B : Subalgebra R K) (z : K), w449565 B z →
    IsNoetherianRing B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType R B ∧ Transcendental R z

def w167254 : Prop := ∀ (k B L : Type) [Field k] [CommRing B] [Algebra k B] [Field L] [Algebra k L] (z : B)
  (χ : B →ₐ[k] L), (aeval z : k[X] →ₐ[k] B).toRingHom.Etale → Transcendental k (χ z) → IsFractionRing χ.range L →
    w967832 χ.range ∧ w903725 k (χ z) ∧ FiniteDimensional k⟮χ z⟯ L ∧
      ∃ e, IsIdempotentElem e ∧ RingHom.ker χ = Ideal.span {e}

def w464983 : Prop := ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (z : B),
  (aeval z : R[X] →ₐ[R] B).toRingHom.Etale → ∃ δ : Derivation R B B, δ z = 1 ∧ ∀ b, D R B b = δ b • D R B z

def v124744 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], ∃ (O' : Type)
  (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O'),
    IsAdicComplete (maximalIdeal O') O' ∧ (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' ∧
      Module.FaithfullyFlat O O' ∧ ∀ (n : ℕ) (y : O'), ∃ x, y - algebraMap O O' x ∈ maximalIdeal O' ^ n

def w641546 (P : ∀ (O F : Type) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F], Prop) : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F], P O F

def v992012 : Prop := w641546 fun O F _ _ _ _ => IsAdicComplete (maximalIdeal O) O → ∀ (E : Type) [AddCommGroup E]
  [Module F E] [Module O E] [IsScalarTower O F E] [FiniteDimensional F E] (N : Submodule O E),
  (∀ e : E, (∀ c : F, c • e ∈ N) → e = 0) → N.FG

def w930170 : Prop := w641546 fun O F _ _ _ _ => ∀ (E ι : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [Finite ι] (C : ι → Subalgebra O E),
  (∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i) → (Pairwise fun i j => C i ⊔ C j = ⊤) →
    ∀ e : ι → E, ∃ b, ∀ i, b - e i ∈ C i

def w363542 : Prop := w641546 fun O F _ _ _ _ => ∀ (E : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] (C : Subalgebra O E), (∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) → C ≠ ⊤ →
    ∃ (Ω : Type) (_ : Field Ω) (χ : E →+* Ω) (w : ValuationSubring Ω), Function.Surjective χ ∧ (∀ e ∈ C, χ e ∈ w) ∧
      ∀ a ∈ maximalIdeal O, w.valuation (χ (algebraMap O E a)) < 1

def w358198 : Prop := ∀ (K L : Type) [Field K] [Field L] (V : ValuationSubring K) (ρ : V →+* L)
  (Q : ValuationSubring L), Function.Surjective ρ → (∀ f, ρ f = 0 ↔ V.valuation f.1 < 1) ∧ ∃ W ≤ V,
    ∀ f : V, (f.1 ∈ W ↔ ρ f ∈ Q) ∧ (W.valuation f.1 = 1 ↔ Q.valuation (ρ f) = 1)

def w527639 : Prop := ∀ M : v827334, ∀ c ∈ M.w961102, w967832 (Algebra.adjoin M.F (c.1 : Set M.K)) ∧
  w903725 M.F c.2 ∧ ∀ f, f ∈ Algebra.adjoin M.F (c.1 : Set M.K) ↔ ∃ a : M.O, a ≠ 0 ∧ a • f ∈ c.1

def w999279 : Prop := ∀ M : v827334, Nonempty (w233111 M)

def w597018 : Prop := ∀ (M : v827334) (Γ : w233111 M), IsDiscreteValuationRing Γ.V ∧ v510282 M.v760515 Γ.L ∧
  (∀ f, ∃ a, Γ.V.valuation f = Γ.V.valuation (algebraMap M.F M.K a)) ∧
  (∀ a, algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range) ∧ ∀ c ∈ M.w961102, (c.1 : Set M.K) ⊆ Γ.V →
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ ∀ z : Γ.V, z.1 = c.2 → Transcendental M.v760515 (Γ.ρ z)

def w751753 : Prop := ∀ (M : v827334) (Γ : w233111 M), ∀ c ∈ M.w961102, (c.1 : Set M.K) ⊆ Γ.V →
  (∃ B : Subalgebra M.v760515 Γ.L, (B : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ c.1} ∧ w967832 B) ∧ ∃ u : Γ.V, u.1 ∈ c.1 ∧
    Γ.ρ u = 1 ∧ ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f = 0 → ∃ a ∈ maximalIdeal M.O, ∃ b ∈ c.1, u.1 * f.1 = a • b

def w927501 : Prop := ∀ (M : v827334) (Γ : w233111 M) (Q : ValuationSubring Γ.L), Over M.v760515 Q → ∃ A, w214054 Γ Q A

def w187659 : Prop := ∀ (M : v827334) (Γ Γ' : w233111 M) Q Q' A A', w214054 Γ Q A → w214054 Γ' Q' A' →
  (∀ W, w685947 W (A : Set M.K) → w685947 W (A' : Set M.K) → A = A') ∧ (A = A' → Γ.V = Γ'.V)

def v834990 : Prop := ∀ (M : v827334) (Γ : w233111 M) Q A (ψ : M.K), w214054 Γ Q A → Transcendental M.F ψ →
  (∃ t, w148481 ψ A t) ∧ ∀ t, w148481 ψ A t → Γ.V.valuation t = 1 ∧
    (∀ m, ∀ f ∈ Γ.V, f ∈ w146028 M.F ψ m → t ^ m * f ∈ A) ∧ ∀ W : ValuationSubring M.K, (A : Set M.K) ⊆ W →
      W.valuation t < 1 → (∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1) → w685947 W (A : Set M.K)

def w809827 (P : ∀ (M : v827334) (ι : Type) [Fintype ι] (Γ : ι → w233111 M) (_ : ∀ i, ValuationSubring (Γ i).L)
    (_ : ι → Subalgebra M.O M.K) (_ : M.K), Prop) : Prop := ∀ (M : v827334) (ι : Type) [Fintype ι] (Γ : ι → w233111 M) Q A ψ,
  (∀ i, w214054 (Γ i) (Q i) (A i)) → Function.Injective A → Transcendental M.F ψ → P M ι Γ Q A ψ

def v818778 : Prop := ∀ (M : v827334) (Γ : w233111 M) Q A (ψ : M.K), w214054 Γ Q A → Transcendental M.F ψ →
  (∀ b ∈ v911682 M.F ψ⁻¹, ∃ c : M.O, c ≠ 0 ∧ ∃ a ∈ A, w138053 ψ A (c • b - a)) ∧
    ∀ (a : M.K) (c : M.O) (y : M.F), c ≠ 0 → c • a ∈ A → ∃ b ∈ v911682 M.F ψ⁻¹, w138053 ψ A (b - a) ∧
      ∀ P : ValuationSubring M.K, Over M.F P → ¬ (A : Set M.K) ⊆ P → ψ ∉ P → ψ * (b - algebraMap M.F M.K y) ∈ P

def w400208 : Prop := ∀ (M : v827334) (Γ Γ' : w233111 M) Q Q' A A' (ψ : M.K) (Ω : Type) [Field Ω] (χ : v911682 M.F ψ⁻¹ →+* Ω)
  (w : ValuationSubring Ω), w214054 Γ Q A → w214054 Γ' Q' A' → Transcendental M.F ψ → Function.Surjective χ →
  (∀ b, b.1 = ψ⁻¹ → χ b = 0) → (∀ b, ∀ a ∈ maximalIdeal M.O, b.1 = algebraMap M.O M.K a → w.valuation (χ b) < 1) →
  (∀ b, ∀ a ∈ A, w138053 ψ A (b.1 - a) → χ b ∈ w) → (∀ b, ∀ a ∈ A', w138053 ψ A' (b.1 - a) → χ b ∈ w) → A = A'

def w327836 : Prop := w809827 fun M ι _ _ _ A ψ => ∀ a : ι → M.K, (∀ i, ∃ c : M.O, c ≠ 0 ∧ c • a i ∈ A i) →
  ∃ b ∈ v911682 M.F ψ⁻¹, ∀ i, ∃ a' ∈ A i, w138053 ψ (A i) (b - a i - a')

def v622112 : Prop := w809827 fun M _ _ Γ Q A ψ => ∀ t : ∀ i, (Γ i).V, (∀ i, w148481 ψ (A i) (t i).1) →
  ∑ i, w479348 M.v760515 (Q i) ((Γ i).ρ (t i)) ≤ finrank M.F⟮ψ⟯ M.K

def v973028 : Prop := ∀ (M : v827334) (Γ : w233111 M) (E : Submodule M.F M.K) (N : Submodule M.O M.K),
  FiniteDimensional M.F E → (∀ f ∈ N, f ∈ E ∧ f ∈ Γ.V) → N.FG

def v208295 : Prop := ∀ (M : v827334) (Γ : w233111 M) (E : Submodule M.F M.K), FiniteDimensional M.F E →
  ∃ E' : Submodule M.v760515 Γ.L, (E' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ E} ∧ finrank M.v760515 E' = finrank M.F E

def w016602 : Prop := ∀ (M : v827334) (Γ : w233111 M) (ψ : M.K), Transcendental M.F ψ → Nonempty (v383891 Γ ψ)

def w839187 : Prop := ∀ (M : v827334) (Γ : w233111 M) (ψ : M.K) (Z : v383891 Γ ψ), Transcendental M.F ψ →
  ∑ Q ∈ Z.S, w479348 M.v760515 Q (Γ.ρ (Z.t Q)) = finrank M.F⟮ψ⟯ M.K ∧
    ∀ m, ∀ f : Γ.V, f.1 ∈ w146028 M.F ψ m → Γ.ρ f ∈ v658004 M.v760515 (fun Q => Γ.ρ (Z.t Q)) m

def w248842 : Prop := ∀ (M : v827334) (Γ Γ' : w233111 M), Γ.V = Γ'.V

def v761457 : Prop := w641546 fun O F _ _ _ _ => ∀ h : O[X], h.Monic → Irreducible (h.map (residue O)) →
  Irreducible (h.map (algebraMap O F)) ∧ ∃ (_ : IsDomain (AdjoinRoot h)) (_ : IsDiscreteValuationRing (AdjoinRoot h)),
    (maximalIdeal O).map (AdjoinRoot.of h) = maximalIdeal (AdjoinRoot h) ∧
      (PerfectField (ResidueField O) → PerfectField (ResidueField (AdjoinRoot h)))

def w388705 : Prop := ∀ (R K K' : Type) [CommRing R] [Field K] [Algebra R K] [Field K'] (h : R[X])
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K') (𝒜 : Set (Subalgebra R K × K)), h.Monic →
  (∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a))) →
  algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _) → w731189 𝒜 → w731189 ((fun c : Subalgebra R K × K =>
    (Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2))) '' 𝒜)

def w955996 : Prop := ∀ (M : v827334) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) → ∃ (M' : v827334)
  (e : AdjoinRoot h ≃+* M'.O) (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K),
    (∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) = i (AdjoinRoot.of _ (algebraMap M.O M.K a))) ∧
    algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _) ∧ ∀ c ∈ M.w961102,
      (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2)) ∈ M'.w961102

def w004435 : Prop := ∀ (M : v827334) (Γ : w233111 M) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) →
  ∃ (K' : Type) (_ : Field K') (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* K'), ∀ W W' : ValuationSubring K',
    (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) → (∀ f, i (AdjoinRoot.of _ f) ∈ W' ↔ f ∈ Γ.V) → W = W'

def w047866 : Prop := ∀ (M : v827334) (Γ : w233111 M), w199692 M.v760515 Γ.L

def w723644 : Prop := ∀ (M : v827334) (Γ : w233111 M) (z : Γ.V), ∀ c ∈ M.w961102, (c.1 : Set M.K) ⊆ Γ.V → z.1 = c.2 →
  ∃ δ : Derivation M.F M.K M.K, δ z.1 = 1 ∧ (∀ f, D M.F M.K f = δ f • D M.F M.K z.1) ∧
    (∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P) ∧ D M.v760515 Γ.L (Γ.ρ z) ≠ 0 ∧
      ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧ D M.v760515 Γ.L (Γ.ρ f) = Γ.ρ f' • D M.v760515 Γ.L (Γ.ρ z)

def w447719 : Prop := ∀ (M : v827334) (Γ : w233111 M) (s z : Γ.V),
  s.1 • D M.F M.K z.1 ∈ w097822 M.F M.K → Γ.ρ s • D M.v760515 Γ.L (Γ.ρ z) ∈ w097822 M.v760515 Γ.L

def w881224 : Prop := ∀ (M : v827334) (Γ : w233111 M) g g', w782387 M.F M.K g → w782387 M.v760515 Γ.L g' → g ≤ g'

def w746031 : Prop := ∀ (M : v827334) (Γ : w233111 M) g, w782387 M.F M.K g → w782387 M.v760515 Γ.L g ∧
  ∃ φ : Γ.V, Transcendental M.v760515 (Γ.ρ φ) ∧ finrank M.v760515⟮Γ.ρ φ⟯ Γ.L = finrank M.F⟮φ.1⟯ M.K

def w298745 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : F),
    a ∈ (l.valuation F).valuationSubring ↔ NumberField.FinitePlace.mk l a ≤ 1

def w781595 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (w : NumberField.FinitePlace F)
  (O : ValuationSubring F) (𝒜 : Set (Subalgebra O K × K)) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (IsDiscreteValuationRing O ∧ Finite (ResidueField O)) ∧ (w731189 𝒜 → w782387 F K g → w130293 K g w.1)

def w657951 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (w : NumberField.FinitePlace F) (O : ValuationSubring F) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) → w782387 F K g →
  w130293 K g w.1 → ∃ φ : K, Transcendental F φ ∧ ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth O (v911682 O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

end w439130.w285463
