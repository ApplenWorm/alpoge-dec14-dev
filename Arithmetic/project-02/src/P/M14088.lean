import P.M86554

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable (L Ω : Type) {K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def v115716 (D : v445937 K) (V : ValuationSubring K) : V.ValueGroup := V.valuation (Classical.epsilon (v893965 D V))

def w694117 (D D' : v445937 K) : Prop := ∀ V, Over L Ω V → v115716 D V = v115716 D' V

def w900565 (D D' : v445937 K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → v115716 D V = V.valuation s * v115716 D' V

def w534867 (S : Finset F) : Prop := ∃ s ∈ S, s ≠ 0

abbrev w078915 (σ : Type) := MonomialOrder.{0, 0} σ

section Lattice

variable {W σ : Type} [AddCommGroup W] [Module K W]

def v509008 (V : ValuationSubring K) (γ : V.ValueGroup) (G : Set W) : AddSubgroup W :=
  .closure {w | ∃ c : K, ∃ g ∈ G, V.valuation c ≤ γ ∧ w = c • g}

def v155653 (G : Finset W) (A : Submodule K W) (w : W) (M : v445937 K) : Prop := w ∉ A ∧ ∀ V, Over L Ω V → ∀ a : K,
  (∃ z ∈ A, a • w + z ∈ v509008 V 1 (G : Set W)) ↔ V.valuation a ≤ v115716 M V

def w790937 (o : w078915 σ) (i j : σ) : Prop := Finsupp.single i 1 ≺[o] Finsupp.single j 1

def v887503 (o : w078915 σ) (G : Finset W) (e : Basis σ K W) (M : σ → v445937 K) : Prop :=
  ∀ i, v155653 L Ω G (.span K (e '' {j | w790937 o j i})) (e i) (M i)

structure w056596 (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) (G : Finset W) (D : v445937 K) (c : Submodule K W → v445937 K)
    (ch : Submodule K W → ℝ) : Prop where
  span : Submodule.span K (G : Set W) = ⊤
  bot : c ⊥ = 0 ∧ ch ⊥ = 0
  step : ∀ A w M, v155653 L Ω G A w M →
    w900565 L Ω (c (A ⊔ K ∙ w) - c A) (M - D) ∧ ch (A ⊔ K ∙ w) - ch A = B (M - D) (M - D)

def v957874 (e : Basis σ K W) : W →ₗ[K] MvPolynomial σ K := e.constr K X

def v735472 (G : Finset W) (e : Basis σ K W) (m : ℕ) (D : v445937 K) (V : ValuationSubring K) (φ : MvPolynomial σ K) : Prop :=
  φ ∈ v509008 V (v115716 D V) ((v957874 e '' (G : Set W)) ^ m)

def mono [Fintype σ] (M : σ → v445937 K) (α : σ →₀ ℕ) : v445937 K := ∑ i, (α i : ℚ) • M i

def w795810 [Fintype σ] (o : w078915 σ) (m : ℕ) (I : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ I, ∑ i, α i = m ∧ ∀ β : σ →₀ ℕ, ∑ i, β i = m → β ≺[o] α → β ∈ I

end Lattice

variable (K) in
def v510590 [Algebra F K] (S : Finset F) : v445937 K := v500975 (algebraMap F K ∘ fun s : S => (s : F))

variable (K) in
def w709880 [Algebra F K] (l : List F) : v445937 K := (l.map fun u => v510590 K {1, u}).sum

def w345138 [Algebra Ω F] (l : List F) : Prop := ∀ u ∈ l, ∀ c : Ω, u ≠ algebraMap Ω F c

def w638417 {W σ : Type} [AddCommGroup W] [Module K W] [Algebra F K] (o : w078915 σ) (G : Finset W)
    (e : Basis σ K W) (M : σ → v445937 K) (E : v445937 K) (H : σ → Finset (σ →₀ F)) : Prop := ∀ i,
  (∀ h ∈ H i, (∀ j, w790937 o i j → h j = 0) ∧ ∀ V, Over L Ω V →
    h.sum (fun j a => algebraMap F K a • e j) ∈ v509008 V (v115716 E V) (G : Set W)) ∧
  w534867 ((H i).image (· i)) ∧ w694117 L Ω (v510590 K ((H i).image (· i))) (M i + E)

variable (F) in
def v282432 [Algebra F K] (N : v445937 K) : Prop := ∃ S T : Finset F, w534867 S ∧ w534867 T ∧ w694117 L Ω N (v510590 K S - v510590 K T)

variable (F) in
def v532100 [Algebra F K] (N : v445937 K) (V : ValuationSubring K) : Set F := {a | V.valuation (algebraMap F K a) ≤ v115716 N V}

variable {L Ω}

def w974681 (b : Valuation Ω ℝ≥0) (V : ValuationSubring K) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω K a ∈ V

variable {t : Ω} {Y : Type} [AddCommGroup Y] [Module Ω Y]

def v061018 (Λ : ValuationSubring K → Set Y) (ν : w267866 L t → Y → ℝ≥0) (U : Submodule Ω Y) : Prop :=
  w092911 ν U ∧ ∀ (b : w267866 L t) V, w974681 b.1 V → ∀ φ ∈ U, ν b φ ≤ 1 → φ ∈ Λ V

def w165908 (ν : w267866 L t → Y → ℝ≥0) (U : Submodule Ω Y) (S : Set Y) : Prop := ∀ s ∈ S, s ∈ U ∧ ∀ b, ν b s ≤ 1

variable (Ω) in
def v556251 (Λ : ValuationSubring K → Set Y) : Prop := ∀ V, 0 ∈ Λ V ∧ (∀ φ ∈ Λ V, ∀ ψ ∈ Λ V, φ + ψ ∈ Λ V) ∧
  ∀ c : Ω, algebraMap Ω K c ∈ V → ∀ φ ∈ Λ V, c • φ ∈ Λ V

def v930599 {J : Type} [Fintype J] (l : J → w267866 L t → ℝ≥0) (b : w267866 L t) (z : J → Ω) : ℝ≥0 :=
  Finset.univ.sup fun j => b.1 (z j) / l j b

def v074912 (l : w267866 L t → ℝ≥0) : Prop := (∀ b, ∃ c : Ω, c ≠ 0 ∧ b.1 c = l b) ∧ v114827 fun b => w553964 (l b)

variable [Algebra Ω F] [Algebra F K]

variable (L) in
def v897839 {ι : Type} [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) (N : ι → v445937 K) : Prop :=
  ∀ V, Over L Ω V → ∀ φ ∈ Λ V, ((∀ i, p i φ = 0) → φ = 0) ∧ ∀ i, (∀ j, i < j → p j φ = 0) → p i φ ∈ v532100 F (N i) V

variable (L Ω F) in
structure v001272 [Module F Y] {ι : Type} (Λ : v445937 K → ValuationSubring K → Set Y) (N : ι → v445937 K) : Prop where
  w118672 : ∀ D D', w694117 L Ω D D' → ∀ V, Over L Ω V → Λ D V = Λ D' V
  down : ∀ D (u : F) V φ, φ ∈ Λ (D + v510590 K {1, u}) V → u • φ ∈ Λ (D + v510590 K {1, u}) V → φ ∈ Λ D V
  up : ∀ D (u : F) V, ∀ φ ∈ Λ D V, ∀ ψ ∈ Λ D V, φ + u • ψ ∈ Λ (D + v510590 K {1, u}) V
  w582376 : ∃ (_ : LinearOrder ι) (p : ι → Y →ₗ[Ω] F), ∀ D, v897839 L (Λ D) p fun i => N i + D

variable (F) in
def v762676 {W σ : Type} [AddCommGroup W] [Module K W] (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))
    (D : v445937 K) (V : ValuationSubring K) : Set (MvPolynomial σ F) :=
  {φ | φ.support ⊆ I ∧ v735472 G e m D V (map (algebraMap F K) φ)}

@[reducible] def w891159 {σ : Type} (o : w078915 σ) (I : Finset (σ →₀ ℕ)) : LinearOrder I :=
  LinearOrder.lift' (fun α => o.toSyn α.1) fun _ _ h => Subtype.ext (o.toSyn.injective h)

variable (K) in
def w499190 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : v445937 K :=
  v510590 K S₀ + mono (fun j => v510590 K (S j)) α

def v347419 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : Finset F := S₀ * ∏ j, S j ^ α j

variable (Ω) in
def w269440 (S : Finset F) : v211053 Ω F := w574403 Ω fun s : S => (s : F)

variable (L) in
def v468098 (S : Finset F) (a : F) (Z : Finset (w877358 Ω F)) : Prop := a ≠ 0 ∧
  (∃ l : S → L, a = ∑ s : S, w220534 Ω (l s) * (s : F)) ∧ v964276 Ω a + w269440 Ω S = ∑ P ∈ Z, Finsupp.single P 1

variable (Ω) in
def w386538 (S₀ S : Finset F) : Prop := w534867 S₀ ∧ w534867 S ∧ Submodule.span Ω (S₀ : Set F) = w169090 Ω (w269440 Ω S₀) ∧
  0 < (w269440 Ω S).v957260 ∧ 2 * (w236986 Ω F : ℤ) + (w269440 Ω S).v957260 ≤ (w269440 Ω S₀).v957260

variable (t) (y : F) (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ)

variable (Ω) in
def v580090 (N N' : v445937 K) : ℝ := finrank Ω⟮y⟯ F * B N N'

def v153280 (N : v445937 K) : ℝ := v580090 Ω y B (v892529 K t) N + 1 - w236986 Ω F

variable (L)

def v010796 (N : v445937 K) : Prop := v282432 L Ω F N ∧ 2 * (w236986 Ω F : ℝ) ≤ v580090 Ω y B (v892529 K t) N

def v753664 {ι : Type} [Fintype ι] (Λ : ValuationSubring K → Set Y) (N : ι → v445937 K) (a : ℝ) : Prop :=
  ∃ (ν : w267866 L t → Y → ℝ≥0) (U : Submodule Ω Y), v061018 Λ ν U ∧ (finrank Ω U : ℝ) = ∑ i, v153280 t y B (N i) ∧
    ∑ i, v580090 Ω y B (N i) (N i) / 2 - a ≤ w180682 ν U

variable {L t}

structure Loc (E : v445937 K → v211053 Ω F) (l : v445937 K → w877358 Ω F → w267866 L t → ℝ≥0) : Prop where
  add : ∀ N N' N'', v282432 L Ω F N → v282432 L Ω F N' → w694117 L Ω N'' (N + N') → E N'' = E N + E N' ∧ l N'' = l N * l N'
  cl : ∀ S, w534867 S → E (v510590 K S) = w269440 Ω S ∧ ∀ P b, l (v510590 K S) P b = v807956 (fun s : S => (s : F)) P b.1
  size : ∀ N, v282432 L Ω F N → ∀ P, v074912 (l N P)
  deg : ∀ N, v282432 L Ω F N → v580090 Ω y B (v892529 K t) N = (E N).v957260
  val : ∀ N, v282432 L Ω F N → ∀ (b : w267866 L t) a, (∀ V, w974681 b.1 V → a ∈ v532100 F N V) →
    a ∈ w169090 Ω (E N) ∧ ∀ P, b.1 (P.val (a * P.v901826 ^ E N P)) ≤ l N P b

def Base : Prop := w325526 ∧ w900823

def w106247 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → p L Ω t

def w505218 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K →
    (v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  w429653 fun L Ω K _ _ _ _ _ t x => ∀ B, w706670 L t x B → p L Ω K t x B

def w843312 (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → F → (v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  w505218 fun L Ω K _ _ _ _ _ t x B => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [w030724 Ω F] (y : F), algebraMap F K y = x → p L Ω K F t y B

end w439130.w893729.w657597
