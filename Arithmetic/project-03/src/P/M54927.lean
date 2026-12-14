module
public import P.M11876
public import P.M44847
public import P.M83127

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain Module w563048.V w655421

structure w652785 {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : HeightOneSpectrum (𝓞 F)) : Type 1 where
  w116844 : Type
  w525114 : Type
  [w316249 : Field w116844]
  [w602401 : Field w525114]
  [algebra : Algebra w116844 w525114]
  [isAlgClosed : IsAlgClosed w116844]
  [fn : w523590 w116844 w525114]
  reduction : v760493 k L w116844 w525114
  liesOver : reduction.v367619 l
  good : reduction.w920838 K
  coord : K
  isPrimitive : reduction.v967289 (algebraMap K L coord)

attribute [instance] w652785.w316249 w652785.w602401 w652785.algebra w652785.isAlgClosed w652785.fn

def w652785.v922057 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
    [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
    {l : HeightOneSpectrum (𝓞 F)} (r : w652785 K k L l) (x : K) (n : ℕ) : Submodule (𝓞 F) K where
  carrier := {h | r.reduction.w966935 F x r.coord n h}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by rw [add_div, map_add]; exact add_mem h.2 h'.2⟩
  smul_mem' := fun a h hh => by
    rw [← algebraMap_smul F a]
    refine ⟨Submodule.smul_mem _ _ hh.1, ?_⟩
    rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem ((r.liesOver _).2 (l.valuation_le_one a)) hh.2

structure w194980 (g d : ℕ) : Type 1 where
  F : Type
  K : Type
  L : Type
  [w241835 : Field F]
  [numberField : NumberField F]
  [w087953 : Field K]
  [w747734 : Field L]
  [w013707 : Algebra F K]
  [w626235 : Algebra F L]
  [w053451 : Algebra K L]
  [w930627 : Algebra (AlgebraicClosure F) L]
  [w916954 : IsScalarTower F K L]
  [w793813 : IsScalarTower F (AlgebraicClosure F) L]
  [isPushout : Algebra.IsPushout F K (AlgebraicClosure F) L]
  [fn : w523590 (AlgebraicClosure F) L]
  finrank_eq : finrank ℚ F = d
  w858492 : w236986 (AlgebraicClosure F) L = g
  x : K
  transcendental : Transcendental F x
  S : Finset (HeightOneSpectrum (𝓞 F))
  place : ∀ l ∉ S, w652785 K (AlgebraicClosure F) L l

attribute [instance] w194980.w241835 w194980.numberField w194980.w087953 w194980.w747734 w194980.w013707 w194980.w626235
  w194980.w053451 w194980.w930627 w194980.w916954 w194980.w793813 w194980.isPushout w194980.fn

abbrev w738265 (g d : ℕ) : ℕ := (d + 1) * (7 * (g - 1))

namespace w194980

variable {g d : ℕ} (X : w194980 g d)

abbrev v911682 : Type := AlgebraicClosure X.F

abbrev w404988 (n : ℕ) : Submodule X.F X.K := v124024 X.F X.v911682 X.L X.x n

abbrev v922057 (l : HeightOneSpectrum (𝓞 X.F)) (hl : l ∉ X.S) (n : ℕ) : Submodule (𝓞 X.F) X.K :=
  (X.place l hl).v922057 X.x n

abbrev size : ℝ := w969218 X.F X.S

def w848576 (c : ℕ) : Prop := ∀ l ∉ X.S, ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 X.F) ∉ l.asIdeal

structure v047965 (J : ℝ) (e : Fin (w738265 g d) → X.K) : Prop where
  span_eq : Submodule.span X.F (Set.range e) = X.w404988 4
  w520374 : w839453 X.F (8 * g - 8) e J

structure v162710 (J : ℝ) (e : Fin (w738265 g d) → X.K) : Prop extends X.v047965 J e where
  w867077 : ∀ l (hl : l ∉ X.S), w023397 l e = X.v922057 l hl 4

def v377743 (B : ℝ) : Prop :=
  ∃ (Λ Λ' : Submodule (𝓞 X.F) X.K) (N N' : InfinitePlace X.F → X.K → ℝ) (n' : ℕ)
    (f : Fin (7 * (g - 1)) → X.K) (lam : Fin (7 * (g - 1)) → ℝ) (f' : Fin n' → X.K) (w952561 : Fin n' → ℝ),
    w707386 (X.w404988 4) Λ N (Real.exp B) f lam ∧
    w707386 (X.w404988 (4 * (8 * g - 8))) Λ' N' (Real.exp B) f' w952561 ∧
    (∀ l (hl : l ∉ X.S), Λ ≤ X.v922057 l hl 4 ∧
      ∀ s ∈ X.v922057 l hl 4, ∃ a : 𝓞 X.F, a ∉ l.asIdeal ∧ a • s ∈ Λ) ∧
    (∀ s : Fin (8 * g - 8) → X.K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') ∧
    (∀ v, ∀ s ∈ X.w404988 4, 0 ≤ N v s) ∧
    (∀ v (s : Fin (8 * g - 8) → X.K), (∀ i, s i ∈ X.w404988 4) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i)) ∧
    (∀ a, lam a ≤ Real.exp B) ∧ ∀ a, Real.exp (-B) ≤ w952561 a

end w194980

def v105787 : Prop :=
  ∀ g d : ℕ, 2 ≤ g → ∀ δ > (0 : ℝ), ∃ c : ℕ, ∃ ρ > (0 : ℝ), ∀ X : w194980 g d, X.w848576 c →
    ∀ (J : ℝ) (e : Fin (w738265 g d) → X.K), X.v162710 J e → X.size ≤ ρ * J → X.v377743 (δ * J)

end w439130.w250134
