module
public import P.M10593

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField MvPolynomial

def w272833 : Prop := ∀ (S : w192698) (m : ℕ), m ≠ 0 → {p : S.G.v294081 S.E | m • p = 0}.Finite

def w366495 : Prop :=
  ∀ (S : w192698) (H : AddSubgroup (S.G.v294081 S.E)), (∀ p : S.G.v294081 S.E, S.w785189 H p → p ∈ H) →
    ∃ H₀, S.w448409 H₀ H

def w595768 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    S.v129616 P → (∀ p : S.G.v294081 S.E, S.w785189 (S.w885065 P) p → p ∈ S.w885065 P) ∧
      ∀ (A : Set (S.G.v294081 S.E)) (U : Finset (S.G.v294081 S.E)), S.w486858 P A → (∀ u ∈ U, u ∉ S.w885065 P) →
        S.w486858 P {p ∈ A | ∀ u ∈ U, p + u ∉ S.w213036 P}

def w670128 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.v294081 K)
    (δ : S.G.v294081 L), S.v129616 P → S.w788159 P δ → ∀ c ∈ S.w213036 δ, ∀ c' ∈ S.w213036 δ, c - c' ∈ S.w885065 P

def w578328 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.v294081 K)
    (δ : S.G.v294081 L), S.v129616 P → S.w785189 (S.w885065 P) δ → S.w788159 P δ

def w364027 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧
      (∀ τ ∈ F.fixingSubgroup, ∀ p, p ∈ S.w213036 P ↔ S.v089970 τ p ∈ S.w213036 P) ∧
      ∀ A A' : Set (S.G.v294081 S.E), S.w785189 A P → (∀ p ∈ A, ∃ τ ∈ F.fixingSubgroup, S.v089970 τ p ∈ A') →
        S.w785189 A' P

def w111525 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    S.v129616 P → ∀ S₀ G₀, S.w448409 S₀ (S.w885065 P) → S.w448409 G₀ ⊤ →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.w402805 o e → (0 : S.G.v294081 S.E).v753664 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), n ≠ 0 ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ p ∈ G₀, ∀ x, p.v753664 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.v294081 S.E, p'.v753664 (fun l => eval x (f l)) ∧
        p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).v753664 y → y o = 1 → eval y (f o) ≠ 0 → p'.v753664 fun l => eval y (f l)

def w047818 : Prop := w626593 → w178686 → v811615 → w670128 → w578328 → w111525

def w785084 : Prop :=
  ∀ (S : w192698) (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (n p : ℕ) (η : Fin n → S.G.v294081 L) (lam : Fin p → Fin S.ω.g → S.E),
    let w := fun (D : Derivation S.E L L) (i : Fin n × Fin p) => ∑ a, lam i.2 a • S.w911943 D (η i.1) a
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin n × Fin p → S.E,
        (∀ v : Fin n × Fin p → S.E, (∃ D, w D = fun i => algebraMap S.E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L),
          (∀ j, IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (t j) ∧
            IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j)

def w360064 : Prop :=
  ∀ (S : w192698) (I : Type) (𝒰 : Ultrafilter I), ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (g : (I → S.E) →ₐ[S.E] L) (γ : (I → S.G.v294081 S.E) →+ S.G.v294081 L),
    Function.Surjective g ∧ (∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) ∧
    (∀ (t : I → S.G.v294081 S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).v753664 (x i)) →
      (γ t).v753664 fun l => g fun i => x i l) ∧
    (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.w213036 (γ t)) ∧
    ∀ σ : S.E ≃ₐ[S.k] S.E, ∃ s : L ≃ₐ[S.k] L, (∀ a, s (g a) = g fun i => σ (a i)) ∧
      ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.v089970 σ (t i)

def w541392 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∃ j : ℕ, j ≠ 0 ∧
      ∀ T : Submodule E (n → E), (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T

def w808279 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    S.v129616 P → ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧ ∀ σ ∈ F.fixingSubgroup,
      ∀ Φ : Polynomial ℤ, Φ ≠ 0 → ∀ A, S.w486858 P A → (∀ t ∈ A, Polynomial.aeval (S.v089970 σ) Φ t ∈ S.w885065 P) →
        ∃ (j : ℕ) (c : S.G.v294081 S.E), j ≠ 0 ∧ S.w486858 P {t ∈ A | (S.v089970 σ ^ j) t - t - c ∈ S.w885065 P}

def w320174 : Prop :=
  w364027 → w670128 → w578328 → w785084 → w360064 → w541392 → w808279

def w650512 (R : ℕ) : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    S.v129616 P → ∀ S₀ ≤ S.w885065 P, v140306 S₀ → ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F →
    ∀ (T : Finset S.E) (A : Set (S.G.v294081 S.E)), S.w486858 P A →
      (∀ x ∈ A, (∀ τ ∈ F.fixingSubgroup, S.v089970 τ (R • x) - R • x ∈ S₀) ∧
        ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.Integral O (R • x)) → S.w788159 P P

def w404762 : Prop :=
  w626593 → w314449 → w100789 → w236459 → w364027 → w650512 1

def w052364 : Prop := w650512 1 → ∀ R, R ≠ 0 → w650512 R

end w387988.w430892
