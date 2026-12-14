import Mathlib

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev v864631 := AlgebraicClosure ℚ

abbrev w186652 := IntermediateField ℚ v864631

structure w864268 (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : w186652} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev w756521 (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def v080867 {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace w864268

abbrev v294081 {F : Type} [Field F] (A : w864268 F) (i : F →+* R) : Type :=
  Over.mk (w756521 i) ⟶ A.X

variable (A : w864268 K)

noncomputable def v931964 : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def w966096 [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ G : Grp (Over _), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (A.toGrp ≅
      (Over.pullback (w756521 (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def w493940 (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : v864631 →+* PadicAlgCl p)
  (s : v864631 ≃ₐ[K] v864631) (n : ℕ) (P : A.v294081 (algebraMap K v864631)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) →
    (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → w756521 (s : v864631 →+* v864631) ≫ P.left = P.left

def w085875 [NumberField K] (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.v931964 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.w966096 w

structure w874488 (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  w614925 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    v080867 P _ (ratio j k) = v080867 P _ (ratio j i) * v080867 P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.v294081 e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → v080867 P.left (domain j) s = p.eval₂ e fun i =>
      v080867 P.left _ (ratio j i)

def w874488.w806029 {A : w864268 K} (c : A.w874488 m)
    (P : A.v294081 (algebraMap K v864631))
    (y : Fin m → v864631) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * v080867 P.left _ (c.ratio j i)

def w848504 (o : Fin m → v864631) (Z : Set (Fin m → v864631)) : Prop :=
  ∃ c : A.w874488 m, c.w806029 1 o ∧ ∀ y, (∃ P, c.w806029 P y) ↔ y ≠ 0 ∧ y ∈ Z

def w248542 (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.v931964 → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.v294081 σ)) (U : _) (t : Fin A.v931964 → Γ(A.X.left, U)), u.ker = Λ ∧
    Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => v080867 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => v080867 (u z).toMul.left U (t i))
      (ContinuousLinearMap.id ℂ _) 0

end w864268

def w137641 (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def v610481 (Ω : w137641 g) : Set (Fin g → ℂ) :=
  .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def w957564 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : w137641 h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ v610481 Ω) ∧ ∀ z ∈ v610481 Ω,
    Q *ᵥ z ∈ Λ

def v665085 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : w137641 g) (k : ℕ) : Prop :=
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ v610481 Ω) ∧ ∀ z ∈ v610481 Ω, k • N *ᵥ z ∈ Λ

noncomputable def w252331 (Ω : w137641 g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def w202907 (Ω : w137641 g) (D : ℕ) (H : ℝ) : Prop :=
  ∃ (L : w186652) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), w252331 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def v849713 (c : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.w966096 w) → A.w248542 σ Λ → k ≠ 0 → let D := c (A.v931964, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : w137641 (8 * A.v931964), w957564 Λ Ω ∧ w202907 Ω D H) ∧ ∀ Ω, v665085 Λ Ω k →
      w202907 Ω D H

def v502029 (t : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (F : Type) [Field F] [NumberField F] (A : w864268 F),
  topologicalKrullDim A.X.left ≤ g → finrank ℚ F ≤ d →
    {P : A.v294081 (RingHom.id F) | IsOfFinOrder P}.encard ≤ t g d

def v028199 (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ b n (K : w186652) [NumberField K], finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
  ∃ l : List (w864268 K), l.length ≤ H b n ∧
    ∀ A : w864268 K, A.w085875 b n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev v107705 (X : Type) := List X × List (List (X × List ℕ))

def w807485 {X : Type} (v : X → v864631) (x : v107705 X) (A : w864268 K) : Prop :=
  A.w848504 (x.1.map v).get
  {y | ∀ Q ∈ x.2, (Q.map fun t => v t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def w839453 (β : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, β i * β j = ∑ k, T i k j • β k

abbrev w552050 :=
  ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (v107705 (Fin n → ℚ))

def w901698 (Φ : w552050) : Prop :=
  ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (v107705 (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def v954533 (Φ : w552050) (Q : ∀ {X : Type}, (X → Prop) → Prop) : Prop :=
  ∀ (K : w186652) [NumberField K] n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, w839453 β T → δ ≠ 0 →
    (∀ x ∈ Φ T (β.equivFun δ) b, ∃ A : w864268 K, A.w085875 b δ ∧
      w807485 (β.equivFun.symm ·) x A) ∧
      ∀ A : w864268 K, A.w085875 b δ → Q fun x => x ∈ Φ T (β.equivFun δ) b ∧
        w807485 (β.equivFun.symm ·) x A

def w570397 (K : w186652) : Prop := (∃ n β T, w839453 (K := K) (n := n) β T) ∧
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def w723080 [NumberField K] (A : w864268 K) : Prop :=
  topologicalKrullDim A.X.left = A.v931964 ∧
  (∀ w, A.w966096 w ↔ A.w493940 w) ∧ {w | ¬ A.w966096 w}.Finite ∧ (∀ σ, ∃ Λ, A.w248542 σ Λ) ∧
    ∀ B : w864268 K, (∀ m o (Z : Set (Fin m → _)), A.w848504 o Z →
      (B.w848504 o Z ↔ Nonempty (A.toGrp ≅ B.toGrp))) ∧
      ∀ b δ, (A.toGrp ≅ B.toGrp) → A.w085875 b δ → B.w085875 b δ

def w307725 (g : ℕ) (P : ∀ {K : w186652} [NumberField K], w864268 K → Prop) : Prop :=
  ∃ (K : w186652) (_ : NumberField K) (A : w864268 K), A.v931964 = g ∧ P A

def w731238 : Prop :=
  (∀ (K : w186652) [NumberField K], w570397 K ∧ ∀ A : w864268 K, w723080 A) ∧
  (∀ (F : Type) [Field F] (A : w864268 F), ∃ g : ℕ, topologicalKrullDim A.X.left = g) ∧
  ∀ g, (∀ Ω : w137641 g, w252331 Ω ≠ 0) ∧ (w307725 g fun A => ∃ σ Λ Ω, A.w248542 σ Λ ∧
    v665085 Λ Ω 1) ∧
    (w307725 (g + 1) fun A => ∃ w, ¬ A.w966096 w) ∧
      ∀ n : ℕ, n ≠ 0 → w307725 g fun A => {P : A.v294081 (RingHom.id _) | P ^ n = 1}.encard =
        (n ^ (2 * g) : ℕ)

end w630365
