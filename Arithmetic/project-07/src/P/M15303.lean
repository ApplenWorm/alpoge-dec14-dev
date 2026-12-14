module
public import P.M59023
public import P.M78596
public import P.M38282
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w530595
open NumberField Height Real Module Polynomial IsDedekindDomain IntermediateField w439130.V.w618655 w439130.w642147
  w439130.w203918 w387988.w233111 w387988.w897473 w387988.w054764

def w254265 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def w798334 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ w254265 I x) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def v686540 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ exp h

def v915932 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0

def v820467 {σ : Type} (I : Set (MvPolynomial σ ℤ)) : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (u : σ → Ω), v915932 I u → ∀ a ∈ Algebra.adjoin ℚ (Set.range u), ∀ b ∈ Algebra.adjoin ℚ (Set.range u),
    ¬ AlgebraicIndependent ℚ ![a, b]

def w518818 : Prop := ∀ (n m : ℕ) (I : Set (MvPolynomial (Fin m) ℚ)), (∀ F ∈ I, F.totalDegree ≤ n) →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 → ∃ (I' : Set (MvPolynomial (Fin m) ℤ)) (h : ℝ),
    0 ≤ h ∧ (∀ f ∈ I', v686540 n h f) ∧ v820467 I' ∧
      ∀ x : Fin m → ℤ, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) → v915932 I' x

variable (G : ℕ → ℕ)

def w530654 : Prop := ∀ (g m : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)), m ≤ g → 0 ≤ h →
  (∀ f ∈ I, v686540 g h f) → (∃ f ∈ I, f ≠ 0) → ∃ (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ)
    (I' : Set (MvPolynomial (Fin m) ℤ)), (∀ i, c i ≤ g) ∧ a ≠ 0 ∧ F.leadingCoeff = MvPolynomial.C a ∧ F.natDegree ≤ g ∧
      (∀ j, v686540 g (h + G g) (F.coeff j)) ∧ (∀ f ∈ I', v686540 (G g) (G g * (1 + h)) f) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω),
        (∀ t, v915932 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) →
          v915932 I' u ∧ F.eval₂ (MvPolynomial.aeval u).toRingHom t = 0) ∧
        (IsAlgClosed Ω → v915932 I' u → ∃ t, v915932 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω))

def w769429 (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ log |(discr F : ℝ)| ≤ J

def w830581 : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ g →
  0 ≤ h → (∀ f ∈ I, v686540 g h f) → (∃ u : σ → AlgebraicClosure ℚ, v915932 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), w769429 (G g) (G g * (1 + h)) F ∧ v915932 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)

def w333054 (n : ℕ) (J : ℝ) {ι : Type} (T : Finset (ι → ℤ)) : Prop := (T.card : ℝ) ≤ G n * exp (J / (n + 1)) ∨
  ∃ (p : ι → ℚ[X]) (T' : Finset (ι → ℤ)), T' ⊆ T ∧ T.card ≤ G n * T'.card ∧ (∀ i, (p i).natDegree ≤ G n) ∧
    ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i

def w756211 (P : ℚ[X][X]) (J : ℝ) (T : Finset (Fin 2 → ℤ)) : Prop :=
  ∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ exp J) ∧ P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0

def w933999 : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic → w027929 P n →
  w756211 P J T → w333054 G n J T

def w011527 : Prop := ∀ (n m : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)) (T : Finset (Fin (m + 1) → ℤ)),
  m ≤ n → 1 ≤ J → 0 ≤ h → (∀ f ∈ I, v686540 n h f) → v820467 I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ v915932 I x) →
    w333054 G n J T

section Data
variable {k : Type} [Field k] (S : k → Prop) (d n : ℕ)

def w868847 (A : k[X][X]) (B : k[X]) : Prop := A.natDegree < d ∧ (∀ i, (A.coeff i).natDegree ≤ n) ∧ B ≠ 0 ∧
  B.natDegree ≤ n ∧ (∀ i j, S ((A.coeff i).coeff j)) ∧ ∀ j, S (B.coeff j)

def v080867 (A : k[X][X]) (B : k[X]) (z : Fin 2 → ℤ) : k := A.evalEval (z 0 : k) (z 1 : k) / B.eval (z 0 : k)

def w993515 (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A : k[X][X]) (B p r : k[X]) (α β : k) (E : Finset ℤ),
  w868847 S d n A B ∧ (∀ c, A ≠ C (C c * B)) ∧ α ≠ β ∧ p.eval α ≠ 0 ∧ p.eval β ≠ 0 ∧ p.natDegree ≤ n ∧
    r.natDegree ≤ n ∧ S α ∧ S β ∧ (∀ j, S (p.coeff j) ∧ S (r.coeff j)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E →
      B.eval (z 0 : k) ≠ 0 ∧ z 0 * (v080867 A B z - α) * (v080867 A B z - β) * r.eval (v080867 A B z) = p.eval (v080867 A B z)

def w662390 (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℤ),
  w868847 S d n A B ∧ w868847 S d n A' B ∧ (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧
    E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧ v080867 A' B z ^ 2 = ∏ a, (v080867 A B z - e a)
end Data

def w092549 (P : ℚ[X][X]) (n : ℕ) : Prop := ∃ (A : ℚ[X][X]) (B p q : ℚ[X]), B ≠ 0 ∧ B.natDegree ≤ n ∧
  0 < p.natDegree ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω),
    aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y

section Functions
variable {K : Type} [Field K] [Algebra ℚ K]

def w240716 (ι : K →ₐ[ℚ] LaurentSeries ℚ) (j : ℕ) (f : K) : Prop := -(j : ℤ) ≤ (ι f).order ∧
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ ∀ u, u ∈ O ↔ 0 ≤ (ι u).order

def w863326 (ι : K →ₐ[ℚ] LaurentSeries ℚ) (x y : K) (x₀ y₀ : ℚ) : Prop :=
  ι (x - algebraMap ℚ K x₀) = HahnSeries.single 1 1 ∧ 0 < (ι (y - algebraMap ℚ K y₀)).orderTop ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → O.valuation (x - algebraMap ℚ K x₀) < 1 →
      O.valuation (y - algebraMap ℚ K y₀) < 1 → ∀ u, u ∈ O ↔ 0 ≤ (ι u).order
end Functions

def w152914 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ), P.Monic →
  w887255 P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    w030724 ℚ K ∧ ∃ ι : K →ₐ[ℚ] LaurentSeries ℚ, w863326 ι x y x₀ y₀

def w910153 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ)
  (ι : K →ₐ[ℚ] LaurentSeries ℚ), P.Monic → w887255 P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    w030724 ℚ K → w863326 ι x y x₀ y₀ → ∀ j : ℕ, ∃ V : Submodule ℚ K, j + 1 ≤ finrank ℚ V + w236986 ℚ K ∧
      ∀ f ∈ V, w240716 ι j f

def w583915 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ), w030724 ℚ K →
  (∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ finrank ℚ V ∧ ∀ f ∈ V, w240716 ι j f) →
    (∃ s, w240716 ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤) ∨ ∃ (u v : K) (c : ℚ[X]), w240716 ι 2 u ∧ w240716 ι 3 v ∧
      (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def w172633 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y f : K) (n : ℕ), P.Monic →
  w887255 P x y → w030724 ℚ K → w027929 P n → (∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) → ∃ (A : ℚ[X][X]) (B : ℚ[X]),
      w868847 (fun _ => True) P.natDegree ((n + 2) ^ 3) A B ∧ aeval x B * f = aevalAeval x y A

def w557523 (Q : ∀ (K : Type) [Field K] [Algebra ℚ K], (K →ₐ[ℚ] LaurentSeries ℚ) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (ι : K →ₐ[ℚ] LaurentSeries ℚ) (n : ℕ)
    (J : ℝ) (T : Finset (Fin 2 → ℤ)), P.Monic → w887255 P x y → w030724 ℚ K → w027929 P n → w863326 ι x y x₀ y₀ →
      w756211 P J T → Q K ι → w092549 P ((n + 2) ^ 4) ∨
        w993515 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T ∨
          w662390 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def w964732 : Prop := w172633 → w557523 fun _ _ _ ι => ∃ s, w240716 ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤

def w093950 : Prop := w172633 → w557523 fun K _ _ ι => ∃ (u v : K) (c : ℚ[X]), w240716 ι 2 u ∧
  w240716 ι 3 v ∧ (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def w023300 (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (d n : ℕ) (J : ℝ) (T : Finset (Fin 2 → ℤ)), d ≤ n → 1 ≤ J → (∀ z ∈ T, ∀ i, |(z i : ℝ)| ≤ exp J) →
    D (k := AlgebraicClosure ℚ) (fun _ => True) d n T → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      w769429 (G n) (G n * J) F ∧ D (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def w797994 : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic →
  w027929 P n → w756211 P J T → w092549 P n → w333054 G n J T

def w957346 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → w027929 P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0}.encard ≤
      (16 * n ^ 3 : ℕ)

def w360184 {L : Type} [Field L] [NumberField L] {n : ℕ} (z : Fin n → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ j, w698702 v (z j) ≠ 0}

def w013893 : Prop := ∀ (k n g : ℕ) (J θ : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (w : InfinitePlace L) (x₀ : L) (X : Finset L), k ≤ n → w769429 n J L → (n + 4) ^ 2 ≤ g → 1 ≤ J →
    0 < θ → θ ≤ 1 → w065634 ρ → (∀ j, logHeight₁ (ρ j) ≤ J) → (∀ j, logHeight₁ (z j) ≤ J) → logHeight₁ x₀ ≤ J →
    w941099 ρ x₀ ≠ 0 → (∀ x ∈ X, w941099 ρ x ≠ 0 ∧ x ≠ x₀ ∧ logHeight₁ x ≤ J ∧
      ∀ a, w (x - x₀) ≤ θ * w (x - v852754 ρ a)) → G g < X.card → ∃ x ∈ X, w937487 ρ x - log θ ≤
        w341241 (w600003 ρ x \ (w544684 ρ ∪ w600003 ρ x₀ ∪ w360184 z)) + (n + 4) ^ 3 * J / g + G g

def v174840 : Prop := ∀ (α : Type) (T : Finset α) (f : α → ℂ) (R θ : ℝ) (M : ℕ), 1 ≤ R → 0 < θ → θ ≤ 1 →
  (∀ a ∈ T, f a ≠ 0 ∧ |log ‖f a‖| ≤ R) → (∀ T' ⊆ T, (∀ a ∈ T', ∀ b ∈ T', ‖f a - f b‖ ≤ θ * ‖f a‖) → T'.card ≤ M) →
    (T.card : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * M

def w878718 : Prop := ∀ (k n : ℕ) (J : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (X : Finset L), k ≤ n → w769429 n J L → 1 ≤ J → w065634 ρ → (∀ j, logHeight₁ (ρ j) ≤ J) →
    (∀ j, logHeight₁ (z j) ≤ J) → (∀ x ∈ X, w941099 ρ x ≠ 0 ∧ logHeight₁ x ≤ J ∧ ∀ x₀ ∈ X,
      w341241 (w600003 ρ x \ (w544684 ρ ∪ w600003 ρ x₀ ∪ w360184 z)) ≤ w937487 ρ x + n) →
        (X.card : ℝ) ≤ G n * exp (J / (n + 1))

def w239489 (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)) (F : Type) [Field F] [NumberField F], 1 ≤ J → P.Monic →
    Irreducible P → w027929 P n → w756211 P J T → w769429 n J F →
      D (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure w836271 : Prop where
  thin : w518818
  w030589 : ∀ G G', Lift G G' → w530654 G'
  w774331 : ∀ G G', v383889 1 G G' → w171614 G → w530654 G → w830581 G'
  branch : w152914
  w045661 : w861408 → w283900 → w910153
  w301892 : w583915
  fraction : w861408 → w172633
  w246361 : w964732
  w036567 : w093950
  w533915 : ∀ G G', Lift G G' → w830581 G → w023300 G' w993515
  w918358 : ∀ G G', Lift G G' → w830581 G → w023300 G' w662390
  polynomial : ∀ G G', Lift G G' → w830581 G → w797994 G'
  common : w957346
  cell : w268108 → ∀ G, w607234 G → w013893 G
  cells : v174840
  lineCount : v174840 → ∀ G G', Lift G G' → w171614 G → w013893 G → w878718 G'
  w678114 : w957346 → ∀ G G', Lift G G' → w878718 G → w239489 G' w993515
  w503285 : w957346 → w994334 → ∀ G G', Lift G G' → w878718 G → w239489 G' w662390
  w284285 : w152914 → w910153 → w583915 → w172633 → w964732 → w093950 → w957346 →
    ∀ G G', Lift G G' → w174758 G → w023300 G w993515 → w023300 G w662390 → w797994 G →
      w239489 G w993515 → w239489 G w662390 → w933999 G'
  space : ∀ G G', v383889 1 G G' → w530654 G → w933999 G → w011527 G'
  top : w518818 → ∀ G G', Lift G G' → w011527 G → w798334 G'

theorem w836271.w305037 (s : w836271) (reduced : w861408) (w199792 : w283900) (w599872 : w268108)
    (meet : w994334) (facts : w302933) {G : ℕ → ℕ} (h : w767388 G) (fibre : w855058 G w607234)
    (high : w855058 G w174758) : w855058 (w126701^[6] G) w798334 := by
  have up : ∀ i {G'}, (∀ b, w126701^[i + 1] G b ≤ G' b) → v383889 1 (w126701^[i] G) G' := fun i _ hG =>
    ⟨h.w812168 i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' w126701]; exact hG b⟩
  have le : ∀ i j b, w126701^[i] G b ≤ w126701^[i + j] G b := h.w375972
  have f₁ : w855058 (w126701^[1] G) w171614 := fun _ hG => facts _ _ (up 0 hG).lift
  have e₁ : w855058 (w126701^[1] G) w530654 := fun _ hG => s.w030589 _ _ (up 0 hG).lift
  have z₂ : w830581 (w126701^[2] G) := s.w774331 _ _ (up 1 (le 2 0)) (f₁ _ (le 1 0)) (e₁ _ (le 1 0))
  have l₂ : w878718 (w126701^[2] G) := s.lineCount s.cells _ _ (up 1 (le 2 0)).lift (f₁ _ (le 1 0))
    (s.cell w599872 _ (fibre _ (le 0 1)))
  have u₃ := (up 2 (le 3 0)).lift
  have p₄ : w933999 (w126701^[4] G) := s.w284285 s.branch (s.w045661 reduced w199792) s.w301892 (s.fraction reduced)
    s.w246361 s.w036567 s.common _ _ (up 3 (le 4 0)).lift (high _ (le 0 3)) (s.w533915 _ _ u₃ z₂)
    (s.w918358 _ _ u₃ z₂) (s.polynomial _ _ u₃ z₂) (s.w678114 s.common _ _ u₃ l₂)
    (s.w503285 s.common meet _ _ u₃ l₂)
  exact fun _ hG => s.top s.thin _ _ (up 5 hG).lift (s.space _ _ (up 4 (le 5 0)) (e₁ _ (le 1 3)) p₄)

end w387988.w530595
