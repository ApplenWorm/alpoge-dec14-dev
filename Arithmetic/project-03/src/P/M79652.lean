module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w667230

def w738815 (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] (b : ι → K) (e : ℕ) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∀ B, 1 ≤ B → (∀ i, O.valuation (b i) ≤ B) →
    O.valuation f ≤ B ^ e

def w027631 : Prop := ∀ (k K ι : Type) [Field k] [Field K] [Algebra k K] [Finite ι] (n : ℕ) (τ : Fin n → K)
  (b : ι → K), IsTranscendenceBasis k τ → ∃ (q : MvPolynomial (Fin n) k) (c : ℕ), q ≠ 0 ∧
    ∀ i, w738815 k τ c (MvPolynomial.aeval τ q * b i)

def w677755 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n e : ℕ) (τ : Fin n → K) (f : K),
  AlgebraicIndependent k τ → w738815 k τ e f → ∃ Q : MvPolynomial (Fin n) k, (∀ i, Q.degreeOf i ≤ e) ∧
    (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) = MvPolynomial.aeval τ Q

def w801004 : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (b : ι → K), IsTranscendenceBasis k τ → (⊤ : IntermediateField k K).FG → ∃ C : ℕ,
    ∀ (e N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, w738815 k b e (f j)) → N ≤ C * (e + 1) ^ n

def w572412 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (ι : Type) [Finite ι]
  (D : ι → V.v211053), ∃ (q s : ℕ) (𝒜 : V.v420879 q s), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
    ∀ a i, ∃ f, (D a).w660656 (𝒜.U i) f

def w725322 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (A : V.v211053), A.w898903 →
  ∃ m σ, A.w206788 m σ

def w558349 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (ι : Type) (t : ι → V.K) (f : V.K),
  f ∈ Algebra.adjoin k (Set.range t) → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F)
    (w : w877358 F), (∀ j, w078076 P.pt (t j)) → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) →
      w078076 P.pt f ∧ w.norm (P.v080867 f) ≤ w.bound N'

def w859459 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (U : V.X.affineOpens) (W : V.X → V.X.Opens),
  (∃ x, x ∈ U.1) → (∀ x, x ∈ W x) → ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K),
    (∀ a, ∀ y ∈ U.1, w078076 y (g a) ∧ w078076 y (c a) ∧ (w784698 y (g a) → y ∈ W (x a))) ∧
    ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → w078076 y f) →
      ∃ e : ℕ, ∀ y ∈ U.1, w078076 y (g a ^ e * f)

def w128115 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (D : V.v211053) (l : V.w793149)
  (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), D.w722998 l → D.w660656 U f →
  w462873 U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F),
    P.pt ∈ U.1 → P.pt ∉ D.v843634 → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (w.norm (P.v080867 f))| ≤ Real.log (w.bound N')

def w629347 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (D : V.v211053) (l : V.w793149),
  D.w722998 l → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ D.v843634 →
    (l F P).support.Finite

def w064737 : Prop := ∀ (k : Type) [Field k] (V : w667230 k),
  (∀ Φ : Set V.K, Φ.Finite → 0 ∉ Φ → ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, w784698 x f) ∧
  (∀ D : V.v211053, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.v843634 ⊆ Z) ∧
  ∀ (ι : Type) [Finite ι] (Z : ι → Closeds V.X), (∀ i, Z i ≠ ⊤) → ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z'

def w666764 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (w877358 k)), ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (T : Finset (w877358 F)), (∀ w ∈ T, ∃ v ∈ S, w.v367619 v) →
    ∑ w ∈ T, w.w370835 ≤ C * finrank k F

def w098820 : Prop := w027631 → w677755 → w801004
def w101337 : Prop := w125597 → w686008 → w138085 → w914881 → w572412
def w370858 : Prop := w801004 → w572412 → w945519 → w478902 → w725322
def w538305 : Prop := w110534 → w558349
def w230808 : Prop := w110534 → w558349 → w859459 → w128115
def w117311 : Prop := w110534 → w629347
def w789753 : Prop := w110534 → w666764
def w066109 : Prop := w110534 → w572412 → w725322 → w945519 → w893318 → w179014 →
  w558349 → w128115 → w064737 → ∀ G₀, w096485 G₀ → ∀ G,
    (w413179 G → w597841) ∧ (w935896 G → w970764)
def w507369 : Prop := w110534 → w629347 → w064737 → w666764 →
  (w597841 → w898902 ∧ w249937) ∧ (w970764 → w816512)

end w439130.v875870
