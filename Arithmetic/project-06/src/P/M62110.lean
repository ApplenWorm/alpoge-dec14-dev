module
public import P.M79652
public import P.M82565
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing TopologicalSpace w439130.V.w052580 w667230

def w229883 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s)
  (D : V.v211053) (f : Fin (q + 1) → V.K) (l : V.w793149), (∀ i, D.w660656 (𝒜.U i) (f i)) →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F),
    ∃ i, 𝒜.w912014 P w i ∧ l F P w = -Real.log (w.norm (P.v080867 (f i)))) → D.w722998 l

def w884543 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (D : V.v211053),
  ∃ l, D.w722998 l

def w999169 : Prop := ∀ (k : Type) [Field k] (V : w667230 k),
  (∀ ω, ω ≠ 0 → ∃ K : V.v211053, K.w943873 ω) ∧ ∃ K : V.v211053, K.w487496

def w334773 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (ι : Type) [Fintype ι]
  (D : ι → V.v211053) (l : ι → V.w793149) (n : ι → ℤ) (f : V.K), (∀ i, (D i).w722998 (l i)) → f ≠ 0 →
  (∀ x, w078076 x (f * ∏ i, (D i).eqn x ^ n i)) → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F), P.pt ∉ Z →
      Real.log (w.norm (P.v080867 f)) ≤ ∑ i, n i * l i F P w + Real.log (w.bound N)

def w355207 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (A : V.v211053)
  (l : V.w793149) (M : ℕ) (σ : Fin M → V.K), A.w722998 l → (∀ i, A.w884518 1 (σ i)) →
  (∀ x, ∃ i, w784698 x (σ i * A.eqn x)) → ∃ (Z : Closeds V.X) (N : ℕ+) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ Z →
      (∀ w, |l F P w - Real.log (⨆ i, w.norm (P.v080867 (σ i)))| ≤ Real.log (w.bound N)) ∧
        |l.v319926 P - Height.logHeight (P.v080867 ∘ σ) / finrank k F| ≤ C

def w765634 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (A : V.v211053) (m : ℕ)
  (σ : Fin (V.dim + 1) → V.K), A.w206788 m σ → A.w898903

def w715431 : Prop := ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (h : A) (n : ℕ)
  (y : Fin n → AdicCompletion (maximalIdeal A) A) (J : Finset (Fin n)), (n : WithBot ℕ∞) = ringKrullDim A →
  Ideal.span (Set.range y) = maximalIdeal _ → Associated (algebraMap A _ h) (∏ i ∈ J, y i) → w204718 h

def w751919 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (D : V.v211053) (Y : Scheme.{0}) (π : Y ⟶ V.X)
  [Etale π] (I : Y.IdealSheafData), Function.Surjective π → w628910 I →
  (∀ y : Y, ∃ (h : V.X.presheaf.stalk (π y)) (W : Y.affineOpens) (hy : y ∈ W.1), algebraMap _ V.K h = D.eqn (π y) ∧
    (I.ideal W).map (Y.presheaf.germ W.1 y hy).hom = Ideal.span {π.stalkMap y h}) → D.w417471

def w825710 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, w078076 x f) → f ∈ O) →
    ∃ x ∈ U.1, w685947 O (algebraMap (V.X.presheaf.stalk x) V.K)

def w207360 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (O : ValuationSubring V.K) (x y : V.X),
  w685947 O (algebraMap (V.X.presheaf.stalk x) V.K) → w685947 O (algebraMap (V.X.presheaf.stalk y) V.K) → x = y

def w547480 : Prop := w110534 → w558349 → w825710 → w207360 → w229883
def w123210 : Prop := w572412 → w229883 → w884543
def w257571 : Prop := w686008 → w138085 → w914881 → w893318 →
  w486553 → w999169
def w748659 : Prop := w110534 → w572412 → w945519 → w558349 → w128115 →
  w064737 → ∀ G, w096485 G → w334773
def w035312 : Prop := w110534 → w572412 → w945519 → w558349 → w128115 →
  w064737 → ∀ G, w096485 G → w355207
def w800026 : Prop := w801004 → w572412 → w945519 → w478902 → w765634

end w439130.v875870
