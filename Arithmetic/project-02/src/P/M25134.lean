module
public import P.M62110

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace w439130.V.w052580 w667230

abbrev w937455 {k : Type} [Field k] (V : w596018 k) : w667230 k where
  X := V.X
  toBase := V.toBase
  dim := V.dim
  algebraMap_eq := V.algebraMap_eq

def w817116 {k : Type} [Field k] {V : w667230 k} (D' : V.v211053) (D : V.X.IdealSheafData) : Prop :=
  ∀ (U : V.X.affineOpens) (h : Γ(V.X, U.1)) (x : V.X) (hx : x ∈ U.1), D.ideal U = Ideal.span {h} →
    w784698 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) / D'.eqn x)

def w941913 {k : Type} [Field k] (V : w596018 k) (A : (w937455 V).v211053) : Prop :=
  ∀ b, A.w660656 (V.w667821 b) (V.coord 0 / V.coord b)

def w698456 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (D : V.X.IdealSheafData), w628910 D →
  ∃ D' : V.v211053, w817116 D' D ∧ D'.w417471 ∧ D'.v843634 = D.support

def w446882 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k),
  ∃ A, w941913 V A ∧ A.w898903

def w085090 : Prop := ∀ (k : Type) [Field k] (V : w596018 k) (F : Type) [Field F]
  [Algebra k F] (P : V.v294081 F), ∃ P' : (w937455 V).v294081 F, P'.pt = P.pt ∧
    ∀ (ι E : Type) [AddCommGroup E] [Module V.K E] (e : E) (f : ι → V.K) (z : ι → F), e ≠ 0 →
      (∀ i, f i = 0 ∨ w784698 (V := w937455 V) P.pt (f i)) →
      w596018.w223183 P (fun i => f i • e) z → ∃ c : F, c ≠ 0 ∧ z = c • (P'.v080867 ∘ f)

def w605437 : Prop := ∀ (k : Type) [Field k] (V : w596018 k) (D : V.X.IdealSheafData)
  (K D' A : (w937455 V).v211053) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (a : ℕ) (f : V.K), K.w943873 ω →
  w817116 D' D → w941913 V A → V.w670745 D a (f • ω) →
    ∀ x, w078076 x (f * (K.eqn x * D'.eqn x * A.eqn x ^ a))

def w106276 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
  (D : V.X.IdealSheafData) (D' : (w937455 V).v211053) (l : (w937455 V).w793149), w628910 D →
  w817116 D' D → D'.w722998 l → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (w937455 V).v294081 F) (c : F), P.pt ∉ Z → c ≠ 0 →
      {w | V.w319065 D (c • fun i => P.v080867 (V.coord i / V.coord 0)) w}.Finite ∧ ∀ w : FinitePlace F,
        ¬ V.w319065 D (c • fun i => P.v080867 (V.coord i / V.coord 0)) w.maximalIdeal →
          l F P (.inr w) ≤ Real.log (w877358.bound (.inr w) N)

def w877947 : Prop := w751919 → w698456
def w694976 : Prop := w138085 → w572412 → w945519 → w765634 → w446882
def w257671 : Prop := w110534 → w378706 → w884543 → w446882 → w334773 →
  w355207 → w064737 → w106276
def w825287 : Prop := w110534 → w884543 → w629347 → w999169 → w334773 → w355207 →
  w064737 → w893318 → w698456 → w446882 → w085090 → w605437 →
    w106276 → w597841 → w316916

end w439130.v875870
