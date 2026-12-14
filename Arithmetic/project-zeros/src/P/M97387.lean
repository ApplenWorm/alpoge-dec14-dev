module

public import P.M90161
public import P.M51880
public import P.M79179
public import P.M21712
public import P.M75375

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure v916385 (h : Ext L) where
  φ : h.W.M.F → h.W.M.F
  spec : ∀ I : Finset v642603, ∃ g : w354531 v642603, ∀ y : h.W.M.F, w964890 I y → φ y = g • y

structure w379801 (h : v166225 L) (c : v916385 h.toExt) (p : v921748 L) where
  w683382 : v640539 L (𝓞 L) h.W.M p.1.P p.1.v113605
  R : w322504.{0} (w637941 p.1.P)
  res : w507421 w683382 p.1.ι R
  w167406 : w683382.T.w696799 (w354531 v642603)
  w774904 : ∀ (g : w354531 v642603) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    w167406.app g (w683382.w199037 S) = w683382.w199037 ((h.W.act.hom g).app κ S)
  w956883 : ∀ (g : w354531 v642603) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ w683382.T.C κ, w167406.app g (w683382.v847465 t S) = w683382.v847465 t (w167406.app g S)
  w399316 : w322504.w696799 (w354531 v642603) R
  w009409 : ∀ (g : w354531 v642603) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    res.red ((h.W.act.hom g).app κ S) = (w399316.hom g).app κ (res.red S)
  line : ∀ x x' : w142571 v642603, x.v818032 → x'.v818032 → w560912.w880964 (h.W.F x) (h.W.F x') →
    ∀ n : w683382.v485645.T.tow738040.X, w683382.v485645.w907786 n = 0 →
      w683382.v485645.b (h.W.F x) n + w683382.v485645.b (h.W.F x') n ≤ 0
  len : ℝ
  w017880 : 0 ≤ len
  off : h.W.M.F → ℝ
  w926947 : ∀ (g : w354531 v642603) (y : h.W.M.F), off (g • y) = off y
  w665885 : ∀ y y' : h.W.M.F, y.v463997 = 0 → y'.v463997 = 0 → |off y - off y'| ≤ dist y y' * len
  w096414 : off 0 = 0
  w857930 : ∀ y : h.W.M.F, y.v463997 = 0 → -(w225675 (w962033 y) * len) ≤ off y
  w525156 : ∀ y : h.W.M.F, off y = off y.w219048
  link : ∀ n' : w683382.v485645.T.tow738040.X, w683382.v485645.w907786 n' = 0 →
    ∃ n : (h.v485645 p).T.tow738040.X, (h.v485645 p).w907786 n = 0 ∧
      ∀ y : h.W.M.F, (h.v485645 p).b (c.φ y) n = off y + w683382.v485645.b y n'

namespace w379801
variable {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} (S : w379801 h c p)

abbrev v485645 : w877358 (h.W.M.Sub Unit) := S.w683382.v485645

abbrev X : Type := S.w683382.T.X

abbrev w907786 (n : S.X) : ℝ := S.v485645.w907786 n

abbrev b (y : h.W.M.F) (n : S.X) : ℝ := S.v485645.b y n

abbrev v885041 (y : h.W.M.F) : S.X := S.v485645.v885041 y

abbrev v040221 (y : h.W.M.F) : S.R.F := S.res.w420401 y

abbrev w664428 {Γ : Type} (Z : w131897 → Γ) : S.R.F := S.v040221 (w851296 h.W Z)

instance w751405 : MulAction (w354531 v642603) S.R.F := S.w399316.v670625

instance w796222 : IsIsometricSMul (w354531 v642603) S.R.F :=
  ⟨fun g => w322504.w483992 (S.w399316.hom g) (S.w399316.w553964 g Unit)⟩

instance w463746 : SMulCommClass (w354531 v642603) ℝ≥0 S.R.F :=
  ⟨fun g t x => w322504.w919229 (S.w399316.hom g) (S.w399316.w553964 g Unit) t x⟩

instance w616929 : MulAction (w354531 v642603) S.X := S.w167406.v670625

end w379801

def w355524 (h : Ext L) (A B : Set h.W.M.F) : Prop :=
  ∃ (g : w354531 v642603) (I I' : Finset v642603), Disjoint I I' ∧ (∀ y ∈ A, w964890 I (g • y)) ∧
    ∀ z ∈ B, w964890 I' (g • z)

def w682062 (h : Ext L) (ρ o : ℝ) (z : h.W.M.F) : Prop := ∃ z' : h.W.M.F, w032032 z' ρ ∧ dist z z' ≤ o

def v721114 (h : Ext L) (ρ : ℝ) (z : h.W.M.F) : Prop := z.v463997 = 0 ∧ w225675 z ≤ ρ

structure Indep {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} (S : w379801 h c p) (𝒢 : Set (h.W.M.F × h.W.M.F))
    (A : ℝ≥0) (ρ γ : ℝ) : Prop where
  size : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → v721114 h.toExt ρ y ∧ v721114 h.toExt ρ u
  sup : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, v721114 h.toExt ρ z → w355524 h.toExt {y} {z} →
    ∀ m : S.X, S.w907786 m = 0 → dist m v887503.o ≤ A * ρ → S.b y m + S.b z m - A * γ ≤ S.b (y ⊞₂ z) m
  w775305 : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, v721114 h.toExt ρ z → w355524 h.toExt {y} {z} →
    ∀ o : ℝ, 0 ≤ o → w682062 h.toExt ρ o z → w530770 (S.v040221 y) (S.v040221 z) ≤ γ + ρ * o
  w341588 : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, v721114 h.toExt ρ z → v721114 h.toExt ρ w →
    w355524 h.toExt {y, u} {z, w} → |S.b y (S.v885041 (A • (u ⊞₂ w))) - S.b y (S.v885041 (A • u))| ≤ A * γ
  drop : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, v721114 h.toExt ρ z → v721114 h.toExt ρ w →
    w355524 h.toExt {u} {z, w} → |S.b z (S.v885041 (A • (u ⊞₂ w))) - S.b z (S.v885041 (A • w))| ≤ A * γ
  sub : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, v721114 h.toExt ρ z → v721114 h.toExt ρ w →
    w355524 h.toExt {y, u} {z, w} →
      S.b (y ⊞₂ z) (S.v885041 (A • (u ⊞₂ w))) ≤ S.b y (S.v885041 (A • u)) + S.b z (S.v885041 (A • (u ⊞₂ w))) + A * γ
  strip : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, v721114 h.toExt ρ z → v721114 h.toExt ρ w →
    w355524 h.toExt {y} {z, w} → ∀ o : ℝ, 0 ≤ o → w682062 h.toExt ρ o w →
      w530770 (S.v040221 (y ⊞₂ z)) (S.v040221 w) ≤ w530770 (S.v040221 z) (S.v040221 w) + γ + 3 * ρ * o

def w038703 (h : Ext L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (o : ℝ) : Set (h.W.M.F × h.W.M.F) :=
  {q | q.1.v463997 = 0 ∧ q.2.v463997 = 0 ∧ ∃ (i : ι) (g : w354531 v642603), dist q.1 (g • (ℓ i).1) ≤ o ∧ dist q.2 (g • (ℓ i).2) ≤ o}

def w597149 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : v166225 L) (w809109 : ℝ) (m0 : ℕ), v602443 h w809109 m0 → ∃ cp : v916385 h.toExt,
    ∀ (p : v921748 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, w225675 (w962033 (ℓ i).1) ≤ o ∧ w225675 (w962033 (ℓ i).2) ≤ o) →
      (∀ i, w225675 (ℓ i).1 ≤ ρ / 2 ∧ w225675 (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → w809109 ≤ Real.exp E →
      ∃ S : w379801 h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (w038703 h.toExt ℓ o) A ρ (c * w809109 * ρ ^ 2 * o)

structure w055296 {h : v166225 L} {c : v916385 h.toExt} (S : ∀ p : v921748 L, w379801 h c p) where
  supp : Finset (v921748 L)
  n : ∀ p : v921748 L, (S p).X
  w907786 : ∀ p : v921748 L, (S p).w907786 (n p) = 0

namespace w055296
variable {h : v166225 L} {c : v916385 h.toExt} {S : ∀ p : v921748 L, w379801 h c p}

def w878712 (ν : w055296 S) (y : h.W.M.F) : ℝ :=
  h.v319926 y - ∑ p ∈ ν.supp, h.w866283 p * ((S p).off y + (S p).b y (ν.n p))

end w055296

def w357067 {h : v166225 L} {c : v916385 h.toExt} (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) (y : h.W.M.F) : ℝ :=
  h.v319926 y - ∑ p ∈ s, h.w866283 p * (S p).off y

def v384309 {h : v166225 L} {c : v916385 h.toExt} (S : ∀ p : v921748 L, w379801 h c p) (s : Finset (v921748 L)) : ℝ :=
  ∑ p ∈ s, h.w866283 p * (S p).len

end w920300
