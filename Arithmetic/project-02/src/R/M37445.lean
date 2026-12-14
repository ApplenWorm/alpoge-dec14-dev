import Mathlib
import R.M94334
import R.M97060
import R.M29553
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M95436
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

section Combinatorics

variable {Y : Scheme.{u}}

def w265349 (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Y.IdealSheafData :=
  ⨆ j ∈ J, L.get j

@[simp]
theorem w303932 (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) :
    w265349 L J = ⨆ j ∈ J, L.get j := rfl

def v932612 (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Set (Set ↥Y) :=
  {C | IsIrreducible C ∧ C ⊆ ((w265349 L J).support : Set ↥Y) ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ ((w265349 L J).support : Set ↥Y) → C' = C}

open Classical in
def w477513 (I : Y.IdealSheafData) (C : Set ↥Y) : ℕ∞ :=
  if h : IsIrreducible C then w900427 I h.genericPoint else 0

def w549788 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ)
    (J : Finset (Fin L.length)) (C : Set ↥Y) : Prop :=
  J.card = r ∧ C ∈ v932612 L J ∧ (m : ℕ∞) ≤ w477513 I C

def w814858 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), w549788 I m L r J C}

def w265872 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ∞ :=
  ⨆ (J : Finset (Fin L.length)) (C : Set ↥Y)
    (_ : w549788 I m L (w814858 I m L) J C), w477513 I C

def w912014 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) : Prop :=
  ∃ C : Set ↥Y, w549788 I m L (w814858 I m L) J C ∧ w477513 I C = w265872 I m L

def w836307 {n : ℕ} (J : Finset (Fin n)) : ℕ :=
  ∑ j ∈ J, 2 ^ (n - 1 - (j : ℕ))

def w737638 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sSup {c : ℕ | ∃ J : Finset (Fin L.length), w912014 I m L J ∧ w836307 J = c}

open Classical in
def w488380 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Finset (Fin L.length) :=
  if h : ∃ J : Finset (Fin L.length), w912014 I m L J ∧ w836307 J = w737638 I m L then
    h.choose
  else ∅

def w970183 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Set ↥Y :=
  ⋃₀ {C : Set ↥Y |
    w549788 I m L (w814858 I m L) (w488380 I m L) C ∧ w477513 I C = w265872 I m L}

def w666864 {V : Scheme.{u}} (ι : V ⟶ Y) (S : Set ↥V) (hS : IsOpen S) : Y.IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (AlgebraicGeometry.Scheme.Opens.ι (X := V) ⟨S, hS⟩ ≫ ι)

open Classical in
def w842287 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Y.IdealSheafData :=
  if h : w814858 I m L ≠ 0 ∧
      IsOpen (⇑(w265349 L (w488380 I m L)).subschemeι.base ⁻¹' w970183 I m L) then
    w666864 (w265349 L (w488380 I m L)).subschemeι
      (⇑(w265349 L (w488380 I m L)).subschemeι.base ⁻¹' w970183 I m L) h.2
  else ⊤

end Combinatorics

namespace w519411

section w050151

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w791424 (d : w519411 p I m E) : (d.obj d.length).IdealSheafData :=
  w842287 (d.ideal d.length) m (d.boundary d.length)

def w653826 (d : w519411 p I m E) : Prop :=
  w791424 d ≠ ⊤ ∧
  AlgebraicGeometry.Smooth ((w791424 d).subschemeι ≫ d.proj d.length ≫ p) ∧
  w537593 (d.proj d.length ≫ p) (w791424 d) (d.boundary d.length) ∧
  (((w791424 d).support : Set ↥(d.obj d.length)) ⊆ w185976 (d.ideal d.length) m) ∧
  (∃ B : (w686946 (w791424 d)).IdealSheafData,
    ((w791424 d).comap (w686946.proj (w791424 d))) ^ m * B =
      (d.ideal d.length).comap (w686946.proj (w791424 d)))

open Classical in
def w227349 (hinv : w863653.{u}) (d : w519411 p I m E) :
    w519411 p I m E :=
  if h : w653826 d then
    d.v986445
      (w107147 (d.proj d.length ≫ p) (d.ideal d.length) m (d.boundary d.length)
        (w791424 d) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hinv
  else d

def w661455 (hinv : w863653.{u}) (d : w519411 p I m E) :
    ℕ → w519411 p I m E
  | 0 => d
  | (n + 1) => w227349 hinv (w661455 hinv d n)

theorem w704925 (hinv : w863653.{u}) (d : w519411 p I m E) :
    w661455 hinv d 0 = d := rfl

theorem w888594 (hinv : w863653.{u}) (d : w519411 p I m E) (n : ℕ) :
    w661455 hinv d (n + 1) = w227349 hinv (w661455 hinv d n) := rfl

def w557749 (hinv : w863653.{u}) (d : w519411 p I m E) (n : ℕ) : Prop :=
  (w661455 hinv d (n + 1)).length = (w661455 hinv d n).length

end w050151

end w519411

section Seq

variable {k : Type u} [Field k] {X : Scheme.{u}}

def w558695 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : w519411 p I m E :=
  w519411.w661455 hinv (w819959 p I m E)
    (sInf {n : ℕ | w519411.w557749 hinv (w819959 p I m E) n})

end Seq

def w596037 (hinv : w863653.{u}) : w015599.{u} :=
  fun T => (w558695 hinv T.w011900 T.ideal T.mult T.boundary).w134221

theorem w173514 (hinv : w863653.{u}) (T : w933046.{u}) :
    w596037 hinv T =
      (w558695 hinv T.w011900 T.ideal T.mult T.boundary).w134221 := rfl

end w947660

end
