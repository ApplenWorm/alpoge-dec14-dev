import Mathlib
import R.M29553
import R.M37445
import R.M04777
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

noncomputable section

namespace w947660

section Splitting

variable {X : Scheme.{u}}

def w765570 (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    X.IdealSheafData × X.IdealSheafData :=
  if h : ∃ q : X.IdealSheafData × X.IdealSheafData, w879862 E I q.1 q.2 then
    h.choose
  else (⊤, I)

def w626947 (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (w765570 E I).1

def w610157 (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (w765570 E I).2

theorem w217574 (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (h : ∃ q : X.IdealSheafData × X.IdealSheafData, w879862 E I q.1 q.2) :
    w879862 E I (w626947 E I) (w610157 E I) := by
  unfold w626947 w610157 w765570
  rw [dif_pos h]
  exact h.choose_spec

end Splitting

section w812093

variable {X : Scheme.{u}}

def w347878 (N : X.IdealSheafData) : ℕ :=
  sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x}

def w479661 (N : X.IdealSheafData) (S : Set ↥X) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x}

end w812093

section w545145

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w130758 (s : w519411 p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : w570236 (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    Option (w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : (w389887.w572565 t.tow129261).w817765 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length) then
    some ((w389887.w572565 t.tow129261).w796055 (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def w084874 (hinv : w863653.{u}) (s : w519411 p I m E)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : w570236 (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    w519411 p I m E :=
  match w130758 s J μ t with
  | some d => s.v986445 d hinv
  | none => s

end w545145

section w050151

def w414024 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) : w933046.{u} where
  base := T.base
  instField := T.instField
  scheme := s.obj s.length
  w011900 := s.proj s.length ≫ T.w011900
  ideal := J
  mult := μ
  boundary := s.boundary s.length

def w562648 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    w519411 T.w011900 T.ideal T.mult T.boundary :=
  if h : (w414024 T s J μ).dim ≤ T.dim then
    w084874 hinv s J μ (rc (w414024 T s J μ) h)
  else s

def w829392 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521) :
    ℕ → w519411 T.w011900 T.ideal T.mult T.boundary
  | 0 => w819959 T.w011900 T.ideal T.mult T.boundary
  | n + 1 =>
    if T.mult ≤
          w347878 (w610157 ((w829392 hinv T rc n).boundary
            (w829392 hinv T rc n).length)
            ((w829392 hinv T rc n).ideal (w829392 hinv T rc n).length)) ∧
        (w185976
            (w610157 ((w829392 hinv T rc n).boundary
              (w829392 hinv T rc n).length)
              ((w829392 hinv T rc n).ideal (w829392 hinv T rc n).length))
            (w347878 (w610157 ((w829392 hinv T rc n).boundary
              (w829392 hinv T rc n).length)
              ((w829392 hinv T rc n).ideal
                (w829392 hinv T rc n).length)))).Nonempty then
      w562648 hinv T rc (w829392 hinv T rc n)
        (w610157 ((w829392 hinv T rc n).boundary
          (w829392 hinv T rc n).length)
          ((w829392 hinv T rc n).ideal (w829392 hinv T rc n).length))
        (w347878 (w610157 ((w829392 hinv T rc n).boundary
          (w829392 hinv T rc n).length)
          ((w829392 hinv T rc n).ideal (w829392 hinv T rc n).length)))
    else w829392 hinv T rc n

def w299262 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521) :
    w519411 T.w011900 T.ideal T.mult T.boundary :=
  w829392 hinv T rc (w347878 (w610157 T.boundary T.ideal) + 1)

def w988906 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521)
    (s₀ : w519411 T.w011900 T.ideal T.mult T.boundary) :
    ℕ → w519411 T.w011900 T.ideal T.mult T.boundary
  | 0 => s₀
  | n + 1 =>
    if 1 ≤
        w479661
          (w610157 ((w988906 hinv T rc s₀ n).boundary
            (w988906 hinv T rc s₀ n).length)
            ((w988906 hinv T rc s₀ n).ideal (w988906 hinv T rc s₀ n).length))
          (w185976 ((w988906 hinv T rc s₀ n).ideal
            (w988906 hinv T rc s₀ n).length) T.mult) then
      w562648 hinv T rc (w988906 hinv T rc s₀ n)
        (w610157 ((w988906 hinv T rc s₀ n).boundary
            (w988906 hinv T rc s₀ n).length)
            ((w988906 hinv T rc s₀ n).ideal (w988906 hinv T rc s₀ n).length) ^ T.mult ⊔
          (w988906 hinv T rc s₀ n).ideal (w988906 hinv T rc s₀ n).length ^
            w479661
              (w610157 ((w988906 hinv T rc s₀ n).boundary
                (w988906 hinv T rc s₀ n).length)
                ((w988906 hinv T rc s₀ n).ideal (w988906 hinv T rc s₀ n).length))
              (w185976 ((w988906 hinv T rc s₀ n).ideal
                (w988906 hinv T rc s₀ n).length) T.mult))
        (T.mult *
          w479661
            (w610157 ((w988906 hinv T rc s₀ n).boundary
              (w988906 hinv T rc s₀ n).length)
              ((w988906 hinv T rc s₀ n).ideal (w988906 hinv T rc s₀ n).length))
            (w185976 ((w988906 hinv T rc s₀ n).ideal
              (w988906 hinv T rc s₀ n).length) T.mult))
    else w988906 hinv T rc s₀ n

def w778981 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521) :
    w519411 T.w011900 T.ideal T.mult T.boundary :=
  w988906 hinv T rc (w299262 hinv T rc)
    (w479661
      (w610157 ((w299262 hinv T rc).boundary (w299262 hinv T rc).length)
        ((w299262 hinv T rc).ideal (w299262 hinv T rc).length))
      (w185976 ((w299262 hinv T rc).ideal (w299262 hinv T rc).length) T.mult) + 1)

def w458997 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521) :
    w519411 T.w011900 T.ideal T.mult T.boundary :=
  (w778981 hinv T rc).v986445
    (w519411.w673309
      (w596037 hinv
        (w414024 T (w778981 hinv T rc)
          ((w778981 hinv T rc).ideal (w778981 hinv T rc).length) T.mult)))
    hinv

def w541438 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521) : T.v623521 :=
  if w185976 T.ideal T.mult = ∅ then
    w035775 T.w011900 T.ideal T.mult T.boundary
  else
    (w458997 hinv T rc).w134221

end w050151

end w947660

end
