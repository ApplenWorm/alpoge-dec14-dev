module

public import P.M24813
import P.M21307
import P.M62723
import P.M96896
import P.M35010

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M N : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open w903466
namespace w976979
variable (d : w976979 M N)
@[simp] theorem w120855 (x : M.F) (a : ℝ) : (d.w392085 x).step a = d.w779923 Unit (x.step a) := rfl
include d in
theorem v296260 : N.v296260 = M.v296260 := by rw [w322504.v296260, ← d.w572680, d.w554937, w322504.v296260]
theorem w119263 : d.w779923 ι ⊥ = ⊥ := w560912.w309117 _ (d.w554937 ι)
theorem w533253 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : d.w779923 κ (A.map t) = (d.w779923 ι A).map t := w219305.w533253 d h' A
theorem w841041 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.w779923 (ι × J) (v747052.Sub.v361912 A) = v747052.Sub.v361912 fun j => d.w779923 ι (A j) := w219305.w841041 d A
theorem w178083 : LipschitzWith 1 d.w392085 := w560912.w670827 _ (d.w554937 Unit) (d.w572680 Unit)
theorem w572674 (x y : M.F) : w530770 x y ≤ w530770 (d.w392085 x) (d.w392085 y) := (w560912.w023146 _ _ _ x y).1
theorem w785356 (x : M.F) : w225675 (d.w392085 x) = w225675 x := (w560912.w023146 _ _ _ x x).2
theorem w531824 (x : M.F) : (d.w392085 x).v008408 = x.v008408 := w560912.w311355 _ _ _ x
theorem w011751 (x : M.F) : (d.w392085 x).v463997 = x.v463997 := w560912.w274516 _ _ _ x
theorem w547964 (t : ℝ≥0) (x : M.F) : d.w392085 (t • x) = t • d.w392085 x := w560912.w903514 _ _ _ t x
theorem w401747 : d.w392085 0 = 0 := w560912.w200962 _ _ _
theorem w939713 {x y : M.F} (h : w530770 (d.w392085 x) (d.w392085 y) = w530770 x y) : d.w392085 (x ⊞₂ y) = d.w392085 x ⊞₂ d.w392085 y :=
  w560912.w749858 _ _ _ x y h
theorem w996781 {x x' : M.F} (h : w560912.w880964 x x') (e : dist (d.w392085 x) (d.w392085 x') = dist x x') :
    w560912.w880964 (d.w392085 x) (d.w392085 x') := h.v470658 _ _ _ e
end w976979

namespace w392143
variable (C : M.w392143)
theorem w405602 (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
theorem w797580 (S T : M.Sub ι) : w553964 (C.w911254 ι S ⊓ C.w911254 ι T) =
    ∑ j, w553964 (w991543 (C.w405602 j) ι S ⊓ w991543 (C.w405602 j) ι T) := w219305.w797580 C S T
theorem w789160 : ∃ φ : (w322504.v361912 fun j => M.w023390 _ _ (C.w405602 j)).tov747052.Hom C.w779923.tov747052, w289513 φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (v747052.w816899 fun j => w991543 (C.w405602 j) ι S) = C.w911254 ι S :=
  w219305.w789160 C
theorem w677320 {G : Type} [Group G] (a : w696799 G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : w696799 G C.w779923, C.w954380.w852154 a b ∧
      ∀ g ι [Fintype ι] S, w961244.lift ((b.hom g).app ι S) = (a.hom g).app _ (w961244.lift S) :=
  w219305.w677320 C a h
theorem w578390 {n n' : M.F} (h : w560912.w880964 n n') (hc : ∀ j, w560912.w911999 n n' (C.c j)) :
    w560912.w880964 (C.w267956 n) (C.w267956 n') := w219305.w578390 C h hc
end w392143

section w077949
variable {b a : M.Sub Unit} (h : b ≤ a)
@[simp] theorem w256674 (x : M.F) (c : ℝ) : (w482082 h x).step c = w991543 h Unit (x.step c) := rfl
theorem w738957 : Function.Surjective (w991543 h ι) := fun T => ⟨_, w179441.w569754 T⟩
theorem w122591 {S T : M.Sub ι} :
    w991543 h ι S ≤ w991543 h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← w179441.w015933, w179441.w645085, w179441.w645085, sup_le_iff, and_iff_left le_sup_right]
theorem w965844 {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    w991543 h ι (S ⊓ T) = w991543 h ι S ⊓ w991543 h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (v747052.Sub.w671133 h)
  refine w179441.w000457 ?_
  rw [w179441.w754683, w179441.w645085, w179441.w645085, w179441.w645085, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
theorem w406013 {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    w991543 h ι (S ⊔ T) = w991543 h ι S ⊔ w991543 h ι T := by
  refine w179441.w000457 ?_
  rw [w179441.w819697, w179441.w645085, w179441.w645085, w179441.w645085, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
theorem w981792 (t : Matrix κ ι R) (S : M.Sub ι) : (w991543 h ι S).map t ≤ w991543 h κ (S.map t) := by
  rw [← w179441.w015933, w179441.w277115, w179441.w645085, w179441.w645085]
  exact sup_le (w179441.w887983 t S a b) le_sup_right
theorem w095021 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    w991543 h κ (S.map t) = (w991543 h ι S).map t := by
  refine le_antisymm ?_ (w981792 h t S)
  rw [← w179441.w015933, w179441.w277115, w179441.w645085, w179441.w645085, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (v747052.Sub.v146988 t le_sup_left)) _
theorem w733963 (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    w560912.w663959 (w482082 h x) (w482082 h y) = w560912.w663959 (w560912.v163401 b a x) (w560912.v163401 b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [w179441.w943163, w179441.w943163]
  exact w560912.w514415 _ _ _ (w179441.w615899 h).map_inf _ _
theorem w782098 : LipschitzWith 1 (w482082 h) :=
  .mk_one fun x y => (w560912.w219764 (w991543 h Unit) 1 _ _ _ x y).trans_eq (by simp)
end w077949
end w322504

end w357961
