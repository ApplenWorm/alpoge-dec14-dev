module

public import P.M78375

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w219305
open v747052 v747052.Sub w322504
variable {R : Type} [CommRing R] {M N : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section w976979
variable (d : w976979 M N)
theorem w533253 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.w779923 κ (A.map t) = (d.w779923 ι A).map t := by
  refine (w481802 (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.w554937, w669972 (v751309 h), w669972 (v751309 h), d.w554937]

theorem w841041 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.w779923 (ι × J) (Sub.v361912 A) = Sub.v361912 fun j => d.w779923 ι (A j) := by
  refine w481802 (fun x hx => Sub.v089462.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.v361912 A ≤ (A j).v663963 (w996693 R fun i => (i, j)) := fun y hy => w336600.2 (Sub.v089462.1 hy j)
    exact w336600.1 (d.le_comap _ _ ((d.w779923 _).mono le hx))
  · simp only [d.w554937, w476142]

end w976979

section w077949
variable {b a : M.Sub Unit} {h : b ≤ a}
def v834982 (X : (M.w023390 b a h).Sub ι) : M.Sub ι := v105279 (w961244.lift X)

theorem w754683 (X Y : (M.w023390 b a h).Sub ι) : v834982 (X ⊓ Y) = v834982 X ⊓ v834982 Y :=
  (congrArg v105279 (w961244.v451103 X Y)).trans (v759385 _ _)

theorem w819697 (X Y : (M.w023390 b a h).Sub ι) : v834982 (X ⊔ Y) = v834982 X ⊔ v834982 Y :=
  (congrArg v105279 (w961244.v496914 X Y)).trans (v995282 _ _)

theorem w433408 : v834982 (⊤ : (M.w023390 b a h).Sub ι) = a.pow ι := (congrArg v105279 w961244.v377980).trans (w772471 a)

theorem w535105 : v834982 (⊥ : (M.w023390 b a h).Sub ι) = b.pow ι := (congrArg v105279 w961244.v693254).trans (w772471 b)

theorem w277115 (t : Matrix κ ι R) (X : (M.w023390 b a h).Sub ι) :
    v834982 (X.map t : (M.w023390 b a h).Sub κ) = (v834982 X).map t ⊔ b.pow κ :=
  (congrArg v105279 (v205547 t X)).trans (by rw [v995282, v224109, w772471, v834982])

theorem w278433 (t : Matrix κ ι R) (X : (M.w023390 b a h).Sub κ) :
    v834982 (X.v663963 t : (M.w023390 b a h).Sub ι) = (v834982 X).v663963 t ⊓ a.pow ι :=
  (congrArg v105279 (w659900 t X)).trans (by rw [v759385, w923115, w772471, v834982])

theorem w543169 (X : (M.w023390 b a h).Sub ι) : b.pow ι ≤ v834982 X :=
  (w772471 b).symm.trans_le (w108510 (w558261 X))

theorem w462574 (X : (M.w023390 b a h).Sub ι) : v834982 X ≤ a.pow ι :=
  (w108510 (w498844 X)).trans_eq (w772471 a)

theorem w718873 (X : (M.w023390 b a h).Sub ι) : w553964 X = w553964 (v834982 X) - w553964 (M := M) (b.pow ι) := by
  rw [v834982, w496739, ← w772471, w496739]
  exact w520882 X

theorem w645085 (S : M.Sub ι) : v834982 (w991543 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg v105279 (w961244.w245937 _)).trans (by rw [v995282, v759385, w792333, w772471, w772471])
end w077949

variable (C : M.w392143)
theorem w405602 (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def w189907 (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.w779923.Sub ι) : M.Sub (ι × Unit × Fin C.n) := w961244.lift X

variable {C} in
theorem v391976 {X Y : C.w779923.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := w961244.v391976

variable {C} in
theorem v253560 {X Y : C.w779923.Sub ι} (h : lift C X = lift C Y) : X = Y := w961244.v503235 h

theorem v451103 (X Y : C.w779923.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := w961244.v451103 X Y

theorem v496914 (X Y : C.w779923.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := w961244.v496914 X Y

theorem v377980 : lift C (⊤ : C.w779923.Sub ι) = w683382 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  w961244.v377980.trans (w876908 _)

theorem v693254 : lift C (⊥ : C.w779923.Sub ι) = w683382 fun j : Fin C.n => (C.c j.succ).pow ι :=
  w961244.v693254.trans (w876908 _)

theorem w704710 (S : M.Sub ι) : lift C (C.w911254 ι S) = w683382 (w189907 C S) :=
  w998530 fun x => (C.w463369 S x).trans w552810.symm

theorem w903508 {X : C.w779923.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = w683382 Y) :
    w553964 X = ∑ j, (w553964 (Y j) - w553964 (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← w352154, ← w352154, ← h, ← w876908]
  exact w520882 X

theorem w932030 (S T : M.Sub ι) : w553964 (C.w911254 ι S ⊓ C.w911254 ι T) =
    ∑ j, (w553964 (w189907 C S j ⊓ w189907 C T j) - w553964 (M := M) ((C.c j.succ).pow ι)) :=
  w903508 C (by rw [v451103, w704710, w704710, w297559])

theorem w797580 (S T : M.Sub ι) : w553964 (C.w911254 ι S ⊓ C.w911254 ι T) =
    ∑ j, w553964 (w991543 (w405602 C j) ι S ⊓ w991543 (w405602 C j) ι T) := by
  rw [w932030]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w718873, w754683, w645085, w645085, w189907, w189907]

theorem w677320 {G : Type} [Group G] (a : w322504.w696799 G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : w322504.w696799 G C.w779923, C.w954380.w852154 a b ∧
      ∀ g ι [Fintype ι] S, w961244.lift ((b.hom g).app ι S) = (a.hom g).app _ (w961244.lift S) := by
  obtain ⟨b, hb⟩ := a.tow696799.v636127 C.w249132 (fun g => by simp only [Hom.w683917, h])
    (fun g => by simp only [Hom.w683917, h])
  refine ⟨⟨b, fun g => w214131 fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.w880008 g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine v253560 ((w704710 C _).trans (Eq.trans ?_ (hb g ι (C.w911254 ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.w911254 ι S))
  rw [w704710, w156407]
  simp only [w189907, Hom.w107827, Hom.w102243, Hom.w048967, h]
  rfl

theorem w611596 (S : M.Sub ι) : w553964 (C.w911254 ι S) = w553964 S := C.w954380.w554937 ι S

theorem w413015 {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.w911254 Unit X) (C.w911254 Unit Y) := by
  have sup : C.w911254 Unit X ⊔ C.w911254 Unit Y = ⊤ := by
    refine top_unique (v391976.1 ?_)
    rw [v377980, v496914, w704710, w704710, ← w437535]
    refine w915278 fun j => ?_
    simp only [w189907, w972527]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (w694147.w974805 ?_), codisjoint_iff.2 sup⟩
  have h₁ := w863387 (C.w911254 Unit X) (C.w911254 Unit Y)
  have h₂ := w863387 X Y
  have h₃ : w553964 (⊤ : C.w779923.Sub Unit) = w553964 (⊤ : M.Sub Unit) :=
    (congrArg w553964 (C.w954380.w572680 _)).symm.trans (w611596 C ⊤)
  rw [sup, w611596, w611596] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, w629957] at h₂
  rw [w230914]
  linarith

theorem w578390 {n n' : M.F} (h : w560912.w880964 n n') (hc : ∀ j, w560912.w911999 n n' (C.c j)) :
    w560912.w880964 (C.w267956 n) (C.w267956 n') := by
  have atoms : {a : ℝ | 0 < n.v008408 {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.v008408) measurable_id
  refine w560912.w750518 (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.v008408 {a} = 0 := by simpa using ha
  exact w413015 C (h.v538817 ha) fun j => (h.w023243 _).1 (hc j) a ha
end w219305

end w357961
