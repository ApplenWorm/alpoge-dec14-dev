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

private theorem w233046 {P : w322504.{u} R} [DecidableEq ι] {t : Matrix κ ι R}
    {s : Matrix ι κ R} (h : s * t = 1) : v747052.Sub.v663963 (M := P.tov747052) t ⊥ = ⊥ := by
  ext x
  rw [v747052.Sub.v205885, v254729, v254729, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun hx => by rw [← v834731 (R := R) x, ← h, w963817, hx, map_zero], (· ▸ map_zero _)⟩

section w976979
variable (d : w976979 M N)

theorem w533253 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) :
    d.w779923 κ (A.map t) = (d.w779923 ι A).map t := by
  refine (w481802 (d.map_le t A) ?_).symm
  rw [d.w554937, w669972 (w233046 (P := M) h),
    w669972 (w233046 (P := N) h), d.w554937]

theorem w841041 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.w779923 (ι × J) (Sub.v361912 A) = Sub.v361912 fun j => d.w779923 ι (A j) := by
  refine w481802 ?_ (by simp only [w476142, d.w554937, le_refl])
  rw [v288430, v288430]
  exact Finset.le_inf fun j _ =>
    ((d.w779923 _).monotone (Finset.inf_le (Finset.mem_univ j))).trans (d.le_comap _ _)

end w976979

section w077949
variable {b a : M.Sub Unit} {h : b ≤ a}
def v834982 (X : (M.w023390 b a h).Sub ι) : M.Sub ι := v105279 (w961244.lift X)

theorem w754683 (X Y : (M.w023390 b a h).Sub ι) : v834982 (X ⊓ Y) = v834982 X ⊓ v834982 Y :=
  (congrArg v105279 (w961244.v451103 X Y)).trans (v759385 _ _)

theorem w819697 (X Y : (M.w023390 b a h).Sub ι) : v834982 (X ⊔ Y) = v834982 X ⊔ v834982 Y :=
  (congrArg v105279 (w961244.v496914 X Y)).trans (v995282 _ _)

theorem w433408 : v834982 (⊤ : (M.w023390 b a h).Sub ι) = a.pow ι :=
  (congrArg v105279 w961244.v377980).trans (w772471 a)

theorem w535105 : v834982 (⊥ : (M.w023390 b a h).Sub ι) = b.pow ι :=
  (congrArg v105279 w961244.v693254).trans (w772471 b)

theorem w277115 (t : Matrix κ ι R) (X : (M.w023390 b a h).Sub ι) :
    v834982 (X.map t : (M.w023390 b a h).Sub κ) = (v834982 X).map t ⊔ b.pow κ :=
  (congrArg v105279 (w219305.v205547 t X)).trans (by rw [v995282, v224109, w772471]; rfl)

theorem w278433 (t : Matrix κ ι R) (X : (M.w023390 b a h).Sub κ) :
    v834982 (X.v663963 t : (M.w023390 b a h).Sub ι) = (v834982 X).v663963 t ⊓ a.pow ι :=
  (congrArg v105279 (w219305.w659900 t X)).trans (by rw [v759385, w923115, w772471]; rfl)

theorem w543169 (X : (M.w023390 b a h).Sub ι) : b.pow ι ≤ v834982 X :=
  (w772471 b).ge.trans (w108510 (w558261 X))

theorem w462574 (X : (M.w023390 b a h).Sub ι) : v834982 X ≤ a.pow ι :=
  (w108510 (w498844 X)).trans (w772471 a).le

theorem w718873 (X : (M.w023390 b a h).Sub ι) : w553964 X = w553964 (v834982 X) - w553964 (M := M) (b.pow ι) :=
  (w520882 X).trans (by rw [v834982, ← w772471 b, w219305.w496739, w219305.w496739])

theorem w645085 (S : M.Sub ι) : v834982 (w991543 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show v105279 (w961244.lift (w961244.v163401 h (w306537 _ _) (S.v663963 (w996693 R fun i => (i, ()))))) = _
  rw [w961244.w245937, v995282, v759385, w792333, w772471, w772471]
end w077949

variable (C : M.w392143)
theorem w405602 (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti (Fin.le_iff_val_le_val.2 (by simp))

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

theorem w704710 (S : M.Sub ι) : lift C (C.w911254 ι S) = w683382 (w189907 C S) := by
  ext x
  simp only [lift, w392143.w463369, w552810, w189907]

theorem w903508 {X : C.w779923.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = w683382 Y) :
    w553964 X = ∑ j, (w553964 (Y j) - w553964 (M := M) ((C.c j.succ).pow ι)) :=
  (w520882 X).trans (by
    rw [show w961244.lift X = w683382 Y from h, w876908, w352154, w352154, Finset.sum_sub_distrib])

theorem w932030 (S T : M.Sub ι) : w553964 (C.w911254 ι S ⊓ C.w911254 ι T) =
    ∑ j, (w553964 (w189907 C S j ⊓ w189907 C T j) - w553964 (M := M) ((C.c j.succ).pow ι)) :=
  w903508 C (by rw [v451103, w704710, w704710, ← w297559])

theorem w797580 (S T : M.Sub ι) : w553964 (C.w911254 ι S ⊓ C.w911254 ι T) =
    ∑ j, w553964 (w991543 (w405602 C j) ι S ⊓ w991543 (w405602 C j) ι T) := by
  rw [w932030]
  exact Finset.sum_congr rfl fun j _ => by
    rw [w718873, w754683, w645085, w645085]; rfl

theorem w677320 {G : Type} [Group G] (a : w322504.w696799 G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : w322504.w696799 G C.w779923, C.w954380.w852154 a b ∧
      ∀ g ι [Fintype ι] S, w961244.lift ((b.hom g).app ι S) = (a.hom g).app _ (w961244.lift S) := by
  have hP : ∀ g (f : Fin C.n → Fin (C.n + 1)), (a.hom g).app _ (Sub.v361912 fun j => C.c (f j)) =
      Sub.v361912 fun j => C.c (f j) := fun g f => by rw [Hom.w683917]; simp only [h]
  obtain ⟨b, hb⟩ := v747052.w696799.v636127 a.tow696799 C.w249132 (hP · _) (hP · _)
  refine ⟨⟨b, fun g ι _ S => (w520882 _).trans ((congrArg (· - _) ((congrArg w553964 (hb g ι S)).trans
    (a.w553964 g _ _))).trans (w520882 S).symm)⟩, fun g ι _ A => ?_, fun g ι _ S => hb g ι S⟩
  refine v253560 ((w704710 C _).trans (Eq.trans ?_
    ((congrArg ((a.hom g).app _) (w704710 C A).symm).trans (hb g ι _).symm)))
  simp only [w156407, w189907, Hom.w107827, Hom.w102243, Hom.w048967, h]
  rfl

theorem w611596 (S : M.Sub ι) : w553964 (C.w911254 ι S) = w553964 S := C.w954380.w554937 ι S

theorem w413015 {X Y : M.Sub Unit} (h : IsCompl X Y)
    (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.w911254 Unit X) (C.w911254 Unit Y) := by
  have w875786 : C.w911254 Unit X ⊔ C.w911254 Unit Y = ⊤ := by
    refine v253560 ?_
    rw [v496914, w704710, w704710, ← w437535, v377980]
    refine congrArg w683382 (funext fun j => ?_)
    simp only [w189907, w972527]
    refine le_antisymm (by simp [w405602 C j]) ((hc _).le.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_comm (C.c _) _ ▸ le_sup_left
  have e1 := w863387 (M := C.w779923) (C.w911254 Unit X) (C.w911254 Unit Y)
  have e2 := w863387 (M := M) X Y
  rw [w875786, w611596, w611596, ← C.w954380.w572680 Unit, C.w954380.w554937] at e1
  rw [h.sup_eq_top, h.inf_eq_bot, w629957] at e2
  exact ⟨disjoint_iff.2 (w481802 bot_le (by rw [w629957]; linarith)).symm,
    codisjoint_iff.2 w875786⟩

private theorem w858284 {L : Type*} [w694147 L] (x : w560912 L) : Dense {a | x.v008408 {a} = 0} := by
  have : IsFiniteMeasure (w560912.w663959 x x) := (w560912.w254733 x x).choose_spec.1
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := x.v008408)
    (measurableSet_singleton (α := ℝ)) fun _ _ => Set.disjoint_singleton.2
  simpa [pos_iff_ne_zero, Set.compl_ofPred] using hc.dense_compl ℝ

theorem w578390 {n n' : M.F} (h : w560912.w880964 n n') (hc : ∀ j, w560912.w911999 n n' (C.c j)) :
    w560912.w880964 (C.w267956 n) (C.w267956 n') := by
  refine w560912.w750518 (w858284 n) fun a ha => ?_
  simp only [w392143.w267956]
  exact w413015 C (h.v538817 ha) fun j => (h.w023243 _).1 (hc j) a ha
end w219305

end w357961
