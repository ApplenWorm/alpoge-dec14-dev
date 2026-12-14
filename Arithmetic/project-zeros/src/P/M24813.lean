module

public import P.M75375
import P.M29268
import P.M17602

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R]
theorem w115114 (M : w322504.{u} R) (c : ℝ≥0) : w433160 M.tov747052 fun A B => c * M.rel A B :=
  w179441.w115114 M.tow924590 c
theorem w302889 (M : w322504.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    w788805 (w924590.v376620 M.tov747052 (fun A B => c * M.rel A B) (w115114 M c)) :=
  w179441.w302889 M c hc _
def v746314 (M : w322504.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : w322504.{u} R :=
  w322504.v376620 (w924590.v376620 M.tov747052 (fun A B => c * M.rel A B) (w115114 M c))
    (w302889 M c hc)
theorem w744236 (M : w322504.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    w553964 (M := M.v746314 c hc) S = c * w553964 S :=
  ENNReal.toReal_mul.trans (congrArg (· * _) (ENNReal.coe_toReal c))
end w322504

namespace w961244
variable {R : Type} [CommRing R] (M : w961244.{u} R) {κ : Type} [Fintype κ] (A B : M.tov747052.Sub κ)
  (hBA : B ≤ A)
theorem w404257 : w433160 (v747052.v728589 A B hBA) fun S T =>
    M.rel (⟨v747052.w542747 A B S.1, S.2⟩ : M.tov747052.Sub (_ × κ)) ⟨v747052.w542747 A B T.1, T.2⟩ :=
  w179441.w404257 M.tow924590 A B hBA
theorem w888858 (h : M.rel A B ≠ ∞) : w788805 (w924590.v376620 (v747052.v728589 A B hBA) (fun S T =>
    M.rel (⟨v747052.w542747 A B S.1, S.2⟩ : M.tov747052.Sub (_ × κ)) ⟨v747052.w542747 A B T.1, T.2⟩)
    (w404257 M A B hBA)) :=
  w179441.w888858 M A B hBA h _
def v728589 (h : M.rel A B ≠ ∞) : w322504.{u} R := w322504.v376620 (w924590.v376620 (v747052.v728589 A B hBA) (fun S T =>
    M.rel (⟨v747052.w542747 A B S.1, S.2⟩ : M.tov747052.Sub (_ × κ)) ⟨v747052.w542747 A B T.1, T.2⟩)
    (w404257 M A B hBA))
  (w888858 M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.v728589 A B hBA h).Sub ι) : M.tov747052.Sub (ι × κ) := v747052.w062822 (hBA := hBA) S
def v163401 (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.tov747052.Sub (ι × κ)) : (M.v728589 A B hBA h).Sub ι :=
  v747052.w629082 hBA X
theorem w425326 (S T : (M.v728589 A B hBA h).Sub ι) :
    (M.v728589 A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem v391976 {S T : (M.v728589 A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := v747052.w025580
theorem v503235 : Function.Injective (lift : (M.v728589 A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (v391976.1 e.le) (v391976.1 e.ge)
theorem v451103 (S T : (M.v728589 A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T :=
  v747052.w217782 S T
theorem v496914 (S T : (M.v728589 A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T :=
  v747052.w440324 S T
theorem v377980 : lift (⊤ : (M.v728589 A B hBA h).Sub ι) = A.w581994 ι := v747052.w388016
theorem v693254 : lift (⊥ : (M.v728589 A B hBA h).Sub ι) = B.w581994 ι := v747052.w643156
open Classical in
theorem v205547 (t : Matrix ι' ι R) (S : (M.v728589 A B hBA h).Sub ι) :
    lift (S.map t : (M.v728589 A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.w581994 ι' := v747052.w079292 t S
open Classical in
theorem w659900 (t : Matrix ι' ι R) (S : (M.v728589 A B hBA h).Sub ι') :
    lift (S.v663963 t : (M.v728589 A B hBA h).Sub ι) =
    (lift S).v663963 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.w581994 ι :=
  v747052.w956593 t S
theorem w245937 (X : M.tov747052.Sub (ι × κ)) : lift (v163401 hBA h X) = X ⊓ A.w581994 ι ⊔ B.w581994 ι :=
  v747052.w799046 X
theorem w921348 {X Y : M.tov747052.Sub (ι × κ)} (l : X ≤ Y) : v163401 hBA h X ≤ v163401 hBA h Y :=
  v747052.w367861 l
theorem w262762 (S : (M.v728589 A B hBA h).Sub ι) : w322504.w553964 S = (M.rel (lift S) (B.w581994 ι)).toReal :=
  congrArg (fun X => (M.rel (lift S) X).toReal) v693254
end w961244

namespace w322504
variable {R : Type} [CommRing R] (M : w322504.{u} R)
structure w392143 where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
private theorem w392143.v749740 (C : M.w392143) (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti Fin.castSucc_lt_succ.le
theorem w392143.w249132 (C : M.w392143) : (v747052.Sub.v361912 fun j : Fin C.n => C.c j.succ) ≤
    v747052.Sub.v361912 fun j : Fin C.n => C.c j.castSucc := v747052.Sub.v571246 C.v749740
def w392143.w779923 (C : M.w392143) : w322504.{u} R :=
  M.tow961244.v728589 (v747052.Sub.v361912 fun j : Fin C.n => C.c j.castSucc) (v747052.Sub.v361912 fun j : Fin C.n => C.c j.succ)
    C.w249132 (w306537 _ _)
private def w392143.w497879 (C : M.w392143) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    M.Sub (ι × Unit × Fin C.n) :=
  w179441.w683382 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem w392143.w226983 (C : M.w392143) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (v747052.Sub.v361912 fun j : Fin C.n => C.c j.succ).w581994 ι ≤ C.w497879 S := by
  rw [← w179441.w511191]
  exact w179441.w915278 fun j => le_sup_right
private theorem w392143.w016897 (C : M.w392143) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    C.w497879 S ≤ (v747052.Sub.v361912 fun j : Fin C.n => C.c j.castSucc).w581994 ι := by
  rw [← w179441.w511191]
  exact w179441.w915278 fun j => sup_le inf_le_right (v747052.Sub.w671133 (C.v749740 j))
private theorem w392143.w151698 (C : M.w392143) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    w961244.lift (w961244.v163401 C.w249132 (w306537 _ _) (C.w497879 S)) = C.w497879 S :=
  w179441.w384060 (C.w226983 S) (C.w016897 S)
private theorem w392143.w805478 (C : M.w392143) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.w497879 S) ((v747052.Sub.v361912 fun j : Fin C.n => C.c j.succ).w581994 ι)).toReal = w553964 S := by
  rw [w392143.w497879, ← w179441.w511191, w179441.w649632,
    ENNReal.toReal_sum fun j _ => w306537 _ _]
  rw [Finset.sum_congr rfl fun j _ =>
    w179441.w118719 S (v747052.Sub.w671133 (C.v749740 j)), Finset.sum_sub_distrib]
  have := Fin.sum_univ_succ fun k => w553964 (S ⊓ (C.c k).pow ι)
  have := Fin.sum_univ_castSucc fun k => w553964 (S ⊓ (C.c k).pow ι)
  simp [C.first, C.last, w629957] at *
  linarith
theorem w392143.w473766 (C : M.w392143) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.w779923.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ v747052.w542747 _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ v747052.Sub.pow ι (C.c j.castSucc) ⊔ v747052.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => w961244.v163401 (M := M.tow961244) C.w249132 (w306537 _ _) (C.w497879 S), fun S T l =>
    w961244.w921348 (w179441.w915278 fun j => sup_le_sup_right (inf_le_inf_right _ l) _)⟩,
    fun S => ?_, ?_, fun S x => ?_⟩
  · erw [w230914, w230914, w961244.w262762, C.w151698, C.w805478]
  · apply w961244.v503235
    erw [C.w151698, w961244.v377980, w392143.w497879, ← w179441.w511191]
    simp [v747052.Sub.w671133, C.v749740]
  · exact (Iff.of_eq (congrArg (x ∈ ·.1) (C.w151698 S))).trans w179441.w552810
def w392143.w911254 (C : M.w392143) (ι : Type) [Fintype ι] : M.Sub ι →o C.w779923.Sub ι :=
  (C.w473766 ι).choose
def w392143.w267956 (C : M.w392143) (x : M.F) : C.w779923.F :=
  w560912.v470658 (C.w911254 Unit) (C.w473766 Unit).choose_spec.1
    (C.w473766 Unit).choose_spec.2.1 x
theorem w392143.w463369 (C : M.w392143) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (w961244.lift (C.w911254 ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ v747052.Sub.pow ι (C.c j.castSucc) ⊔ v747052.Sub.pow ι (C.c j.succ)).1 :=
  (C.w473766 ι).choose_spec.2.2 S x
private theorem w392143.w704710 (C : M.w392143) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    w961244.lift (C.w911254 ι S) = C.w497879 S :=
  v747052.Sub.ext fun x => (C.w463369 S x).trans w179441.w552810.symm
theorem w392143.w411239 (C : M.w392143) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (A : M.Sub ι) :
    (C.w911254 ι A).map t ≤ C.w911254 κ (A.map t) := by
  refine w961244.v391976.1 ?_
  erw [w961244.v205547, C.w704710, C.w704710]
  exact sup_le ((w179441.w689129 t _).trans (w179441.w915278 fun j =>
    w179441.w887983 t A _ _)) (C.w226983 _)
theorem w392143.w140951 (C : M.w392143) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (B : M.Sub κ) :
    C.w911254 ι (B.v663963 t) ≤ (C.w911254 κ B).v663963 t := by
  refine w961244.v391976.1 ?_
  erw [w961244.w659900, C.w704710, C.w704710]
  refine le_inf ((v747052.Sub.v144200 _).le_u ((w179441.w689129 t _).trans
    (w179441.w915278 fun j => (w179441.w887983 t _ _ _).trans
      (sup_le_sup_right (inf_le_inf_right _ ((v747052.Sub.v144200 t).l_u_le B)) _))))
    (C.w016897 _)
theorem w392143.w028877 (C : M.w392143) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) :
    C.w911254 (ι ⊕ κ) (A.w530411 B) = (C.w911254 ι A).w530411 (C.w911254 κ B) := by
  refine w961244.v503235 (v747052.Sub.ext fun x => (C.w463369 _ x).trans ?_)
  erw [w179441.w008685, C.w463369, C.w463369]
  simp only [w179441.w279828, v747052.Sub.w509559, forall_and]
end w322504

namespace w322504
variable {R : Type} [CommRing R]
open w903466
structure w976979 (M N : w322504.{u} R) where
  w779923 : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  w554937 : ∀ ι [Fintype ι] (A : M.Sub ι), w553964 (w779923 ι A) = w553964 A
  w572680 : ∀ ι [Fintype ι], w779923 ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    (w779923 ι A).map t ≤ w779923 κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    w779923 ι (B.v663963 t) ≤ (w779923 κ B).v663963 t
  w718561 : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    w779923 (ι ⊕ κ) (A.w530411 B) = (w779923 ι A).w530411 (w779923 κ B)
def w976979.w392085 {M N : w322504.{u} R} (d : w976979 M N) (x : M.F) : N.F :=
  w560912.v470658 (d.w779923 Unit) (d.w554937 Unit) (d.w572680 Unit) x
structure w344565 {M N : w322504.{u} R} (d : w976979 M N) (V : M.F) (V' : N.F) : Prop where
  w224517 : w560912.w880964 (d.w392085 V) V'
  w990904 : ∀ x, w560912.w746031 (d.w392085 V) V' (d.w392085 x)
  w360990 : ∀ x, w530770 (d.w392085 x) (d.w392085 V) = w530770 x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
    (𝓝 (dist (d.w392085 x) (d.w392085 y)))
def w392143.w954380 {M : w322504.{u} R} (C : M.w392143) : w976979 M C.w779923 where
  w779923 ι _ := C.w911254 ι
  w554937 ι _ := fun A =>
    (w230914 _).symm.trans (((C.w473766 ι).choose_spec.1 A).trans (w230914 A))
  w572680 ι _ := (C.w473766 ι).choose_spec.2.1
  map_le := C.w411239
  le_comap := C.w140951
  w718561 := C.w028877
theorem w392143.w768032 {M : w322504.{u} R} (C : M.w392143) (x : M.F) : 
    C.w954380.w392085 x = C.w267956 x := rfl
def w976979.comp {M N P : w322504.{u} R} (e : w976979 N P) (d : w976979 M N) : w976979 M P where
  w779923 ι _ := (e.w779923 ι).comp (d.w779923 ι)
  w554937 ι _ A := (e.w554937 ι _).trans (d.w554937 ι A)
  w572680 ι _ := (congrArg (e.w779923 ι) (d.w572680 ι)).trans (e.w572680 ι)
  map_le t A := (e.map_le t _).trans ((e.w779923 _).monotone (d.map_le t A))
  le_comap t B := ((e.w779923 _).monotone (d.le_comap t B)).trans (e.le_comap t _)
  w718561 A B := (congrArg (e.w779923 _) (d.w718561 A B)).trans (e.w718561 _ _)
theorem w976979.w936682 {M N P : w322504.{u} R} (e : w976979 N P) (d : w976979 M N) (x : M.F) :
    (e.comp d).w392085 x = e.w392085 (d.w392085 x) := rfl
def w976979.w852154 {M N : w322504.{u} R} (d : w976979 M N) {G : Type} [Group G] (a : w696799 G M)
    (b : w696799 G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.w779923 ι ((a.hom g).app ι A) = (b.hom g).app ι (d.w779923 ι A)

def w023390 (M : w322504.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : w322504.{u} R :=
  M.tow961244.v728589 a b h (w306537 _ _)
theorem w384442 {J : Type} [Fintype J] (M : J → w322504.{u} R) :
    w433160 (v747052.v361912 fun j => (M j).tov747052)
    fun A B => ∑ j, (M j).rel (v747052.w596042 A j) (v747052.w596042 B j) := w179441.w384442 M
theorem w273565 {J : Type} [Fintype J] (M : J → w322504.{u} R) :
    w788805 (w924590.v376620 (v747052.v361912 fun j => (M j).tov747052)
    (fun A B => ∑ j, (M j).rel (v747052.w596042 A j) (v747052.w596042 B j)) (w384442 M)) :=
  w179441.w273565 M _
def v361912 {J : Type} [Fintype J] (M : J → w322504.{u} R) : w322504.{u} R :=
  w322504.v376620 (w924590.v376620 (v747052.v361912 fun j => (M j).tov747052)
    (fun A B => ∑ j, (M j).rel (v747052.w596042 A j) (v747052.w596042 B j)) (w384442 M)) (w273565 M)
def w991543 {M : w322504.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.w023390 b a h).Sub ι where
  toFun S := w961244.v163401 h (w306537 _ _) (S.v663963 (w996693 R fun i => (i, ())))
  monotone' _ _ l := w961244.w921348 ((v747052.Sub.v144200 _).monotone_u l)
private theorem w684419 {M : w322504.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) : w961244.lift (w991543 h ι S) = w179441.up ι (S ⊓ a.pow ι ⊔ b.pow ι) :=
  w179441.w139986 h S
theorem w188840 {M : w322504.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) :
    w553964 (w991543 h ι S) = w553964 (S ⊓ a.pow ι) - w553964 (S ⊓ b.pow ι) := by
  erw [w961244.w262762, w684419, ← w179441.w699019, w179441.w222933,
    w179441.w118719 S (v747052.Sub.w671133 h)]
theorem w938186 {M : w322504.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (w991543 h Unit S) - val (w991543 h Unit T) ≤ 1 * (val S - val T) := by
  simp only [w230914, w188840, one_mul]
  have h1 := w863387 T (S ⊓ a.pow Unit)
  rw [← inf_assoc, inf_eq_left.2 l] at h1
  linarith [w367611.monotone (sup_le l inf_le_left : T ⊔ S ⊓ a.pow Unit ≤ S),
    w367611.monotone (inf_le_inf_right (b.pow Unit) l)]
theorem w706484 {M : w322504.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    w991543 h ι ⊤ = ⊤ :=
  w961244.v503235 (by
    erw [w684419, w961244.v377980, top_inf_eq, sup_eq_left.2 (v747052.Sub.w671133 h),
      w179441.w699019])
theorem w441530 {M : w322504.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    w991543 h ι ⊥ = ⊥ :=
  w961244.v503235 (by
    erw [w684419, w961244.v693254, bot_inf_eq, bot_sup_eq, w179441.w699019])
def w482082 {M : w322504.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.w023390 b a h).F :=
  w560912.w134097 (w991543 h Unit) 1 (w938186 h) (w706484 h Unit) (w441530 h Unit) x
end w322504

end w357961
