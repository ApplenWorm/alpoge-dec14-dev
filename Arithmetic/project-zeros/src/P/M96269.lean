module

public import P.M76425
public import P.M44585
import P.M96151

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] (M : w322504.{u} R)
abbrev Sub (ι : Type) := M.tov747052.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def w553964 (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem w271431 (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := w289466.v482028 s
theorem w561478 (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := w289466.w701853 s
theorem w863387 (A B : M.Sub ι) : w553964 (A ⊔ B) + w553964 (A ⊓ B) = w553964 A + w553964 B :=
  w289466.w957536 A B
theorem w367611 : StrictMono (w553964 : M.Sub ι → ℝ) := w289466.w022092
theorem w892116 (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => w553964 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => w553964 (a n)) atTop (𝓝 (w553964 b)) :=
  w289466.w208930 a h
theorem w496739 (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => w553964 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => w553964 (a n)) atTop (𝓝 (w553964 b)) :=
  w289466.w399575 a h
theorem w629957 : w553964 (⊥ : M.Sub ι) = 0 := by simp [w553964, M.w644840 le_rfl]
instance : w694147 (M.Sub ι) where
  __ := (inferInstance : Lattice (M.tov747052.Sub ι))
  __ := (inferInstance : BoundedOrder (M.tov747052.Sub ι))
  sSup s := (w271431 s).choose
  sInf s := (w561478 s).choose
  isLUB_sSup s := (w271431 s).choose_spec
  isGLB_sInf s := (w561478 s).choose_spec
  val := w553964
  w391512 := w863387
  strict := w367611
  up := w892116
  down := w496739
  val_bot := w629957
theorem w230914 (A : M.Sub ι) : val A = w553964 A := rfl
def v296260 (M : w322504.{u} R) : ℝ := w553964 (⊤ : M.Sub Unit)
theorem w038050 : w553964 (⊤ : M.Sub ι) = Fintype.card ι * M.v296260 := by
  rw [w553964, w289466.w289515, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem w361357 (t : Matrix κ ι R) (A : M.Sub ι) :
    w553964 A = w553964 (A.map t) + w553964 (A ⊓ v747052.Sub.v663963 t ⊥) :=
  w289466.w393061 (w289466.v817723 M.tow924590 t A ⊥)
theorem w008455 (A : M.Sub ι) (B : M.Sub κ) : w553964 (A.w530411 B : M.Sub (ι ⊕ κ)) = w553964 A + w553964 B := by
  simp [w553964, w289466.w619094, ENNReal.toReal_add, w289466.w306537]
abbrev F (M : w322504.{u} R) := w560912 (M.Sub Unit)
theorem w306537 (A B : M.Sub ι) : M.rel A B ≠ ∞ := w289466.w306537 A B
theorem w377411 (A B : M.Sub ι) : (M.rel A B).toReal = w919496.rel A B :=
  eq_sub_of_add_eq (w289466.w417550 A B).symm
theorem w903916 (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (w919496.rel A B) := by
  rw [← w377411, ENNReal.ofReal_toReal (w306537 A B)]
theorem w948958 : w357961.v296260 (M.Sub Unit) = M.v296260 := rfl
theorem w414012 : w357961.v296260 (M.Sub ι) = Fintype.card ι * M.v296260 := w038050
theorem w476142 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    w553964 (v747052.Sub.v361912 A : M.Sub (ι × J)) = ∑ j, w553964 (A j) := by
  rw [w553964, ← v747052.Sub.w843876, w289466.w867298, ENNReal.toReal_sum fun _ _ => w306537 _ _]; rfl
theorem w814998 (U : M.Sub Unit) : w553964 (U.pow ι : M.Sub ι) = Fintype.card ι * w553964 U := by
  rw [w553964, ← v747052.Sub.w263093, w289466.w524404, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem w300050 (t : Matrix κ ι R) (A : M.Sub ι) : w553964 (A.map t : M.Sub κ) ≤ w553964 A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (w361357 t A).symm
theorem w193360 (f : M.tov747052.w775052) (A : M.Sub ι) :
    w553964 A = w553964 (A.v945542 f : M.Sub ι) + w553964 (A ⊓ v747052.Sub.w884235 f ⊥) :=
  w289466.w393061 (w289466.w556302 M.tow924590 f A ⊥)
private theorem w836243 {A B : M.Sub ι} {C D : M.Sub κ} (h : M.rel C D ≤ M.rel A B)
    (h' : M.rel D C ≤ M.rel B A) : w919496.v560712 C D ≤ w919496.v560712 A B := by
  simp only [w919496.w189959, ← w377411]
  gcongr <;> simp [w306537, *]
theorem w922967 (t : Matrix κ ι R) (A B : M.Sub ι) :
    w919496.v560712 (A.map t : M.Sub κ) (B.map t) ≤ w919496.v560712 A B :=
  w836243 (w289466.w112482 M.tow924590 t A B) (w289466.w112482 M.tow924590 t B A)
theorem w362001 (t : Matrix κ ι R) (A B : M.Sub κ) :
    w919496.v560712 (A.v663963 t : M.Sub ι) (B.v663963 t) ≤ w919496.v560712 A B :=
  w836243 (w289466.w623030 M.tow924590 t A B) (w289466.w623030 M.tow924590 t B A)
theorem v818941 {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) :=
  (v747052.Sub.v144200 t).l_iSup
theorem v693648 {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).v663963 t : M.Sub ι) = ⨅ j, ((A j).v663963 t : M.Sub ι) :=
  (v747052.Sub.v144200 t).u_iInf
theorem v958654 {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  cases nonempty_fintype J
  rw [← Finset.sup_univ_eq_iSup A, v747052.Sub.w797022, Finset.sup_univ_eq_iSup]
theorem w191203 (t : Matrix κ ι R) (U : ι → M.Sub Unit) :
    (⨆ i, v747052.Sub.v345744 (fun k => t k i) (U i) : M.Sub κ) =
    (v747052.Sub.v361912 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext (by rw [v958654]; exact w289466.w191203 t U)
theorem w785509 (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp only [w230914, w814998, mul_sub, le_refl]
def w860461 (ι : Type) [Fintype ι] (x : M.F) : w560912 (M.Sub ι) :=
  w560912.w134097 ⟨v747052.Sub.pow ι, fun _ _ => v747052.Sub.w671133⟩ (Fintype.card ι) w785509 v747052.Sub.w594939
    v747052.Sub.w263093 x
@[simp] theorem w518136 (x : M.F) (a : ℝ) : (w860461 ι x).step a = (x.step a).pow ι := rfl

def w289513 {M N : w322504.{u} R} (φ : M.tov747052.Hom N.tov747052) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), w553964 (M := N) (φ.app ι A) = w553964 A
namespace w289513
variable {M N P : w322504.{u} R} {φ : M.tov747052.Hom N.tov747052} (h : w289513 φ)
theorem v011996 (M : w322504.{u} R) : w289513 (v747052.Hom.v011996 M.tov747052) := fun _ _ _ => by simp
include h
theorem comp {ψ : N.tov747052.Hom P.tov747052} (h' : w289513 ψ) : w289513 (ψ.comp φ) :=
  fun ι _ A => by simp [h ι A, h' ι]
theorem w622102 (A B : M.Sub ι) :
    w919496.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = w919496.rel A B := by
  simp only [w919496.rel, ← v747052.Hom.w102243, w230914, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [w903916, w903916, h.w622102]
theorem v560712 (A B : M.Sub ι) : w919496.v560712 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = w919496.v560712 A B := by
  rw [w919496.w189959, w919496.w189959, h.w622102, h.w622102]
theorem v171196 {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun e => w919496.w427529 ((h.w622102 A B).symm.trans (w919496.w644840 e)).le, (φ.mono ·)⟩
theorem v109856 : Function.Injective (φ.app ι) :=
  fun _ _ e => le_antisymm (h.v171196.1 e.le) (h.v171196.1 e.ge)
theorem v296260 : N.v296260 = M.v296260 := by simpa [w322504.v296260] using h Unit ⊤
theorem w962411 {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  w289466.w294888 (φ.app ι) (fun A => h ι A) A
theorem w033042 {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  w289466.w250871 (φ.app ι) (fun A => h ι A) A
end w289513
theorem w214131 {M N : w322504.{u} R} {φ : M.tov747052.Hom N.tov747052}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : w289513 φ :=
  fun ι _ A => by simpa [w553964] using congrArg ENNReal.toReal (h ι A ⊥)
def w842033 {M N : w322504.{u} R} (φ : M.tov747052.Hom N.tov747052)
    (h : ∀ A : M.Sub Unit, w553964 (M := N) (φ.app Unit A) = w553964 A) (x : M.F) : N.F :=
  w560912.v470658 (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h
    (φ.app Unit).map_top' x
end w322504

end w357961
