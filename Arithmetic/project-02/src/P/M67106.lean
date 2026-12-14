module

public import P.M05780

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w331419
open w903466 w081155 v747052.Sub w322504
universe u

variable {K : Type} [Field K] {M M' : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem w272189 (w : ρ → K) (Z U : M.Sub Unit) : v345744 w (Z ⊓ U) ≤ Z.pow ρ ⊓ v345744 w U := by
  refine le_inf ?_ (w766337 w inf_le_right)
  have h := w458927 (Matrix.of fun j (_ : Unit) => w j) Z
  rw [w972527] at h
  exact (w766337 w inf_le_left).trans h

theorem w476205 (z : M.F) : (w860461 ρ z).v463997 = Fintype.card ρ * z.v463997 := by
  rw [w560912.w740753, w560912.w740753, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [w518136, w230914, w814998, w322504.w414012, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem w367690 [DecidableEq ρ] (w573381 : w803745 v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (w830773 w573381 (fun i => z ⊞₂ y i) β).step b ≤ (w860461 ρ z ⊞₂ w830773 w573381 y β).step b := by
  rw [w560912.w823686]
  refine le_iInf₂ fun c hc => (w239925 w573381).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [w560912.w823686]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (w766337 _ split).trans ((w322504.v818941 _ _).trans_le (iSup_mono fun a => ?_))
  refine (w272189 _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (w239925 w573381).1 le_rfl i

omit [Fintype κ] in
theorem w776293 (d : w976979 M M') (U : κ → M.Sub Unit) :
    w104239 v (fun i => d.w779923 Unit (U i)) ≤ d.w779923 ρ (w104239 v U) :=
  w100862 fun i => (d.map_le _ (U i)).trans ((d.w779923 ρ).mono (w844134 v U i))

omit [Fintype κ] in
theorem w600661 (d : w976979 M M') (U : κ → M.Sub Unit) :
    w553964 (w104239 v fun i => d.w779923 Unit (U i)) ≤ w553964 (w104239 v U) :=
  (w168669 (w776293 d U)).trans_eq (d.w554937 ρ _)

theorem w019244 {ι : Type} [Fintype ι] (C : M.w392143) {t : Matrix ρ ι K}
    (w069986 : ∀ N : w322504.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.w911254 ρ (S.map t) ≤ (C.w911254 ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.w789160
  rw [← hφ, ← hφ]
  refine (φ.mono ((v747052.w201386.2 fun j => ?_).trans_eq (v747052.w466645 t _))).trans_eq (φ.w169061 t _)
  rcases h j.castSucc with hj | hj
  · have top : w991543 (C.w405602 j) ι S = ⊤ := by
      rw [← top_le_iff, ← w706484 (C.w405602 j) ι, w122591, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((w069986 _).symm.trans (by rw [top]))
  · exact (w095021 _ t hj).le

theorem w540581 [DecidableEq ρ] (w573381 : w803745 v) (C : M.w392143) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    w553964 (w104239 v fun i => C.w911254 Unit (U i)) = w553964 (w104239 v U) := by
  refine le_antisymm (w600661 C.w954380 U) ((C.w954380.w554937 ρ _).ge.trans (w168669 ?_))
  have image : ∀ {N : w322504.{u} K} (V : κ → N.Sub Unit),
      w104239 v V = (v747052.Sub.v361912 V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => w191203 (w837720 K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = v747052.Sub.v361912 fun _ => c := fun c =>
    v747052.Sub.ext fun x => by
      rw [v998217, v089462]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (w019244 C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.w954380.w841041 U))
  · rw [← w003661, ← image]
    exact w581486 w573381
  · rw [pow]
    exact (h j).imp v571246 v571246

theorem w323227 [DecidableEq ρ] (w573381 : w803745 v) (C : M.w392143) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    w553964 (w104239 v U) - w553964 (w104239 v fun i => C.w911254 Unit (U i)) ≤ Fintype.card κ * (w553964 A - w553964 B) := by
  have up : w553964 (w104239 v U) - w553964 (w104239 v fun _ => B) ≤ Fintype.card κ * (w553964 A - w553964 B) := by
    refine (w225972 v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (w168669 (hA i)) _
  have keep := w540581 w573381 C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : w553964 (w104239 v fun _ => C.w911254 Unit B) ≤ w553964 (w104239 v fun i => C.w911254 Unit (U i)) :=
    w168669 (w646740 v fun i => (C.w911254 Unit).mono (hB i))
  linarith

end w357961.w331419
