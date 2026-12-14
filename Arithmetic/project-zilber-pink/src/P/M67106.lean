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
  have w512847 : v345744 w Z ≤ Z.pow ρ := by
    have := v747052.Sub.w458927 (M := M.tov747052) (Matrix.of fun i (_ : Unit) => w i) Z
    rwa [v747052.Sub.w972527] at this
  exact le_inf ((w766337 w inf_le_left).trans w512847) (w766337 w inf_le_right)

theorem w476205 (z : M.F) : (w860461 ρ z).v463997 = Fintype.card ρ * z.v463997 := by
  rw [w560912.w740753, w560912.w740753, ← integral_const_mul]
  congr 1 with a
  simp only [w518136, w230914, w814998, w322504.w414012, Fintype.card_unit, Nat.cast_one]
  split_ifs <;> ring

theorem w367690 [DecidableEq ρ] (w573381 : w803745 v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (w830773 w573381 (fun i => z ⊞₂ y i) β).step b ≤ (w860461 ρ z ⊞₂ w830773 w573381 y β).step b := by
  rw [w051043]
  refine w100862 fun i => ?_
  rw [w560912.w823686, w560912.w823686]
  refine le_iInf₂ fun b' hb' => ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (w766337 _ (iInf₂_le _ hc)).trans ?_
  show v747052.Sub.map _ (⨆ a, _) ≤ _
  rw [w322504.v818941]
  refine iSup_le fun a => le_iSup_of_le a ((w272189 _ _ _).trans (inf_le_inf le_rfl ?_))
  rw [w051043]
  convert w844134 v (fun k => (y k).step (b' - a - β k)) i using 3
  ring

private theorem w429804 {ι : Type} [Fintype ι] (C : M.w392143) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) (T : M.Sub ι) :
    C.w911254 ι (S ⊔ T) ≤ C.w911254 ι S ⊔ C.w911254 ι T := by
  have w189907 : ∀ j : Fin C.n, (S ⊔ T) ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤
      (S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι) ⊔ (T ⊓ (C.c j.castSucc).pow ι ⊔ (C.c
          j.succ).pow ι) := by
    intro j
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rcases h j.castSucc with hj | hj
    · exact le_sup_of_le_left (le_sup_of_le_left (inf_le_right.trans (le_inf hj le_rfl)))
    · rw [sup_inf_assoc_of_le T hj]
      exact sup_le_sup (le_sup_of_le_left (le_inf le_rfl hj)) le_sup_left
  refine w961244.v391976.1 ?_
  refine le_of_le_of_eq ?_ (w961244.v496914 _ _).symm
  refine v747052.Sub.v186788.2 fun x hx => ?_
  have := fun j => Submodule.mem_sup.1 (v747052.Sub.v186788.1 (w189907 j) ((C.w463369 _ x).1 hx j))
  choose a ha b hb hab using this
  refine Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, (C.w463369 S _).2 ha,
    fun p => b p.2.2 p.1, (C.w463369 T _).2 hb, funext fun p => ?_⟩
  obtain ⟨i, u, j⟩ := p
  cases u
  exact congrFun (hab j) i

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
  have w343592 : ∀ {μ : Type} [Fintype μ] (A : M.Sub μ), w553964 (C.w911254 μ
      A) = w553964 A := fun A => C.w954380.w554937 _ A
  have w494901 : ∀ {N : w322504.{u} K} {A B : N.Sub ρ}, A ≤ B → w553964 B ≤ w553964 A → A = B :=
    fun l e => eq_of_le_of_not_lt l fun hlt => (w367611 hlt).not_ge e
  have ker : ∀ N : w322504.{u} K,
      w553964 ((⊥ : N.Sub ρ).v663963 t) = Fintype.card ι * N.v296260 - Fintype.card ρ * N.v296260 := by
    intro N
    have := w322504.w361357 t (⊤ : N.Sub ι)
    rw [w069986 N, top_inf_eq, w038050, w038050] at this
    linarith
  have hbot : C.w911254 ρ ⊥ = ⊥ := (w494901 bot_le (by rw [w343592, w629957, w629957])).symm
  have w749115 : C.w779923.v296260 = M.v296260 := by rw [w322504.v296260, ← C.w954380.w572680 Unit]; exact w343592 _
  have hY := v747052.Sub.v466605 t S
  have w147995 : ((S.map t).v663963 t).map t = S.map t := by rw [v747052.Sub.v116500, w069986 M, top_inf_eq]
  have w106592 := w322504.w361357 t ((S.map t).v663963 t)
  rw [w147995, inf_eq_right.2 (le_sup_right.trans hY.ge)] at w106592
  have w101366 := w322504.w361357 t (C.w911254 ι ((S.map t).v663963 t))
  have hi : w553964 (C.w911254 ι ((S.map t).v663963 t) ⊓ v747052.Sub.v663963 t ⊥) ≤ w553964 ((⊥ : C.w779923.Sub ρ).v663963 t) :=
    w168669 inf_le_right
  rw [ker, w749115, ← ker M] at hi
  have hle : (C.w911254 ι ((S.map t).v663963 t)).map t ≤ C.w911254 ρ (S.map t) :=
    (C.w411239 t _).trans_eq (by rw [w147995])
  rw [← w494901 hle (by rw [w343592] at w101366 ⊢; linarith), hY]
  have hK : C.w911254 ι ((⊥ : M.Sub ρ).v663963 t) ≤ (⊥ : C.w779923.Sub ρ).v663963 t := by
    simpa [hbot] using C.w140951 t (⊥ : M.Sub ρ)
  refine (v747052.Sub.v146988 t (w429804 C h _)).trans ?_
  rw [v747052.Sub.v732127]
  exact sup_le le_rfl ((v747052.Sub.v146988 t hK).trans ((v747052.Sub.v142627 t ⊥).trans bot_le))

theorem w540581 [DecidableEq ρ] (w573381 : w803745 v) (C : M.w392143) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    w553964 (w104239 v fun i => C.w911254 Unit (U i)) = w553964 (w104239 v U) := by
  refine le_antisymm (w600661 C.w954380 U) ?_
  have w477261 : ∀ {N : w322504.{u} K} (W : κ → N.Sub Unit),
      w104239 v W = (v747052.Sub.v361912 W).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
    fun W => w191203 (Matrix.of fun k i => (v k i : K)) W
  have w069986 : ∀ N : w322504.{u} K,
      (⊤ : N.Sub (Unit × κ)).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 :
          K)) = ⊤ := fun N => by
    convert w581486 (M := N) w573381 using 1
    rw [w477261]
    exact congrArg _ v747052.Sub.w003661.symm
  have hcomp : ∀ j, (C.c j).pow (Unit × κ) ≤ v747052.Sub.v361912 U ∨ v747052.Sub.v361912 U ≤ (C.c j).pow (Unit ×
      κ) := fun j =>
    (h j).imp (fun hj x hx => v747052.Sub.v089462.2 fun i => hj i (v747052.Sub.v998217.1 hx ((), i)))
      (fun hj x hx => v747052.Sub.v998217.2 fun p => hj p.2 (v747052.Sub.v089462.1 hx p.2))
  have hpi : C.w911254 (Unit × κ) (v747052.Sub.v361912 U) ≤ v747052.Sub.v361912 fun i => C.w911254 Unit (U i) := by
    rw [v747052.Sub.v288430 (fun i => C.w911254 Unit (U i))]
    refine Finset.le_inf fun i _ => ((C.w911254 _).mono ?_).trans (C.w140951 _ _)
    exact (v747052.Sub.v288430 U).le.trans (Finset.inf_le (Finset.mem_univ i))
  rw [w477261, w477261]
  exact (C.w954380.w554937 ρ _).symm.le.trans
    ((w168669 (w019244 C w069986 hcomp)).trans (w168669 (v747052.Sub.v146988 _ hpi)))

theorem w323227 [DecidableEq ρ] (w573381 : w803745 v) (C : M.w392143) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    w553964 (w104239 v U) - w553964 (w104239 v fun i => C.w911254 Unit (U i)) ≤ Fintype.card κ * (w553964 A - w553964 B) := by
  have hconst := w540581 (v := v) w573381 C (U := fun _ : κ => B)
    fun j => (h j).imp (fun l _ => l) (fun l _ => l)
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => w553964 (U i) - w553964 B) _
    fun i _ => sub_le_sub_right (w168669 (hA i)) _
  rw [Finset.card_univ, nsmul_eq_mul] at hsum
  linarith [w225972 v U (fun _ => B) hB,
    w168669 (w646740 v fun i => (C.w911254 Unit).mono (hB i))]

end w357961.w331419
