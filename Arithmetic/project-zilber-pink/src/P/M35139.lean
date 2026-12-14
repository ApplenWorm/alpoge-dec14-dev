module
public import P.M75538
public import P.M03944
public import P.M09177

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem w855896 (b : Module.Basis D ℚ L) : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem w490697 (b : Module.Basis D ℚ L) {A : v746865} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : v240138 b A (v747052.Sub.v361912 fun _ : D => U) := by
  intro a
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.mp hy
  rw [v747052.Sub.v089462] at hx ⊢
  intro c
  have key : (fun k => v089970 A.M.W (v675756 b (a • (1 : Matrix κ κ L))) x (k, c)) =
      ∑ c' : D, b.repr (a * b c') c • fun k => x (k, c') := by
    funext k
    simp [w830422, Fintype.sum_prod_type, v675756, Matrix.one_apply, Finset.sum_apply, apply_ite, ite_apply,
      ite_smul, Finset.sum_ite_eq]
  rw [key]
  exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (hx c')

namespace w861949

variable {b : Module.Basis D ℚ L} {A : v746865} (H : w861949 L b A)

theorem w355725 {κ : Type} [Fintype κ] {X Y : H.M.Sub κ} : H.e κ X ≤ H.e κ Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (H.e κ) h⟩
  have : H.e κ (X ⊓ Y) = H.e κ X := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (H.e_inj κ this)

def w791042 (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.w100757 _ (w490697 b U)).choose

theorem w902874 {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.w791042 κ U) = v747052.Sub.v361912 fun _ : D => U :=
  letI := Classical.decEq κ
  (H.w100757 _ (w490697 b U)).choose_spec

theorem w385442 {κ : Type} [Fintype κ] (U V : A.M.Sub κ) :
    H.w791042 κ (U ⊓ V) = H.w791042 κ U ⊓ H.w791042 κ V :=
  H.e_inj κ (by
    rw [map_inf, H.w902874, H.w902874, H.w902874]
    exact v747052.Sub.w110780 (fun _ => U) (fun _ => V))

theorem w954514 {κ : Type} [Fintype κ] (U : A.M.Sub κ) : w322504.w553964 (H.w791042 κ U) = w322504.w553964 U := by
  have h := H.w878645 (H.w791042 κ U)
  rw [H.w902874, w322504.w476142, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (w855896 b) h).symm

def w946545 (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ :=
  ⟨H.w791042 κ, fun U V h => H.w355725.mp (by
    rw [H.w902874, H.w902874]
    exact v747052.Sub.v571246 fun _ => h)⟩

theorem w427615 (g : w354531 v642603) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    v240138 b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a => by
  rw [← (A.act.hom g).w169061]
  exact (A.act.hom g).mono (H.w975706 X a)

def w350391 (g : w354531 v642603) (κ : Type) [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.w100757 _ (H.w427615 g X)).choose

theorem w552329 (g : w354531 v642603) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.w350391 g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.w100757 _ (H.w427615 g X)).choose_spec

def w874832 (g : w354531 v642603) : H.M.tov747052.Hom H.M.tov747052 where
  app κ _ :=
    { toFun := H.w350391 g κ
      map_sup' := fun X Y => H.e_inj κ (by simp only [map_sup, w552329])
      map_inf' := fun X Y => H.e_inj κ (by simp only [map_inf, w552329])
      map_top' := H.e_inj κ (by simp only [map_top, w552329])
      map_bot' := H.e_inj κ (by simp only [map_bot, w552329]) }
  w169061 t X := H.e_inj _ (by
    show H.e _ (H.w350391 g _ (X.map t)) = H.e _ ((H.w350391 g _ X).map t)
    rw [w552329, H.e_map, H.e_map, w552329, (A.act.hom g).w169061])
  w884161 t X := H.e_inj _ (by
    show H.e _ (H.w350391 g _ (X.v663963 t)) = H.e _ ((H.w350391 g _ X).v663963 t)
    rw [w552329, H.w578560, H.w578560, w552329, (A.act.hom g).w884161])

def w186954 : w322504.w696799 (w354531 v642603) H.M where
  hom := H.w874832
  one ι _ X := H.e_inj ι (by
    show H.e ι (H.w350391 1 ι X) = H.e ι X
    rw [w552329, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    show H.e ι (H.w350391 (g * h) ι X) = H.e ι (H.w350391 g ι (H.w350391 h ι X))
    rw [w552329, w552329, w552329, A.act.mul])
  w553964 g ι _ X := by
    show w322504.w553964 (H.w350391 g ι X) = w322504.w553964 X
    have h := H.w878645 (H.w350391 g ι X)
    rw [w552329, A.w610832, H.w878645] at h
    exact (mul_left_cancel₀ (w855896 b) h).symm

theorem w596780 {κ J : Type} [Fintype κ] [Fintype J] (X : J → H.M.Sub κ) :
    H.e κ (⨆ j, X j) = ⨆ j, H.e κ (X j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem w678434 {ρ : Type} [Fintype ρ] (w : ρ → L) (U : A.M.Sub Unit) :
    H.e ρ (v747052.Sub.v345744 w (H.w791042 Unit U)) =
      ⨆ c : D, v747052.Sub.v345744 (fun k : ρ × D => v675756 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) U := by
  show H.e ρ ((H.w791042 Unit U).map _) = _
  rw [H.e_map, H.w902874]
  exact (w322504.w191203 (fun k c => v675756 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) fun _ => U).symm

theorem w521386 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    H.e ρ (⨆ i, v747052.Sub.v345744 (fun r => v r i) (H.w791042 Unit (U i))) =
      ⨆ p : κ × D, v747052.Sub.v345744 (fun k => v675756 b v k p) (U p.1) := by
  rw [H.w596780, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [H.w678434]
  rfl

theorem w051350 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * w322504.w553964 (⨆ i, v747052.Sub.v345744 (fun r => v r i) (H.w791042 Unit (U i))) =
      w322504.w553964 (⨆ p : κ × D, v747052.Sub.v345744 (fun k => v675756 b v k p) (U p.1)) := by
  rw [← H.w878645, H.w521386]

theorem w535110 : A.tow058570.v660065 H.M (H.w946545 Unit) H.w186954 where
  w553964 U := H.w954514 U
  top := H.e_inj Unit (by
    show H.e Unit (H.w791042 Unit ⊤) = H.e Unit ⊤
    rw [H.w902874, map_top, v747052.Sub.w003661])
  act g U := H.e_inj Unit (by
    show H.e Unit (H.w350391 g Unit (H.w791042 Unit U)) = H.e Unit (H.w791042 Unit ((A.act.hom g).app Unit U))
    rw [w552329, H.w902874, H.w902874, v747052.Hom.w683917])
  pair x x' _ _ a a' := by
    show val (H.w791042 Unit _ ⊓ H.w791042 Unit _) = val (_ ⊓ _)
    rw [← H.w385442, w322504.w230914, w322504.w230914, H.w954514]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (w855896 b)
    exact (H.w051350 v fun i => (A.F (c.pow (x i))).step (a i)).trans
      ((A.power c (v675756 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j).trans
        (H.w051350 v fun i => (A.F (w142571.w849374 (List.ofFn (x i)))).step (a i)).symm)

end w861949

theorem w493996.v221347 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : v746865) : Nonempty (w493996 L b A) := by
  obtain ⟨H⟩ := w861949.v221347 L b A
  exact ⟨{
    W := H.w535110.v452872
    e := H.e
    e_inj := H.e_inj
    w878645 := H.w878645
    e_map := H.e_map
    w578560 := H.w578560
    w975706 := H.w975706
    w100757 := H.w100757
    w921794 := fun g κ _ X => H.w552329 g κ X
    ext := H.w946545
    w196184 := fun U => H.w902874 U
    w645920 := fun x a _ => w560912.w040377 _ H.w535110.w553964 H.w535110.top _ _ }⟩

end w883580.Field
