module

public import P.M52442
public import P.M22305
public import P.M74183
public import P.M94311
public import P.M96269
public import P.M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w080701 w920300.w296662

private theorem w895719 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private def w628101 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem w363936 : w550080 := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x w512847 hL
  have hE : w369767 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => w628101 hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← w895719]
      rfl
    rw [key]
    exact w063112.w523873 w512847 _
  have w759487 : ∀ y, w560388.w169362 (w322504.w289513.v011996 W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨v747052.Hom.v011996 _, v747052.Hom.v011996 _, w322504.w289513.v011996 _, w322504.w289513.v011996 _,
    fun y => by rw [w759487, w759487], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) w512847 hE (hL i)
  rw [w895719] at hp
  rw [w759487]
  convert w560388.w623087.v419109 (ξ Z (L i * Matrix.transvection a b (c : v608917 p)) (x i)) hε.le using 2

end w920300.w296662.w565755.v249888
