import P.M96979
import P.M10160
import P.M95820
import P.M95035

set_option autoImplicit false
noncomputable section
namespace w581521.H.w057550
open Matrix w581521.L

theorem w873858 {D : w063846} {U : w508236 D.n} {y : w295602 D.n ℝ} (h : D.w496948 U y) :
    ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) → w = 0 := fun _ a k => funext fun j => Rat.cast_eq_zero.1
  (congrFun (w585499 h _ (w663332 a) (w630102 k)) j)

theorem w133764 : w199233 := by
  intro _ w391106 w482155 S D σ y u U N v m a p
  obtain ⟨u', w, -⟩ := (w234091.v674970 D (w234091.w964141 (S.C D)) σ y y u m).1
  have M := w958473 a.1.1
  have l : D.v804134 y ≤ U := sInf_le ⟨a.1.2.1, a.1.2.2⟩
  have e : U = D.v804134 y ⊔ U ⊓ D.w481399 (D.v804134 y) := le_antisymm (fun z h => by
    obtain ⟨b, w747348, w583709⟩ := w582146 _ (w873858 (w115923 M)) z
    have c := sub_mem h (l w747348)
    exact Submodule.mem_sup.2 ⟨b, w747348, z - b, ⟨c, w860166.2 fun x k => w873858 (w115923 M) _ (a.2 x (l k) _ c) fun t r => by
      rw [w519622, w583709 _ (M.2.1 x k t r), neg_zero]⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  obtain ⟨v', p', r⟩ := ((w234091.k D u u' w U U ((congrArg₂ (v743419 u) e e).mpr ((w234091.k D u u' w _ _
    (w391106 S D σ y y u m).2.1).2.1 (U ⊓ D.w481399 (D.v804134 y)) (U ⊓ D.w481399 (D.v804134 y)) fun N q a h => ⟨a, h, fun i => w482155 D _ σ y u m a
      (w796401.1 (w663332 h.2) y M.2.2) N i q⟩).2)).2.2.2.2 le_rfl).2 N v N p ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  rwa [show v' = v from ext_iff_mulVec.2 fun z => w234091.w143237 (sub_eq_zero.1 (w873858 (w115923 a.1) _
    (sub_mem (p'.2 z).1 (p.2 z).1) fun x k => by
      rw [← sub_sub_sub_cancel_left _ _ ((N : ℚ) • w684624 z), sub_dotProduct, (p.2 z).2 x k, (p'.2 z).2 x k, sub_zero]))] at r

end w581521.H.w057550
