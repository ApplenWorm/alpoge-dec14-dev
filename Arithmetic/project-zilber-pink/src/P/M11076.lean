import P.M41079
import P.M10160
import P.M95820
import P.M95035

set_option autoImplicit false
noncomputable section
namespace w581521.w306800
open Matrix w581521.L

theorem v959090 (w497427 : F.w973823) (w485162 : F.w814132) (w753228 : w234091.w706953) (w482155 : w700457) (S : w911996) : w804866 S := by
  intro D σ y u U m a
  obtain ⟨u', w, -⟩ := (w234091.v674970 D (w234091.w964141 (S.C D)) σ y y u m).1
  have o := w115923 a
  obtain ⟨V, l, t, e⟩ := (w485162 D U y).1 o
  have q : w398963 V ⊓ D.pp y = w398963 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w156905.2 l)) (by
    rw [w396689 o, w396689 t.1]; exact Nat.mul_le_mul_left 2 ((w497427 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : w508236 D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ w729349 z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, w747348, w583709⟩ := w582146 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (w585499 t.1 _ (w663332 a) (w630102 k)) j)) z
    have c := sub_mem k (l w747348)
    exact Submodule.mem_sup.2 ⟨b, w747348, z - b, ⟨c, (h _).2 (w585499 t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [w519622, w630102 w583709 _ (w922871 t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (v743419 u) s s).mpr ((w234091.k D u u' w _ _ (w753228 D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => w482155 D _ σ y u m a ((h _).1 k.2) N i p⟩).2

end w581521.w306800
