import P.M79753
import P.M05561

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix

theorem w407524 : w704916.w350810 := fun _ _ _ σ => by
  obtain ⟨c, -, c1⟩ := σ.w858857
  refine ⟨c, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.v675756
  refine w476069.w202949 (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem w787915 (hR : w476069.w243048) (hB : w476069.w710439) (w816854 : w476069.w879561) (hA : w476069.w781405) (hI : w476069.w763814) : w704916.w979363 := w704916.w954885 hR hB w816854 hA hI w407524

end w581521.w380013.w256058
