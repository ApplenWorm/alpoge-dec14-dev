import P.M63191
import P.M17573
set_option autoImplicit false
noncomputable section
namespace w581521.v169275.w182571
open Matrix

theorem w389817 (bs : w006228) (w548667 : v286093) (al : w655437) (w331580 : F.w410663) (w485162 : F.w814132) : w343389 := fun D M M0 w654583 t x => by
  obtain ⟨U, u, s, sp⟩ := w240050.w980100.w236842 bs w548667 al w331580 w485162 D M M0 w654583
  have top := ((w485162 D ⊤ _).2 t).2.2 U _ u.1 fun y hy => s.ge hy.1
  refine Submodule.span_le.2 ?_ (sp x (top trivial))
  rintro _ ⟨γ, g, rfl⟩
  refine sub_mem (Submodule.subset_span ⟨γ, g, rfl⟩) (Submodule.subset_span ⟨1, one_mem (D.w499190 M), ?_⟩)
  simp [w430843]

end w581521.v169275.w182571
