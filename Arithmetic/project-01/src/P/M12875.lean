import P.M91970
import P.M10042
set_option autoImplicit false

open MvPolynomial

namespace w675311

theorem w108004 : w705132 → w412276 := by
  intro z N r E L _ _ _ _ x fg hx
  obtain ⟨M, w, w579066, wn, w814908, h⟩ := w840377.w228768 x fg hx
  obtain ⟨n, τ, tb⟩ := w840377.v469795 fg
  obtain ⟨Y, H⟩ := z.w514618 E L ⟨M, w, w579066, wn, w814908⟩ n 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X w 0).trans_ne (wn 0)⟩
  refine ⟨Y.M, Y.x, fun b => ⟨Y.x_ne b, w840377.w667821 Y.w501751 Y.x_zero (Y.x_ne b), (H b).1, fun i => ?_⟩⟩
  obtain ⟨b₀, le, -⟩ := (H b).2
  obtain ⟨l, n, m⟩ := h b₀ i
  exact ⟨l, n, fun j => le (m j)⟩

end w675311
