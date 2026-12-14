import P.M83219
import P.M38028
import P.M64878

set_option autoImplicit false
namespace w175273.Sc
open w581521 w175273.v071449 w175273.w129794 Set
theorem w808051 (a : w481439) (y : w037870) (w965372 : w048350) (d : w262357) (t : w432984) (lc : w390167) (w914363 : w918180) (al : w809032) (w109143 : w781405) (gp : w993993)
    (w807418 : w277387) (fx : w935359) (im : w710694) (w603763 : w594480) (em : w420961) : w448333 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, μ, m, u1, w780697, w991243, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨l, w962180, -, w784294⟩ := w689164.w594291 a n D μ₀ h₀ g r B 𝔲 e U μ m u1 w780697 w991243
  refine w307560 a y w965372 d t lc w914363 al w109143 gp w807418 fx im w603763 h₀ e w962180 (fun _ u => u.1) w784294 ⟨μ, m, by simp⟩
    (fun s u p v => ⟨((w109143 n D μ₀ h₀).2.1 p v.1).1 s (w262235 u), ?_⟩) ar
  rw [w534748.v159054 v.1 u, add_sub_right_comm]
  exact add_mem v.2 (Submodule.span_mono (image_mono w780697) u)
end w175273.Sc
